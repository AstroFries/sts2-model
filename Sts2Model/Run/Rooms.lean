/-
  Out-of-combat Run Room Services (`Merchant`, `RestSite`), Encounter Enemy Preparation,
  and Character/Act-Agnostic Ancient Room Specifications.
-/
import Sts2Model.Run.Acquisition
import Sts2Model.Run.Merchant
import Sts2Model.Combat.CardExec

namespace Sts2Model.Run

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Combat

-- ============================================================================
-- Merchant & Rest Site Room Services
-- ============================================================================

structure MerchantCardOffer where
  card : CardInstance
  price : Nat
  deriving Repr, DecidableEq, Inhabited

/-- One shop's resolved offers. A sold card leaves its slot empty. -/
structure MerchantStock where
  cards : List (Option MerchantCardOffer) := []
  native : Option RolledMerchantStock := none
  merchantPools : Option StandardMerchantPools := none
  removalUsed : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Standard-mode Inflation is ascension 6; `times` counts previous removals across shops. -/
def merchantRemovalPrice (ascension times : Nat) : Nat :=
  if ascension ≥ 6 then 100 + 50 * times else 75 + 25 * times

/-- `Hook.ModifyMerchantPrice` folded across active non-melted relics in exact decimal arithmetic,
    then truncated via `(int)num` (`MerchantEntry.Cost`). -/
def effectiveMerchantPrice (runRelics : RunRelicRegistry) (p : Player) (basePrice : Nat) : Nat :=
  let raw :=
    if !p.isActiveForHooks then Dec.ofNat basePrice
    else p.relics.foldl (fun acc r =>
      if r.isMelted then acc
      else acc.mul (runRelics r.modelId).merchantPriceMultiplier) (Dec.ofNat basePrice)
  raw.truncate.toNat

/-- `Hook.ShouldRefillMerchantEntry` (`TheCourier`). -/
def shouldRefillMerchantEntry (runRelics : RunRelicRegistry) (p : Player) : Bool :=
  p.isActiveForHooks && p.relics.any fun r => !r.isMelted && (runRelics r.modelId).shouldRefillMerchant

def buyMerchantDeckCard (upgradeSpec : CardUpgradeLookup) (p : Player) (price gold : Nat)
    (fresh : CardInstanceId) (materialize : Unit → Except String CardInstance)
    (runRelics : RunRelicRegistry := fun _ => RunRelicBehavior.neutral) :
    Except String (Player × Nat) := do
  let finalPrice := effectiveMerchantPrice runRelics p price
  if gold < finalPrice then throw "insufficient gold for merchant card"
  let p ← addNewCardToDeck runRelics upgradeSpec p (← materialize ()) fresh
  return (p, gold - finalPrice)

/-- Ordinary merchant purchase, using the resolved price and the modeled add-to-deck hooks. -/
def buyMerchantCard (upgradeSpec : CardUpgradeLookup) (p : Player) (stock : MerchantStock)
    (slot gold : Nat) (fresh : CardInstanceId)
    (runRelics : RunRelicRegistry := fun _ => RunRelicBehavior.neutral) (free := false) :
    Except String (Player × MerchantStock × Nat) := do
  let some (some offer) := stock.cards[slot]? | throw "merchant card slot is not stocked"
  let (p, gold) ← buyMerchantDeckCard upgradeSpec p (if free then 0 else offer.price) gold fresh (fun _ => pure offer.card) runRelics
  return (p, { stock with cards := stock.cards.set slot none }, gold)

/-- Edit the selected instance only; failures leave the deck unchanged. -/
def editDeckCard (cid : CardInstanceId)
    (update : CardInstance → Except String (Option CardInstance)) :
    List CardInstance → Except String (List CardInstance)
  | [] => .error "card is not in the deck"
  | card :: tail =>
      if card.instanceId == cid then
        match update card with
        | .error err => .error err
        | .ok none => .ok tail
        | .ok (some edited) => .ok (edited :: tail)
      else (editDeckCard cid update tail).map (card :: ·)

/-- Use this shop's removal service. The caller increments the run's removal count on success. -/
def removeMerchantCard (p : Player) (stock : MerchantStock) (cid : CardInstanceId)
    (ascension times gold : Nat) : Except String (Player × MerchantStock × Nat) :=
  let price := merchantRemovalPrice ascension times
  if stock.removalUsed then .error "merchant removal already used"
  else if gold < price then .error "insufficient gold for merchant removal"
  else do
    let deck ← editDeckCard cid (fun c =>
      if c.isRemovable then .ok none else .error "card cannot be removed") p.deck
    return ({ p with deck }, { stock with removalUsed := true }, gold - price)

/-- Shop removal service with `Hook.ModifyMerchantPrice` discounts (`MembershipCard`, `TheCourier`). -/
def removeMerchantCardWithRelics (runRelics : RunRelicRegistry) (p : Player) (stock : MerchantStock)
    (cid : CardInstanceId) (ascension times gold : Nat) (free := false) : Except String (Player × MerchantStock × Nat) :=
  let price := if free then 0 else effectiveMerchantPrice runRelics p (merchantRemovalPrice ascension times)
  if stock.removalUsed then .error "merchant removal already used"
  else if gold < price then .error "insufficient gold for merchant removal"
  else do
    let deck ← editDeckCard cid (fun c =>
      if c.isRemovable then .ok none else .error "card cannot be removed") p.deck
    return ({ p with deck }, { stock with removalUsed := true }, gold - price)

/-- Resulting HP with the unmodified 30% heal. The reference caps the decimal sum,
    then truncates it; with integral current and max HP this is equivalent. -/
def restSiteBaseHeal (hp maxHp : Nat) : Nat :=
  min (hp + maxHp * 3 / 10) maxHp

/-- Effective rest-site heal amount (`HealRestSiteOption.GetHealAmount`: `MaxHp * 0.3 + additives`). -/
def restSiteHealAmount (runRelics : RunRelicRegistry) (p : Player) (maxHp : Nat) : Nat :=
  let base : Dec := (Dec.ofNat maxHp).mul (Dec.ofScaled 3 1)
  let total : Dec :=
    if !p.isActiveForHooks then base
    else p.relics.foldl (fun acc r =>
      if r.isMelted then acc
      else acc.add (runRelics r.modelId).restSiteHealAdditive) base
  (max 0 total.truncate).toNat

/-- Resulting HP after healing at a rest site with active run relic modifiers. -/
def restSiteHealWithRelics (runRelics : RunRelicRegistry) (p : Player) (hp maxHp : Nat) : Nat :=
  if hp == 0 then 0 else min maxHp (hp + restSiteHealAmount runRelics p maxHp)

def smithDeckCard (upgradeSpec : CardUpgradeLookup) (card : CardInstance) :
    Except String (Option CardInstance) :=
  if Command.canOfferCardUpgradeWith upgradeSpec card then (Command.upgradeCardWith upgradeSpec card).map some
  else .error "card cannot be upgraded"

/-- Smith the original deck instance using its upgrade lookup. -/
def smithRestSiteCard (upgradeSpec : CardUpgradeLookup) (p : Player) (cid : CardInstanceId) :
    Except String Player :=
  (editDeckCard cid (smithDeckCard upgradeSpec) p.deck).map (fun deck => { p with deck })

/-- `Hook.ShouldDisableRemainingRestSiteOptions` (`MiniatureTent`: returns false -> keeps options). -/
def shouldDisableRemainingRestSiteOptions (runRelics : RunRelicRegistry) (p : Player) : Bool :=
  !(p.isActiveForHooks && p.relics.any fun r => !r.isMelted && (runRelics r.modelId).keepRemainingRestSiteOptions)

/-- Available rest-site options in vanilla order (Heal, Smith, plus relic options such as Girya/Shovel). -/
def availableRestSiteOptions (runRelics : RunRelicRegistry) (p : Player) : List RestSiteOptionKind :=
  let base := [.heal, .smith]
  if !p.isActiveForHooks then base
  else
    let extraRelics := p.relics.foldl (fun acc r =>
      if r.isMelted then acc
      else
        let beh := runRelics r.modelId
        let opt? := match beh.addsRestSiteOption, beh.restSiteLiftMax with
          | some .lift, some (maxLifts, key) =>
              if r.internalData.getNatD key 0 < maxLifts then some .lift else none
          | some .cook, _ => if p.deck.countP (·.isRemovable) ≥ 2 then some .cook else none
          | some .evolve, _ => if r.counter ≥ 6 then some .evolve else none
          | some .restore, _ =>
              let maxHp := r.internalData.getNatD InternalKey.wuppyMaxHp 60
              if r.counter < Int.ofNat maxHp && !acc.contains .restore then some .restore else none
          | some opt, _ => some opt
          | none, _ => none
        match opt? with
        | some opt => acc ++ [opt]
        | none => acc) []
    let extraCards :=
      if p.deck.any (·.restSiteHatchRelic.isSome) && !extraRelics.contains .hatch then [.hatch]
      else []
    base ++ extraRelics ++ extraCards

/-- Execute `LiftRestSiteOption` for an active relic with remaining lift capacity (`Girya`). -/
def liftRestSiteRelic (runRelics : RunRelicRegistry) (p : Player) : Except String Player := do
  unless p.isActiveForHooks do throw "rest site lift is not available"
  let some idx := p.relics.findIdx? (fun r =>
    if r.isMelted then false
    else match (runRelics r.modelId).restSiteLiftMax with
      | some (maxLifts, key) => r.internalData.getNatD key 0 < maxLifts
      | none => false) | throw "rest site lift option is not available"
  let r := p.relics[idx]!
  let some (_, key) := (runRelics r.modelId).restSiteLiftMax | throw "rest site lift option is not available"
  let nextLifts := r.internalData.getNatD key 0 + 1
  let r' := { r with
    counter := Int.ofNat nextLifts
    internalData := r.internalData.setNatNonZero key nextLifts }
  return { p with relics := p.relics.set idx r' }

/-- Execute `KindleRestSiteOption` (`PumpkinCandle.cs:87–91`). -/
def kindleRestSiteRelic (runRelics : RunRelicRegistry) (p : Player) : Except String Player := do
  unless p.isActiveForHooks do throw "rest site kindle is not available"
  let some idx := p.relics.findIdx? (fun r =>
    !r.isMelted && (runRelics r.modelId).restSiteKindleAmount.isSome)
    | throw "rest site kindle option is not available"
  let r := p.relics[idx]!
  let some delta := (runRelics r.modelId).restSiteKindleAmount
    | throw "rest site kindle option is not available"
  return { p with relics := p.relics.set idx { r with counter := r.counter + Int.ofNat delta } }

/-- Execute `RestoreRestSiteOption` (`Wuppy.cs:148–163`, `RestoreRestSiteOption.cs`):
    restore every injured `Wuppy` relic on `p` to its `MaxHp`. -/
def restoreRestSiteRelic (runRelics : RunRelicRegistry) (p : Player) : Except String Player := do
  unless p.isActiveForHooks do throw "rest site restore is not available"
  let needsRestore (r : RelicInstance) : Bool :=
    !r.isMelted && (runRelics r.modelId).addsRestSiteOption == some .restore &&
      r.counter < Int.ofNat (r.internalData.getNatD InternalKey.wuppyMaxHp 60)
  unless p.relics.any needsRestore do throw "rest site restore option is not available"
  let relics := p.relics.map fun r =>
    if !r.isMelted && (runRelics r.modelId).addsRestSiteOption == some .restore then
      let maxHp := r.internalData.getNatD InternalKey.wuppyMaxHp 60
      { r with counter := Int.ofNat maxHp }
    else r
  return { p with relics }

/-- `Hook.ModifyRestSiteHealRewards` preserves listener order for reward population. -/
def restSiteHealRewards (runRelics : RunRelicRegistry) (p : Player) : List RunRewardSpec :=
  if !p.isActiveForHooks then []
  else p.relics.flatMap fun r => if r.isMelted then [] else (runRelics r.modelId).restSiteHealRewards

-- ============================================================================
-- Encounter Member Preparation (`CombatState.CreateCreature`, Niche HP)
-- ============================================================================

/-- A resolved encounter member in native creation order. -/
structure EncounterMember where
  entry : String
  minHp : Nat
  maxHp : Nat
  deriving Repr

/-- `CombatState.CreateCreature` uses Niche even for singleton HP ranges.
    `Creature.SetUniqueMonsterHpValue` samples the full range if all values are taken. -/
def prepareEncounterEnemies (env : EffectEnv) (members : List EncounterMember) (rng : Rng)
    (firstId : CreatureId) (openingMove : Nat → Option String := fun _ => none)
    (slotName : Nat → String := fun _ => "") (scale : Dec := Dec.one) :
    Except String (List Creature × Rng) := do
  let mut stream := rng
  let mut rev := []
  for (member, i) in members.zipIdx do
    let modelId := ModelId.mkMonster member.entry
    let some bp := env.monsterBlueprint modelId | throw s!"missing encounter creature: {member.entry}"
    let initial := (openingMove i).getD bp.stateMachine.initialStateId
    unless (bp.stateMachine.nodes initial).isSome do throw s!"missing or invalid opening move: {member.entry}"
    let range := (List.range (member.maxHp + 1 - member.minHp)).map (member.minHp + ·)
    let available := range.filter (fun hp => !rev.any (fun c : Creature => c.maxHp == hp))
    let candidates := if available.isEmpty then range else available
    let (idx, next) := stream.nextInt candidates.length
    let some hp := candidates[idx]? | throw "empty enemy HP range"
    let hp := ((Dec.ofNat hp).mul scale).toNat
    rev := { id := firstId + i, modelId, currentHp := hp, maxHp := hp, side := .enemy
             monster := some
               { modelId
               , currentMoveId := initial
               , slotName := slotName i
               , shouldDisappearFromDoom := bp.shouldDisappearFromDoom } } :: rev
    stream := next
  return (rev.reverse, stream)

-- ============================================================================
-- Generic Ancient Room Specification
-- ============================================================================

/-- Weary Traveler heals 80% of missing HP;
    `HealInternal` caps and truncates the resulting decimal HP. -/
def ancientEntryHp (ascension hp maxHp : Nat) : Nat :=
  if ascension < 2 then maxHp else min maxHp (hp + (maxHp - hp) * 4 / 5)

theorem ancientEntryHp_le_maxHp (ascension hp maxHp : Nat) :
    ancientEntryHp ascension hp maxHp ≤ maxHp := by
  unfold ancientEntryHp
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

/-- Data-driven specification of a resolved ancient visit.
    Concrete ancient definitions live in `Sts2Model/Content/Encounters/Ancients.lean`. -/
structure AncientSpec where
  id               : String
  actIndex         : Nat
  validOffers      : Player → List ModelId → Bool
  supportedPickups : List ModelId
  resetHpBeforeHeal : Bool := false

/-- `AncientEventModel.BeforeEventStarted`: apply any HP reset before computing missing HP. -/
def AncientSpec.entryHp (spec : AncientSpec) (ascension hp maxHp : Nat) : Nat :=
  ancientEntryHp ascension (if spec.resetHpBeforeHeal then 0 else hp) maxHp

-- ============================================================================
-- Encounter Spawning & Generic Act Room Drawing (`GrabBag`, `RoomSet`, `ActModel`)
-- ============================================================================

/-- Complete encounter spawn entry specifying opening move and slot name in native creation order. -/
structure EncounterSpawnEntry where
  entry       : String
  minHp       : Nat
  maxHp       : Nat
  openingMove : Option String := none
  slotName    : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- Prepare combat enemy creatures from resolved `EncounterSpawnEntry` items. -/
def prepareSpawnEntries (env : EffectEnv) (entries : List EncounterSpawnEntry) (rng : Rng)
    (firstId : CreatureId) (scale : Dec := Dec.one) : Except String (List Creature × Rng) :=
  prepareEncounterEnemies env
    (entries.map fun e => ⟨e.entry, e.minHp, e.maxHp⟩)
    rng
    firstId
    (fun i => (entries[i]?).bind (·.openingMove))
    (fun i => (entries[i]?).map (·.slotName) |>.getD "") scale

/-- Weighted random grab bag matching `MegaCrit.Sts2.Core.Helpers/GrabBag.cs`. -/
structure GrabBag (α : Type) where
  entries     : List (α × Float) := []
  totalWeight : Float := 0.0
  deriving Repr

namespace GrabBag

def empty {α : Type} : GrabBag α := {}

def isEmpty {α : Type} (b : GrabBag α) : Bool := b.entries.isEmpty

def add {α : Type} (b : GrabBag α) (item : α) (weight : Float := 1.0) : GrabBag α :=
  { entries := b.entries ++ [(item, weight)], totalWeight := b.totalWeight + weight }

def ofUniformList {α : Type} (xs : List α) : GrabBag α :=
  xs.foldl (fun b x => b.add x 1.0) {}

private def removeAt {α : Type} (b : GrabBag α) (idx : Nat) : GrabBag α :=
  let weight := (b.entries[idx]?).map (·.2) |>.getD 0.0
  { entries := b.entries.eraseIdx idx, totalWeight := b.totalWeight - weight }

def scanWeightIdx {α : Type} (target : Float) :
    List (α × Float) → Float → Nat → Option Nat
  | [], _, _ => none
  | (_, w) :: rest, acc, idx =>
      let acc' := acc + w
      if target < acc' then some idx else scanWeightIdx target rest acc' (idx + 1)

def grabIndexOnce {α : Type} (b : GrabBag α) (rng : Rng) : Option Nat × Rng :=
  let (d, rng') := rng.nextDouble
  (scanWeightIdx (d * b.totalWeight) b.entries 0.0 0, rng')

def grabIndexPred {α : Type} (b : GrabBag α) (rng : Rng) (p : α → Bool) :
    Nat → Option Nat × Rng
  | 0 => (none, rng)
  | fuel + 1 =>
      let (idx?, rng') := grabIndexOnce b rng
      match idx? with
      | some idx =>
          if (b.entries[idx]?).any (fun e => p e.1) then (some idx, rng')
          else grabIndexPred b rng' p fuel
      | none => grabIndexPred b rng' p fuel

/-- Draw and remove a weighted entry matching `pred` (when supplied), falling back cleanly
    to `none` without consuming RNG if no entry satisfies `pred` (`GrabBag.cs:79-130`). -/
def grabAndRemove {α : Type} (b : GrabBag α) (rng : Rng)
    (pred : Option (α → Bool) := none) (fuel : Nat := 1024) :
    Option α × GrabBag α × Rng :=
  if b.entries.isEmpty then
    (none, b, rng)
  else
    match pred with
    | none =>
        let (idx?, rng') := grabIndexOnce b rng
        let idx := idx?.getD (b.entries.length - 1)
        match b.entries[idx]? with
        | some (item, _) => (some item, b.removeAt idx, rng')
        | none => (none, b, rng')
    | some p =>
        if !b.entries.any (fun e => p e.1) then
          (none, b, rng)
        else
          let (idx?, rng') := grabIndexPred b rng p fuel
          match idx? with
          | some idx =>
              match b.entries[idx]? with
              | some (item, _) => (some item, b.removeAt idx, rng')
              | none => (none, b, rng')
          | none => (none, b, rng')

end GrabBag

/-- Act-agnostic encounter metadata matching `EncounterModel.cs`. -/
structure EncounterSpec where
  id               : String
  roomType         : RoomType
  isWeak           : Bool := false
  tags             : List EncounterTag := []
  possibleMonsters : List String := []
  deriving Repr, DecidableEq, Inhabited

def EncounterSpec.sharesTagsWith (a b : EncounterSpec) : Bool :=
  a.tags.any fun t => t != .none && b.tags.contains t

/-- Unlock/progression state inputs to `ActModel.GenerateRooms` and discovery overrides. -/
structure ActUnlockContext where
  revealedEpochs      : List String := []
  seenEncounters      : List String := []
  numberOfRuns        : Nat := 1
  sharedAncientSubset : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- First-run tutorial placement overrides (`ApplyActDiscoveryOrderModifications`). -/
structure FirstRunOrderOverrides where
  normalEncounters : List (Nat × String) := []
  events           : List (Nat × String) := []
  eliteEncounters  : List (Nat × String) := []
  deriving Repr, DecidableEq, Inhabited

/-- Data-driven specification of an Act's encounters, events, ancients, and discovery rules. -/
structure ActRosterSpec where
  actId                  : String
  actIndex               : Nat
  numberOfWeakEncounters : Nat := 3
  baseNumberOfRooms      : Nat := 15
  encounters             : List EncounterSpec := []
  bossDiscoveryOrder     : List String := []
  actEvents              : List String := []
  sharedEvents           : List String := []
  eventEpochGates        : List (String × List String) := []
  ancients               : List (String × Option String) := []
  firstRunOverrides      : FirstRunOrderOverrides := {}
  deriving Repr, DecidableEq, Inhabited

namespace ActRosterSpec

def weakEncounters (spec : ActRosterSpec) : List EncounterSpec :=
  spec.encounters.filter fun e => e.roomType == .monster && e.isWeak

def regularEncounters (spec : ActRosterSpec) : List EncounterSpec :=
  spec.encounters.filter fun e => e.roomType == .monster && !e.isWeak

def eliteEncounters (spec : ActRosterSpec) : List EncounterSpec :=
  spec.encounters.filter fun e => e.roomType == .elite

def bossEncounters (spec : ActRosterSpec) : List EncounterSpec :=
  spec.encounters.filter fun e => e.roomType == .boss

def isEventBlockedByEpoch (spec : ActRosterSpec) (unlock : ActUnlockContext) (evId : String) : Bool :=
  spec.eventEpochGates.any fun (epochId, blockedIds) =>
    !unlock.revealedEpochs.contains epochId && blockedIds.contains evId

def unlockedEvents (spec : ActRosterSpec) (unlock : ActUnlockContext) : List String :=
  (spec.actEvents ++ spec.sharedEvents).filter (!spec.isEventBlockedByEpoch unlock ·)

def unlockedAncients (spec : ActRosterSpec) (unlock : ActUnlockContext) : List String :=
  spec.ancients.filterMap fun (id, epochOpt) =>
    match epochOpt with
    | none => some id
    | some ep => if unlock.revealedEpochs.contains ep then some id else none

end ActRosterSpec

/-- Generated per-act room queues matching `Core.Rooms/RoomSet.cs`. -/
structure ActRoomSet where
  events                 : List String := []
  eventsVisited          : Nat := 0
  normalEncounters       : List String := []
  normalEncountersVisited : Nat := 0
  eliteEncounters        : List String := []
  eliteEncountersVisited : Nat := 0
  boss                   : Option String := none
  secondBoss             : Option String := none
  bossEncountersVisited  : Nat := 0
  ancient                : Option String := none
  deriving Repr, DecidableEq, Inhabited

namespace ActRoomSet

def nextEvent? (rs : ActRoomSet) : Option String :=
  if rs.events.isEmpty then none
  else rs.events[rs.eventsVisited % rs.events.length]?

def nextNormalEncounter? (rs : ActRoomSet) : Option String :=
  if rs.normalEncounters.isEmpty then none
  else rs.normalEncounters[rs.normalEncountersVisited % rs.normalEncounters.length]?

def nextEliteEncounter? (rs : ActRoomSet) : Option String :=
  if rs.eliteEncounters.isEmpty then none
  else rs.eliteEncounters[rs.eliteEncountersVisited % rs.eliteEncounters.length]?

def nextBossEncounter? (rs : ActRoomSet) : Option String :=
  if rs.bossEncountersVisited != 0 && rs.secondBoss.isSome then rs.secondBoss else rs.boss

def markVisited (rs : ActRoomSet) : RoomType → ActRoomSet
  | .monster => { rs with normalEncountersVisited := rs.normalEncountersVisited + 1 }
  | .elite   => { rs with eliteEncountersVisited := rs.eliteEncountersVisited + 1 }
  | .boss    => { rs with bossEncountersVisited := rs.bossEncountersVisited + 1 }
  | .event   => { rs with eventsVisited := rs.eventsVisited + 1 }
  | _        => rs

def pullNextEncounter (rs : ActRoomSet) (rt : RoomType) : Option String × ActRoomSet :=
  match rt with
  | .monster => (rs.nextNormalEncounter?, rs.markVisited .monster)
  | .elite   => (rs.nextEliteEncounter?, rs.markVisited .elite)
  | .boss    => (rs.nextBossEncounter?, rs.markVisited .boss)
  | _        => (none, rs)

/-- `EventModel.cs:241`: deterministic per-event RNG seeded from `runSeed + slotOffset + xxh64(entry)`. -/
def eventRng (runSeed : UInt64) (isShared : Bool) (playerSlotIndex : Nat) (eventEntry : String) : Rng :=
  let offset : UInt64 := if isShared then 0 else UInt64.ofNat playerSlotIndex
  Rng.ofSeed (runSeed + offset + xxh64String eventEntry)

/-- `Hook.ModifyNextEvent` (`Hook.cs:1892`, `LanternKey.cs:30–37`): permanent-deck quest override. -/
def modifyNextEvent (players : List Player) (actIndex : Nat) (currentEvent : ModelId) : ModelId :=
  players.foldl (fun ev p =>
    if !p.isActiveForHooks then ev
    else p.deck.foldl (fun cur c =>
      match c.forcedEventQuest with
      | some q => if q.actIndex == actIndex then q.eventId else cur
      | none => cur) ev) currentEvent

/-- True iff some active player's permanent-deck quest forces `eventId` in `actIndex`. -/
def isForcedEventForAct (players : List Player) (actIndex : Nat) (eventId : ModelId) : Bool :=
  players.any fun p => p.isActiveForHooks && p.deck.any fun c =>
    c.forcedEventQuest.any fun q => q.actIndex == actIndex && q.eventId == eventId

private def advanceToValidEvent (events : List String) (runState : RunState)
    (currentHp maxHp : Nat) (eventReg : EventRegistry) (hasAvailableRelics : Bool)
    (visited : Nat) : Nat → Nat
  | 0 => visited
  | fuel + 1 =>
      match events[visited % events.length]? with
      | none => visited
      | some entry =>
          let mid := ModelId.mkEvent entry
          let allowed := match eventReg entry with
            | some spec => spec.isAllowed runState currentHp maxHp hasAvailableRelics
            | none => true
          if allowed && !runState.visitedEventIds.contains mid then visited
          else advanceToValidEvent events runState currentHp maxHp eventReg hasAvailableRelics (visited + 1) fuel

/-- `RoomSet.EnsureNextEventIsValid` (`RoomSet.cs:110–125`) + `ActModel.PullNextEvent` (`ActModel.cs:463–469`):
    skips disallowed/already-visited events (falling back after a full cycle), applies `Hook.ModifyNextEvent`,
    and records the resulting event in `runState.visitedEventIds`. -/
def pullNextEvent (rs : ActRoomSet) (runState : RunState) (currentHp maxHp : Nat)
    (eventReg : EventRegistry) (hasAvailableRelics : Bool := true) :
    Option ModelId × ActRoomSet × RunState :=
  if rs.events.isEmpty then (none, rs, runState)
  else
    let visited' := advanceToValidEvent rs.events runState currentHp maxHp eventReg hasAvailableRelics rs.eventsVisited rs.events.length
    let rs' := { rs with eventsVisited := visited' }
    match rs'.nextEvent? with
    | none => (none, rs', runState)
    | some entry =>
        let finalEv := modifyNextEvent runState.players runState.currentActIndex (ModelId.mkEvent entry)
        (some finalEv, rs', runState.addVisitedEvent finalEv)

end ActRoomSet

/-- Swap an existing occurrence of `target` to `desiredIndex`, or overwrite `desiredIndex`
    with `target` when absent (`RoomSet.SwapToOrCreateAtIndex`, `RoomSet.cs:177-192`). -/
def swapToOrCreateAtIndex {α : Type} [BEq α] (xs : List α) (target : α) (desiredIndex : Nat) : List α :=
  if hIdx : desiredIndex < xs.length then
    match xs.findIdx? (· == target) with
    | some pos =>
        if hPos : pos < xs.length then
          (xs.set desiredIndex xs[pos]).set pos xs[desiredIndex]
        else
          xs.set desiredIndex target
    | none => xs.set desiredIndex target
  else
    xs

/-- Draw one encounter avoiding shared tags or immediate repeats (`ActModel.AddWithoutRepeatingTags`). -/
def addWithoutRepeatingTags (acc : List EncounterSpec) (bag : GrabBag EncounterSpec) (rng : Rng) :
    List EncounterSpec × GrabBag EncounterSpec × Rng :=
  let pred : EncounterSpec → Bool := fun e =>
    match acc.getLast? with
    | none => true
    | some prev => !e.sharesTagsWith prev && e.id != prev.id
  let (picked?, bag1, rng1) := bag.grabAndRemove rng (some pred)
  match picked? with
  | some e => (acc ++ [e], bag1, rng1)
  | none =>
      let (fallback?, bag2, rng2) := bag1.grabAndRemove rng1 none
      match fallback? with
      | some e => (acc ++ [e], bag2, rng2)
      | none => (acc, bag2, rng2)

/-- Draw `n` encounters from `pool`, refilling a uniform `GrabBag` whenever empty. -/
def drawEncountersFromPool (pool : List EncounterSpec) :
    Nat → List EncounterSpec → GrabBag EncounterSpec → Rng →
      List EncounterSpec × GrabBag EncounterSpec × Rng
  | 0, acc, bag, rng => (acc, bag, rng)
  | n + 1, acc, bag, rng =>
      let bag0 := if bag.isEmpty then GrabBag.ofUniformList pool else bag
      let (acc1, bag1, rng1) := addWithoutRepeatingTags acc bag0 rng
      drawEncountersFromPool pool n acc1 bag1 rng1

/-- Apply boss discovery override and first-run tutorial order swaps (`ActModel.cs:430-441`). -/
def applyDiscoveryOrderModifications (spec : ActRosterSpec) (unlock : ActUnlockContext)
    (rooms : ActRoomSet) : ActRoomSet :=
  let boss' :=
    match spec.bossDiscoveryOrder.find? (fun b => !unlock.seenEncounters.contains b) with
    | some b => some b
    | none => rooms.boss
  let roomsWithBoss := { rooms with boss := boss' }
  if unlock.numberOfRuns == 0 then
    let normal' := spec.firstRunOverrides.normalEncounters.foldl
      (fun xs (idx, id) => swapToOrCreateAtIndex xs id idx) roomsWithBoss.normalEncounters
    let events' := spec.firstRunOverrides.events.foldl
      (fun xs (idx, id) => swapToOrCreateAtIndex xs id idx) roomsWithBoss.events
    let elites' := spec.firstRunOverrides.eliteEncounters.foldl
      (fun xs (idx, id) => swapToOrCreateAtIndex xs id idx) roomsWithBoss.eliteEncounters
    { roomsWithBoss with normalEncounters := normal', events := events', eliteEncounters := elites' }
  else
    roomsWithBoss

/-- Select a distinct second boss for Ascension 10+ Double Boss (`RunManager.SecondBoss`). -/
def applyDoubleBoss (spec : ActRosterSpec) (rooms : ActRoomSet) (rng : Rng) :
    ActRoomSet × Rng :=
  let candidates := spec.bossEncounters.filter (fun e => some e.id != rooms.boss)
  let (secondBossSpec?, rng') := Rng.nextItem candidates rng
  ({ rooms with secondBoss := secondBossSpec?.map (·.id) }, rng')

/-- Generate an act's `ActRoomSet` deterministically from `UpFront` RNG, following
    `ActModel.GenerateRooms`, `ApplyDiscoveryOrderModifications`, and `RunManager.SecondBoss`. -/
def generateActRooms (spec : ActRosterSpec) (unlock : ActUnlockContext) (rng : Rng)
    (isMultiplayer : Bool := false) (isBlitz : Bool := false) (isDoubleBoss : Bool := false) :
    ActRoomSet × Rng :=
  let (events, rng1) := Rng.unstableShuffle (spec.unlockedEvents unlock) rng
  let numWeak := if isBlitz then 1 else spec.numberOfWeakEncounters
  let (afterWeak, _, rng2) := drawEncountersFromPool spec.weakEncounters numWeak [] .empty rng1
  let totalNormal := spec.baseNumberOfRooms - (if isMultiplayer then 1 else 0)
  let numRegular := totalNormal - numWeak
  let (allNormal, _, rng3) := drawEncountersFromPool spec.regularEncounters numRegular afterWeak .empty rng2
  let (allElites, _, rng4) := drawEncountersFromPool spec.eliteEncounters 15 [] .empty rng3
  let (bossSpec?, rng5) := Rng.nextItem spec.bossEncounters rng4
  let (ancient?, rng6) := Rng.nextItem (spec.unlockedAncients unlock ++ unlock.sharedAncientSubset) rng5
  let baseRooms : ActRoomSet :=
    { events
    , normalEncounters := allNormal.map (·.id)
    , eliteEncounters := allElites.map (·.id)
    , boss := bossSpec?.map (·.id)
    , ancient := ancient? }
  let roomsAfterDiscovery := applyDiscoveryOrderModifications spec unlock baseRooms
  if isDoubleBoss then applyDoubleBoss spec roomsAfterDiscovery rng6 else (roomsAfterDiscovery, rng6)

end Sts2Model.Run
