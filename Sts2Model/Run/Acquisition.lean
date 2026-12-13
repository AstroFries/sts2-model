/-
  Out-of-combat Run acquisition & navigation: `RunNavigationState`, map advancement,
  Dread dominion setup, permanent relic pickup (`obtainRunRelicWithHp`), and reward/shop/deck
  card modifications (`modifyRunCards`, `addNewCardToDeck`).
  All concrete relic rules are injected generically via `RunRelicRegistry` (zero `Content` imports).
-/
import Sts2Model.Hook.RunBehavior
import Sts2Model.Run.Map
import Sts2Model.Run.Odds
import Sts2Model.Run.Rewards
import Sts2Model.Mechanics.Dread
import Sts2Model.Command.CardCmd

namespace Sts2Model.Run

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Mechanics

export Sts2Model.Hook (DeckEnchantment RunCardStage)

-- ============================================================================
-- Run Navigation State & Act Advancement
-- ============================================================================

/-- Explicit snapshots of the independent per-player streams used by run commands. -/
structure PlayerRunRngs where
  rewards : Option Rng := none
  shops : Option Rng := none
  nonCombatGeneration : Option Rng := none
  deriving Repr, DecidableEq

/-- Extended run navigation wrapper bundling `RunState`, `UnknownMapPointOdds`, `RelicGrabBag`,
    and visited coordinates on the current `ActMap`. -/
structure RunNavigationState where
  runState     : RunState
  actMap       : ActMap
  currentCoord : MapCoord
  visited      : List MapCoord := []
  unknownOdds  : UnknownMapPointOdds := {}
  grabBag      : RelicGrabBag := {}
  rarityOdds   : CardRarityOddsF32 := {}
  potionOdds   : PotionRewardOdds := {}
  playerRngs   : List (PlayerId × PlayerRunRngs) := []
  deriving Repr, DecidableEq

def RunNavigationState.rngsFor (nav : RunNavigationState) (pid : PlayerId) : PlayerRunRngs :=
  ((nav.playerRngs.find? (·.1 == pid)).map (·.2)).getD {}

def RunNavigationState.setPlayerRngs (nav : RunNavigationState) (pid : PlayerId) (rngs : PlayerRunRngs) :
    RunNavigationState :=
  let entry := (pid, rngs)
  match nav.playerRngs.findIdx? (·.1 == pid) with
  | none => { nav with playerRngs := nav.playerRngs ++ [entry] }
  | some index => { nav with playerRngs := nav.playerRngs.set index entry }

private def isNoncombatRoom (room : RoomType) : Bool :=
  room == .treasure || room == .shop || room == .restSite || room == .event

private def applyRoomEnteredEffect (room : RoomType) (mapPointType : MapPointType) (isSubroom : Bool)
    (deckCount : Nat) (currentHp maxHp : Nat) (r : RelicInstance) :
    RunRoomEnteredEffect → RelicInstance × Nat
  | .incrementInternalNatOnRoom target key =>
      if room == target then
        let visits := r.internalData.getNatD key 0 + 1
        ({ r with internalData := r.internalData.setNatNonZero key visits }, currentHp)
      else (r, currentHp)
  | .resetCounterOnNonCombat =>
      if isNoncombatRoom room && r.counter != 0 then ({ r with counter := 0 }, currentHp)
      else (r, currentHp)
  | .setInternalBoolOnRoom target key val =>
      if room == target then
        ({ r with internalData := r.internalData.setBool key val }, currentHp)
      else (r, currentHp)
  | .healOnRoom target amount =>
      if room == target && currentHp > 0 then
        (r, min maxHp (currentHp + amount))
      else (r, currentHp)
  | .healPerDeckCardsOnRoom target perCards healPerBatch =>
      if room == target && currentHp > 0 && perCards > 0 then
        let amount := (deckCount / perCards) * healPerBatch
        (r, min maxHp (currentHp + amount))
      else (r, currentHp)
  | .healOnUnknownMapPoint amount =>
      if mapPointType == .unknown && !isSubroom && currentHp > 0 then
        (r, min maxHp (currentHp + amount))
      else (r, currentHp)

/-- Apply persistent room-entered callbacks for noncombat rooms and return updated `(player, hp)`. -/
def afterRunRoomEnteredWithHp (runRelics : RunRelicRegistry) (room : RoomType)
    (mapPointType : MapPointType) (isSubroom : Bool) (player : Player)
    (currentHp maxHp : Nat) : Player × Nat :=
  if !player.isActiveForHooks then (player, currentHp)
  else
    let (relicsRev, hpFinal) := player.relics.foldl (fun (acc, hp) r =>
      if r.isMelted then (r :: acc, hp)
      else
        let effs := (runRelics r.modelId).roomEntered
        let (r', hp') := effs.foldl (fun (curR, curHp) eff =>
          applyRoomEnteredEffect room mapPointType isSubroom player.deck.length curHp maxHp curR eff) (r, hp)
        (r' :: acc, hp')) ([], currentHp)
    ({ player with relics := relicsRev.reverse }, hpFinal)

/-- Apply persistent room-entered metadata callbacks (without HP changes). `beginCombat` dispatches
    combat-room callbacks after combat setup; resuming a room is not another entry. -/
def afterRunRoomEntered (runRelics : RunRelicRegistry) (room : RoomType) (player : Player) : Player :=
  (afterRunRoomEnteredWithHp runRelics room .unassigned false player 0 0).1

/-- The treasure gate runs before both the normal gold reward and the relic roll. -/
def shouldGenerateTreasure (runRelics : RunRelicRegistry) (player : Player) : Bool :=
  !player.isActiveForHooks || !player.relics.any (fun r =>
    !r.isMelted &&
      match (runRelics r.modelId).suppressTreasureMaxVisits with
      | some maxVisits => r.internalData.getNatD InternalKey.treasureRoomsEntered 0 ≤ maxVisits
      | none => false)

/-- Spending reward charges (`counter`) does not change the separate treasure-suppression gate. -/
theorem treasureSuppression_independent_of_counter (runRelics : RunRelicRegistry) (p : Player)
    (mid : ModelId) (visits : Nat) (a b : Int) :
    let relic : RelicInstance :=
      { modelId := mid
      , internalData := InternalData.empty.setNatNonZero InternalKey.treasureRoomsEntered visits }
    shouldGenerateTreasure runRelics { p with relics := [{ relic with counter := a }] } =
      shouldGenerateTreasure runRelics { p with relics := [{ relic with counter := b }] } := rfl

def enterMapPointWithHp (runRelics : RunRelicRegistry) (nav : RunNavigationState)
    (dest : MapCoord) (room : RoomType) (pointType : MapPointType) (currentHp maxHp : Nat) :
    RunNavigationState × Nat × Bool :=
  if nav.actMap.hasEdge nav.currentCoord dest then
    let (playersRev, hpFinal) := nav.runState.players.foldl (fun (acc, hp) p =>
      let (p', hp') := afterRunRoomEnteredWithHp runRelics room pointType false p hp maxHp
      (p' :: acc, hp')) ([], currentHp)
    let rs' := { nav.runState with
      currentRoom := room
      players := playersRev.reverse
      totalFloors := nav.runState.totalFloors + 1 }
    ({ nav with
       runState := rs'
     , currentCoord := dest
     , visited := nav.visited ++ [dest] }, hpFinal, true)
  else
    (nav, currentHp, false)

def enterMapPoint (runRelics : RunRelicRegistry) (nav : RunNavigationState)
    (dest : MapCoord) (room : RoomType) : RunNavigationState × Bool :=
  if nav.actMap.hasEdge nav.currentCoord dest then
    let rs' := { nav.runState with
      currentRoom := room
      players := nav.runState.players.map (afterRunRoomEntered runRelics room)
      totalFloors := nav.runState.totalFloors + 1 }
    ({ nav with
       runState := rs'
     , currentCoord := dest
     , visited := nav.visited ++ [dest] }, true)
  else
    (nav, false)

def advanceActWithDread (nav : RunNavigationState) (newMap : ActMap)
    (cfg : DreadActConfig) (nextCardId : Nat) : RunNavigationState × Nat :=
  let (rs', nextId') := dreadAfterActEntered nav.runState cfg nextCardId
  ({ nav with
     runState := rs'
   , actMap := newMap
   , currentCoord := newMap.startPoint
   , visited := [newMap.startPoint]
   , unknownOdds := nav.unknownOdds.resetToBase }, nextId')

/-- `Hook.ModifyUnknownMapPointRoomTypes` (`JuzuBracelet`). -/
def effectiveUnknownRoomBlacklist (runRelics : RunRelicRegistry) (players : List Player)
    (base : List RoomType := []) : List RoomType :=
  players.foldl (fun acc p =>
    if !p.isActiveForHooks then acc
    else p.relics.foldl (fun inner r =>
      if r.isMelted then inner else inner ++ (runRelics r.modelId).unknownRoomBlacklist) acc) base

/-- Roll next unknown map point room type respecting active `ModifyUnknownMapPointRoomTypes` relics. -/
def rollUnknownMapPointWithRelics (runRelics : RunRelicRegistry) (players : List Player)
    (odds : UnknownMapPointOdds) (base : List RoomType) (sample : Dec) :
    RoomType × UnknownMapPointOdds :=
  odds.rollFromSample (effectiveUnknownRoomBlacklist runRelics players base) sample

/-- `PlayerCmd.GainGold` out-of-combat hooks (`BowlerHat` `* 1.25`, `DragonFruit` `+1 maxHp` if gain > 0). -/
def applyRunGoldGain (runRelics : RunRelicRegistry) (p : Player) (amount currentHp maxHp : Nat) :
    Nat × Nat × Nat :=
  let raw :=
    if !p.isActiveForHooks then Dec.ofNat amount
    else p.relics.foldl (fun acc r =>
      if r.isMelted then acc
      else acc.mul (runRelics r.modelId).goldGainMultiplier) (Dec.ofNat amount)
  if !(Dec.zero < raw) then (0, currentHp, maxHp)
  else
    let gained := raw.truncate.toNat
    let maxHpGain :=
      if !p.isActiveForHooks then 0
      else p.relics.foldl (fun acc r =>
        if r.isMelted then acc else acc + (runRelics r.modelId).afterGoldGainedMaxHp) 0
    let newMax := maxHp + maxHpGain
    let newHp := if currentHp == 0 then 0 else min newMax (currentHp + maxHpGain)
    (gained, newHp, newMax)

/-- Out-of-combat `AfterCardChangedPiles` triggers when adding a permanent card to the player's deck
    (`BookOfFiveRings` every 5 cards -> heal 20, `LuckyFysh` -> gain 15 gold). -/
def afterDeckCardAdded (runRelics : RunRelicRegistry) (p : Player) (gold currentHp maxHp : Nat) :
    Player × Nat × Nat × Nat :=
  if !p.isActiveForHooks then (p, gold, currentHp, maxHp)
  else
    let (relicsRev, goldOut, hpOut, maxHpOut) := p.relics.foldl (fun (acc, g, hp, mhp) r =>
      if r.isMelted then (r :: acc, g, hp, mhp)
      else
        (runRelics r.modelId).onDeckCardAdded.foldl (fun (curR, curG, curHp, curMax) eff =>
          match eff with
          | .healEveryNCards every heal key =>
              if curHp == 0 || every == 0 then (curR, curG, curHp, curMax)
              else
                let n := curR.internalData.getNatD key 0 + 1
                let curR' := { curR with
                  counter := Int.ofNat (n % every)
                  internalData := curR.internalData.setNatNonZero key n }
                let curHp' := if n % every == 0 then min curMax (curHp + heal) else curHp
                (curR', curG, curHp', curMax)
          | .gainGold amount =>
              let (added, hp', mhp') := applyRunGoldGain runRelics p amount curHp curMax
              (curR, curG + added, hp', mhp')) (r, g, hp, mhp)
        |> fun (r', g', hp', mhp') => (r' :: acc, g', hp', mhp')) ([], gold, currentHp, maxHp)
    ({ p with relics := relicsRev.reverse }, goldOut, hpOut, maxHpOut)

-- ============================================================================
-- Permanent Deck Enchantments & Relic Obtain (`RelicCmd.Obtain`)
-- ============================================================================

private def resolvePickupCards (kind : DeckEnchantment) (amount : Int) (selection : DeckSelection)
    (deck : List CardInstance) (selected : Option (List CardInstanceId)) (rng : Option Rng) :
    Except String (List CardInstance × Option Rng) := do
  let enchant := kind.applyToDeckCard amount
  match selection with
  | .all =>
      unless selected.isNone do throw "unexpected deck enchantment selection"
      let deck ← deck.mapM fun c => if kind.canEnchant c then enchant c else pure c
      return (deck, rng)
  | .random count =>
      unless selected.isNone do throw "unexpected deck enchantment selection"
      let some parent := rng | throw "missing player non-combat generation RNG"
      let candidates := deck.zipIdx.filter (fun (c, _) => kind.canEnchant c)
      let (shuffled, next) := Rng.unstableShuffle candidates parent
      let deck ← (shuffled.take count).foldlM (fun current (c, index) => do
        let updated ← enchant c
        pure (current.set index updated)) deck
      return (deck, some next)
  | .range min max =>
      let candidates := deck.filter (kind.canEnchant ·)
      if candidates.length ≤ min then
        unless selected.isNone do throw "unexpected deck enchantment selection"
        let deck ← deck.mapM fun c => if kind.canEnchant c then enchant c else pure c
        return (deck, rng)
      else
        let some ids := selected | throw "missing deck enchantment selection"
        unless min ≤ ids.length && ids.length ≤ max && ids.eraseDups.length == ids.length do
          throw "invalid deck enchantment selection"
        -- `FromDeckForEnchantment` returns the submitted instances in selection order.
        let deck ← ids.foldlM (fun current id => do
          let some card := candidates.find? (·.instanceId == id) | throw "invalid deck enchantment selection"
          let updated ← enchant card
          return current.set (current.findIdx (·.instanceId == id)) updated) deck
        return (deck, rng)
  | .shuffledRange min max =>
      let some parent := rng | throw "missing player non-combat generation RNG"
      let candidates := deck.filter (kind.canEnchant ·)
      let (_, next) := Rng.unstableShuffle candidates parent
      if candidates.length ≤ min then
        unless selected.isNone do throw "unexpected deck enchantment selection"
        let deck ← deck.mapM fun c => if kind.canEnchant c then enchant c else pure c
        return (deck, some next)
      else
        let some ids := selected | throw "missing deck enchantment selection"
        unless min ≤ ids.length && ids.length ≤ max && ids.eraseDups.length == ids.length do
          throw "invalid deck enchantment selection"
        let deck ← ids.foldlM (fun current id => do
          let some card := candidates.find? (·.instanceId == id) | throw "invalid deck enchantment selection"
          let updated ← enchant card
          return current.set (current.findIdx (·.instanceId == id)) updated) deck
        return (deck, some next)

/-- Fixed-size deck prompts auto-resolve when all eligible cards fit.
    Ref: `CardSelectCmd.cs:365–380,573–611`. -/
def selectDeckInstances (eligible : List CardInstanceId) (count : Nat)
    (selected : Option (List CardInstanceId)) : Except String (List CardInstanceId) :=
  if eligible.length ≤ count then
    if selected.isNone then .ok eligible else .error "unexpected automatic deck selection"
  else match selected with
    | none => .error "missing deck selection"
    | some ids =>
      if ids.length == count && ids.eraseDups.length == count && ids.all eligible.contains then .ok ids
      else .error "invalid deck selection"

private def upgradeDeckInstances (lookup : CardUpgradeLookup) (deck : List CardInstance)
    (ids : List CardInstanceId) : Except String (List CardInstance) :=
  deck.mapM fun c => if ids.contains c.instanceId then Command.upgradeCardWith lookup c else pure c

/-- `StableShuffle(...).Take(count)`: sort only eligible cards. The parent advances
    once even when no cards qualify (`ListExtensions.cs:22–31,45–48`). -/
def stableUpgradeTargets (eligible : List CardInstance) (count : Nat) (rng : Rng) :
    List CardInstanceId × Rng :=
  let (shuffled, next) := Rng.unstableShuffle (eligible.mergeSort Command.stableCombatCardOrder) rng
  ((shuffled.take count).map (·.instanceId), next)

private def upgradeRandomDeck (lookup : CardUpgradeLookup) (cardType : Option CardType)
    (count : Nat) (deck : List CardInstance) (rng : Option Rng) :
    Except String (List CardInstance × Option Rng) := do
  let some parent := rng | throw "missing player non-combat generation RNG"
  let eligible := deck.filter fun c => cardType.all (· == c.cardType) && Command.canOfferCardUpgradeWith lookup c
  let (ids, next) := stableUpgradeTargets eligible count parent
  return (← upgradeDeckInstances lookup deck ids, some next)

/-- Permanent upgrades after victory, before rolling rewards (`WarHammer.cs:19–33`).
    Use the player's live stream, including any changes during the battle. -/
def applyVictoryDeckUpgrades (runRelics : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (room : RoomType) (p : Player) : Except String Player := do
  if !p.isActiveForHooks then return p
  let mut owner := p
  for r in p.relics do
    if r.isMelted then continue
    if let some (target, count) := (runRelics r.modelId).upgradeDeckOnVictory then
      if room == target then
        let (deck, next) ← upgradeRandomDeck lookup none count owner.deck owner.nonCombatGenerationRng
        owner := { owner with deck, nonCombatGenerationRng := next }
  return owner

/-- Use the same damage and death-prevention hooks as combat, but without combat
    piles or an active turn (`CreatureCmd.cs:285`, `FragrantMushroom.cs:31`). -/
private def applyPickupDamage (behaviors : Option (CombatState → BehaviorRegistry))
    (rs : RunState) (p : Player) (hp maxHp amount : Nat) (props : ValueProp) :
    Except String (Player × Nat × Nat) := do
  let some registry := behaviors | throw "missing damage hooks for relic pickup"
  let pc : Creature := { id := p.creatureId, modelId := p.characterId, playerId := some p.playerId
                         side := .player, currentHp := hp, maxHp }
  let state : CombatState :=
    { isInProgress := false, allies := [pc], players := [p], modifiers := rs.modifiers
      badges := rs.badges, runModels := rs.runModels, dominion := rs.dominion, roomType := rs.currentRoom }
  let (next, _) := Command.damageSingleTarget state (registry state) pc.id (Dec.ofNat amount) props none none
  if let some error := next.deathEffectError then throw error
  let some player := next.findPlayer p.playerId | throw "pickup damage lost its player"
  let some creature := next.findCreature pc.id | throw "pickup damage lost the player creature"
  return (player, creature.currentHp, creature.maxHp)

private def duplicateDeckCardPickup (runRelics : RunRelicRegistry) (owner : Player) (gold currentHp maxHp : Nat)
    (nextCardId : CardInstanceId) (selected : Option (List CardInstanceId)) :
    Except String (Player × Nat × Nat × Nat × CardInstanceId) := do
  let eligible := owner.deck.filter (·.cardType != .quest)
  if eligible.isEmpty then
    unless selected.isNone || selected == some [] do throw "unexpected deck duplicate selection"
    return (owner, gold, currentHp, maxHp, nextCardId)
  else
    let some [cid] := selected | throw "missing or invalid deck duplicate selection"
    let some src := eligible.find? (·.instanceId == cid) | throw "invalid deck duplicate selection"
    let fresh := owner.deck.foldl (fun n c => max n (c.instanceId + 1)) nextCardId
    let cloned : CardInstance :=
      { src with instanceId := fresh, ownerId := owner.playerId, deckVersionId := none, isCanonical := false }
    let withCard := { owner with deck := owner.deck ++ [cloned] }
    let (owner', gold', hp', maxHp') := afterDeckCardAdded runRelics withCard gold currentHp maxHp
    return (owner', gold', hp', maxHp', fresh + 1)

/-- Obtain a resolved run relic and apply its pickup program to the owning player's permanent deck,
    gold, max HP / heal, or potion slots, returning `(nav, currentHp, maxHp, nextCardId)`. -/
def obtainRunRelicWithState (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup)
    (nav : RunNavigationState) (currentHp maxHp : Nat) (nextCardId : CardInstanceId)
    (pid : PlayerId) (mid : ModelId) (selected : Option (List CardInstanceId) := none)
    (behaviors : Option (CombatState → BehaviorRegistry) := none) :
    Except String (RunNavigationState × Nat × Nat × CardInstanceId) := do
  let beh := runRelics mid
  let some rarity := beh.rarity | throw s!"unsupported relic obtain: {mid.entry}"
  let some owner := nav.runState.players.find? (·.playerId == pid) | throw s!"unknown relic recipient: {pid}"
  let relic : RelicInstance := { modelId := mid, rarity, counter := beh.initialCounter }
  let owner := { owner with relics := owner.relics ++ [relic] }
  let nav := { nav with grabBag := nav.grabBag.removeRelic mid }
  let rngs := nav.rngsFor pid
  let (owner, currentHp, maxHp) ← match beh.pickup with
    | .upgradeRandomDeckCards _ _ (loss + 1) =>
        applyPickupDamage behaviors nav.runState owner currentHp maxHp (loss + 1) DamageProps.nonCardHpLoss
    | _ => pure (owner, currentHp, maxHp)
  let (deck, next) ← match beh.pickup with
    | .enchantDeck kind amount selection =>
        resolvePickupCards kind amount selection owner.deck selected rngs.nonCombatGeneration
    | .upgradeRandomDeckCards cardType count _ => do
        unless selected.isNone do throw "unexpected deck upgrade selection"
        upgradeRandomDeck upgradeSpec cardType count owner.deck rngs.nonCombatGeneration
    | .upgradeDeckCards count => do
        let eligible := owner.deck.filter (Command.canOfferCardUpgradeWith upgradeSpec)
        let ids ← selectDeckInstances (eligible.map (·.instanceId)) count selected
        pure (← upgradeDeckInstances upgradeSpec owner.deck ids, rngs.nonCombatGeneration)
    | .upgradeLastBasic tags => do
        unless selected.isNone do throw "unexpected deck upgrade selection"
        let ids := tags.filterMap fun tag =>
          owner.deck.foldl (fun last c =>
            if c.rarity == .basic && c.hasTag tag then some c.instanceId else last) none
        pure (← upgradeDeckInstances upgradeSpec owner.deck ids, rngs.nonCombatGeneration)
    | .removeDeckCards count _ => do
        let eligible := owner.deck.filter CardInstance.isRemovable
        let ids ← selectDeckInstances (eligible.map (·.instanceId)) count selected
        pure (owner.deck.filter (fun c => !ids.contains c.instanceId), rngs.nonCombatGeneration)
    | .duplicateDeckCard =>
        pure (owner.deck, rngs.nonCombatGeneration)
    | _ => do
        unless selected.isNone do throw "unexpected deck enchantment selection"
        pure (owner.deck, rngs.nonCombatGeneration)
  let nav := if next.isSome then nav.setPlayerRngs pid { rngs with nonCombatGeneration := next } else nav
  let (nav, owner, nextHp, nextMaxHp, nextIdOut) ← match beh.pickup with
    | .setGoldZero => do
        unless nav.runState.players.length == 1 do throw s!"unsupported multiplayer gold for {mid.entry}"
        pure ({ nav with runState.gold := 0 }, { owner with deck }, currentHp, maxHp, nextCardId)
    | .gainGold amount => do
        unless nav.runState.players.length == 1 do throw s!"unsupported multiplayer gold for {mid.entry}"
        let (gained, hp', mhp') := applyRunGoldGain runRelics owner amount currentHp maxHp
        pure ({ nav with runState.gold := nav.runState.gold + gained }, { owner with deck }, hp', mhp', nextCardId)
    | .gainMaxHp amount healFull =>
        let newMax := maxHp + amount
        let newHp :=
          if currentHp == 0 then 0
          else if healFull then newMax
          else min newMax (currentHp + amount)
        pure (nav, { owner with deck }, newHp, newMax, nextCardId)
    | .healPercent percent =>
        pure (nav, owner, min maxHp (currentHp + maxHp * percent / 100), maxHp, nextCardId)
    | .removeDeckCards _ (damage + 1) => do
        let (p, hp, cap) ← applyPickupDamage behaviors nav.runState { owner with deck } currentHp maxHp
          (damage + 1) DamageProps.nonCardUnpowered
        pure (nav, p, hp, cap, nextCardId)
    | .gainMaxPotionSlots count =>
        let updated := { owner with deck, potions := owner.potions ++ List.replicate count none }
        pure (nav, updated, currentHp, maxHp, nextCardId)
    | .duplicateDeckCard => do
        unless nav.runState.players.length == 1 do throw s!"unsupported multiplayer duplicate for {mid.entry}"
        let (owner', gold', hp', mhp', nextId') ←
          duplicateDeckCardPickup runRelics owner nav.runState.gold currentHp maxHp nextCardId selected
        pure ({ nav with runState.gold := gold' }, owner', hp', mhp', nextId')
    | _ => pure (nav, { owner with deck }, currentHp, maxHp, nextCardId)
  let nav' := { nav with runState.players := nav.runState.players.map fun p =>
    if p.playerId == pid then owner else p }
  return (nav', nextHp, nextMaxHp, nextIdOut)

/-- Obtain a resolved run relic and apply its pickup program to the owning player's permanent deck,
    gold, max HP / heal, or potion slots, returning `(nav, currentHp, maxHp)`. -/
def obtainRunRelicWithHp (runRelics : RunRelicRegistry) (nav : RunNavigationState)
    (currentHp maxHp : Nat) (pid : PlayerId) (mid : ModelId)
    (selected : Option (List CardInstanceId) := none) : Except String (RunNavigationState × Nat × Nat) :=
  (obtainRunRelicWithState runRelics (fun _ => none) nav currentHp maxHp 0 pid mid selected).map
    fun (nav', hp', max', _) => (nav', hp', max')

/-- Obtain a resolved run relic when the caller does not track permanent HP separately. -/
def obtainRunRelic (runRelics : RunRelicRegistry) (nav : RunNavigationState) (pid : PlayerId) (mid : ModelId)
    (selected : Option (List CardInstanceId) := none) : Except String RunNavigationState :=
  (obtainRunRelicWithHp runRelics nav 0 0 pid mid selected).map Prod.fst

-- ============================================================================
-- Run Card Modifiers & Deck Addition (`CardCmd.AddToDeck`, Reward/Shop Hooks)
-- ============================================================================

structure RunCardResolution where
  cards : List CardInstance
  rewardsRng : Option Rng
  relics : List RelicInstance

private def upgradeFromEgg (upgradeSpec : CardUpgradeLookup) (stage : RunCardStage)
    (cardType : CardType) (baseOnly : Bool) (card : CardInstance) : Except String CardInstance :=
  if card.cardType != cardType then .ok card
  else
    match stage with
    | .reward true .. => .ok card
    | .addToDeck =>
        if baseOnly && card.upgradeLevel > 0 then .ok card
        else Command.upgradeCardWith upgradeSpec card
    | _ => Command.upgradeCardWith upgradeSpec card

private def enchantDetached (kind : DeckEnchantment) (amount : Int) (card : CardInstance) :
    Except String CardInstance :=
  if kind.canEnchant card false then kind.applyToCard amount card false else .ok card

private def passiveCardModifier (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup)
    (stage : RunCardStage) (relic : RelicInstance) :
    Option (CardInstance → Except String CardInstance) :=
  if relic.isMelted then none else
    match (runRelics relic.modelId).cardModifier with
    | .enchantDetached kind amount rewardsOnly =>
        if !rewardsOnly then some (enchantDetached kind amount)
        else match stage with
          | .reward .. => some (enchantDetached kind amount)
          | _ => none
    | .eggUpgrade cardType baseOnly => some (upgradeFromEgg upgradeSpec stage cardType baseOnly)
    | _ => none

private def consumeOnCardReward (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup) (r : RelicInstance) :
    Option ((CardInstance → Except String CardInstance) × Int) :=
  if r.isMelted then none else
    match (runRelics r.modelId).cardModifier with
    | .consumeRewardEnchant kind amount maxUses =>
        if r.counter ≤ 0 then some (enchantDetached kind amount, Int.ofNat maxUses) else none
    | .consumeRewardUpgrade maxUses =>
        if r.counter < Int.ofNat maxUses then some (Command.upgradeCardWith upgradeSpec, Int.ofNat r.counter.toNat + 1)
        else none
    | _ => none

private def lavaLampRewards (upgradeSpec : CardUpgradeLookup) (relic : RelicInstance)
    (cards : List CardInstance) : Except String (List CardInstance) :=
  if relic.counter == 0 then cards.mapM (Command.upgradeCardWith upgradeSpec)
  else if relic.counter == 1 || !(cards.any fun c =>
    (upgradeSpec c.modelId.entry).elim true (fun spec => c.upgradeLevel < spec.1)) then
    pure cards
  else throw "missing Lava Lamp damage state"

private def modifyNewDeckCard (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup) (owner : Player)
    (card : CardInstance) : Except String CardInstance :=
  if !owner.isActiveForHooks || card.ownerId != owner.playerId then .ok card else
    owner.relics.foldlM (fun current relic =>
      match passiveCardModifier runRelics upgradeSpec .addToDeck relic with
      | none => pure current
      | some modify => modify current) card

private def enchantRandomReward (kind : DeckEnchantment) (amount : Int) (cards : List CardInstance)
    (rng : Option Rng) : Except String (List CardInstance × Option Rng) := do
  let candidates := cards.zipIdx.filter (fun (c, _) => kind.canEnchant c false)
  if h : candidates.length > 0 then
    let some rng := rng | throw "missing player rewards RNG"
    let sample := rng.nextInt candidates.length
    let (card, index) := candidates[sample.1]'(Rng.nextInt_lt rng h)
    let enchanted ← kind.applyToCard amount card false
    return (cards.set index enchanted, some sample.2)
  else return (cards, rng)

/-- Modeled late reward and merchant hooks process lists in relic order; actual acquisition
    dispatches all hooks for each fresh card before inserting it. Offer indices remain stable. -/
def modifyRunCards (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup) (owner : Player)
    (stage : RunCardStage) (cards : List CardInstance) (rewardsRng : Option Rng := none) :
    Except String RunCardResolution := do
  let mut result : RunCardResolution := { cards, rewardsRng, relics := owner.relics }
  if !owner.isActiveForHooks then return result
  match stage with
  | .addToDeck => return { result with cards := ← cards.mapM (modifyNewDeckCard runRelics upgradeSpec owner) }
  | .reward _ _ true _ => return result
  | _ =>
      let mut consumed : List (Nat × Int) := []
      for (relic, index) in owner.relics.zipIdx do
        if relic.isMelted then continue
        let modKind := (runRelics relic.modelId).cardModifier
        if let .reward _ isCardReward _ inCombatRoom := stage then
          match modKind with
          | .lavaLampUpgrade =>
              if inCombatRoom then
                result := { result with cards := ← lavaLampRewards upgradeSpec relic result.cards }
                continue
          | .enchantRandomReward kind amount =>
              let (cards, rewardsRng) ← enchantRandomReward kind amount result.cards result.rewardsRng
              result := { result with cards, rewardsRng }
              continue
          | _ =>
              if isCardReward then
                if let some (modify, next) := consumeOnCardReward runRelics upgradeSpec relic then
                  result := { result with cards := ← result.cards.mapM modify }
                  consumed := (index, next) :: consumed
                  continue
        if let some modify := passiveCardModifier runRelics upgradeSpec stage relic then
          result := { result with cards := ← result.cards.mapM modify }
      -- Successful modifiers consume their charge in AfterModifyingCardRewardOptions.
      let relics := consumed.reverse.foldl (fun rs (index, counter) =>
        rs.modify index fun r => { r with counter }) result.relics
      return { result with relics }

/-- Assign the acquired card its permanent identity, applying the pre-insertion hooks to the fresh instance. -/
def addNewCardToDeck (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup) (owner : Player)
    (source : CardInstance) (id : CardInstanceId) : Except String Player := do
  let fresh := { source with instanceId := id, ownerId := owner.playerId, deckVersionId := none, isCanonical := false }
  let card ← modifyNewDeckCard runRelics upgradeSpec owner fresh
  return { owner with deck := owner.deck ++ [card] }

end Sts2Model.Run
