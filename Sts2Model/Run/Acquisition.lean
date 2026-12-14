/-
  Out-of-combat Run acquisition & navigation: `RunNavigationState`, map advancement,
  Dread dominion setup, permanent relic pickup (`obtainRunRelicWithHp`), and reward/shop/deck
  card modifications (`modifyRunCards`, `addNewCardToDeck`).
  All concrete relic rules are injected generically via `RunRelicRegistry` (zero `Content` imports).
-/
import Sts2Model.Hook.RunBehavior
import Sts2Model.Model.History
import Sts2Model.Run.MapFinalization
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
  transformations : Option Rng := none
  deriving Repr, DecidableEq

/-- Extended run navigation wrapper bundling `RunState`, `UnknownMapPointOdds`, `RelicGrabBag`,
    and visited coordinates on the current `ActMap`. -/
structure RunNavigationState where
  runState     : RunState
  actMap       : ActMap
  eventOnlyAct : Option Nat := none
  markedCombats : List (PlayerId × ModelId × List MapCoord) := []
  markedCombatHistory : List (Nat × PlayerId × ModelId) := []
  currentCoord : MapCoord
  visited      : List MapCoord := []
  unknownOdds  : UnknownMapPointOdds := {}
  grabBag      : RelicGrabBag := {}
  rarityOdds   : CardRarityOddsF32 := {}
  potionOdds   : PotionRewardOdds := {}
  playerRngs   : List (PlayerId × PlayerRunRngs) := []
  relicCardHistory : List RunHistoryEntryEx := []
  /-- `PlayerCmd.CompleteQuest`: act, total floor, owner, quest card. -/
  completedQuests : List (Nat × Nat × PlayerId × ModelId) := []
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
  | .gainGoldUntilPurchase _ => (r, currentHp)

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

/-- `Hook.ModifyUnknownMapPointRoomTypes`: relics and permanent deck listeners.
    The roll precedes `BeforeRoomEntered` (`Dowsing.cs:69–83`). -/
def effectiveUnknownRoomBlacklist (runRelics : RunRelicRegistry) (players : List Player)
    (base : List RoomType := []) : List RoomType :=
  players.foldl (fun acc p =>
    if !p.isActiveForHooks then acc
    else
      let blocked := p.relics.foldl (fun inner r =>
        if r.isMelted then inner else inner ++ (runRelics r.modelId).unknownRoomBlacklist) acc
      p.deck.foldl (fun inner c =>
        match c.unknownPointQuest with
        | some q =>
            if c.internalData.getNatD InternalKey.questRoomsEntered + 1 >= q.visits then
              inner ++ q.finalBlacklist
            else inner
        | none => inner) blocked) base

/-- `LanternKey.cs:21–28`: true if an active player holds a permanent-deck `ForcedEventQuest`
    targeting `actIndex`. -/
def hasForcedEventQuestForAct (players : List Player) (actIndex : Nat) : Bool :=
  players.any fun p => p.isActiveForHooks && p.deck.any fun c =>
    c.forcedEventQuest.any (·.actIndex == actIndex)

/-- The map modifier replaces even an event exclusion from the base roll.
    A sample is still consumed by the caller (UnknownMapPointOdds.cs). -/
def RunNavigationState.unknownExclusions (nav : RunNavigationState) (reg : RunRelicRegistry)
    (base : List RoomType := []) : List RoomType :=
  if nav.eventOnlyAct == some nav.runState.currentActIndex ||
      hasForcedEventQuestForAct nav.runState.players nav.runState.currentActIndex then
    [.monster, .elite, .treasure, .shop]
  else effectiveUnknownRoomBlacklist reg nav.runState.players base

/-- Roll next unknown map point room type respecting active `ModifyUnknownMapPointRoomTypes` hooks. -/
def rollUnknownMapPointWithRelics (runRelics : RunRelicRegistry) (players : List Player)
    (odds : UnknownMapPointOdds) (base : List RoomType) (sample : Dec) :
    RoomType × UnknownMapPointOdds :=
  odds.rollFromSample (effectiveUnknownRoomBlacklist runRelics players base) sample

/-- `PlayerCmd.GainGold(decimal, ...)` out-of-combat hooks (`BowlerHat` `* 1.25`, `DragonFruit` `+1 maxHp` if gain > 0). -/
def applyRunGoldGainDec (runRelics : RunRelicRegistry) (p : Player) (amount : Dec)
    (currentHp maxHp : Nat) : Nat × Nat × Nat :=
  let raw :=
    if !p.isActiveForHooks then amount
    else p.relics.foldl (fun acc r =>
      if r.isMelted then acc
      else acc.mul (runRelics r.modelId).goldGainMultiplier) amount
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

/-- `PlayerCmd.GainGold` for integral gold amounts. -/
def applyRunGoldGain (runRelics : RunRelicRegistry) (p : Player) (amount currentHp maxHp : Nat) :
    Nat × Nat × Nat :=
  applyRunGoldGainDec runRelics p (Dec.ofNat amount) currentHp maxHp

/-- `Hook.ShouldAllowFreeTravel` (`WingedBoots.cs:47–55`): solo only, while uses remain. -/
def shouldAllowFreeTravel (runRelics : RunRelicRegistry) (players : List Player) : Bool :=
  players.length == 1 && players.any fun p =>
    p.isActiveForHooks && p.relics.any fun r =>
      !r.isMelted && match (runRelics r.modelId).freeTravelMaxUses with
        | some maxUses => r.counter < Int.ofNat maxUses
        | none => false

private def spendFreeTravel (beh : RunRelicBehavior) (r : RelicInstance) : RelicInstance :=
  match beh.freeTravelMaxUses with
  | some maxUses => if r.counter < Int.ofNat maxUses then { r with counter := r.counter + 1 } else r
  | none => r

/-- Room-entry effects including conditional gold gain (`MawBank`) and free-travel charges (`WingedBoots`). -/
def afterRunRoomEnteredFull (runRelics : RunRelicRegistry) (room : RoomType)
    (mapPointType : MapPointType) (isSubroom usedFreeTravel : Bool) (player : Player)
    (gold currentHp maxHp : Nat) : Player × Nat × Nat × Nat :=
  if !player.isActiveForHooks then (player, gold, currentHp, maxHp)
  else
    let (relicsRev, gFinal, hpFinal, maxFinal) := player.relics.foldl (fun (acc, g, hp, mhp) r =>
      if r.isMelted then (r :: acc, g, hp, mhp)
      else
        let beh := runRelics r.modelId
        let (r', g', hp', mhp') := beh.roomEntered.foldl (fun (curR, curG, curHp, curMax) eff =>
          match eff with
          | .gainGoldUntilPurchase amount =>
              if !isSubroom && !curR.internalData.getBoolD InternalKey.mawBankBought then
                let (gained, nextHp, nextMax) := applyRunGoldGain runRelics player amount curHp curMax
                (curR, curG + gained, nextHp, nextMax)
              else (curR, curG, curHp, curMax)
          | _ =>
              let (nextR, nextHp) := applyRoomEnteredEffect room mapPointType isSubroom player.deck.length curHp curMax curR eff
              (nextR, curG, nextHp, curMax)) (r, g, hp, mhp)
        let r'' := if usedFreeTravel && !isSubroom then spendFreeTravel beh r' else r'
        (r'' :: acc, g', hp', mhp')) ([], gold, currentHp, maxHp)
    ({ player with relics := relicsRev.reverse }, gFinal, hpFinal, maxFinal)

def enterMapPointFull (runRelics : RunRelicRegistry) (nav : RunNavigationState)
    (dest : MapCoord) (room : RoomType) (pointType : MapPointType) (currentHp maxHp : Nat) :
    RunNavigationState × Nat × Nat × Bool :=
  let hasDirectEdge := nav.actMap.hasEdge nav.currentCoord dest
  let canFly := !hasDirectEdge && shouldAllowFreeTravel runRelics nav.runState.players &&
    dest.row == nav.currentCoord.row + 1
  if hasDirectEdge || canFly then
    let (playersRev, gFinal, hpFinal, maxFinal) := nav.runState.players.foldl (fun (acc, g, hp, mhp) p =>
      let (p', g', hp', mhp') := afterRunRoomEnteredFull runRelics room pointType false canFly p g hp mhp
      (p' :: acc, g', hp', mhp')) ([], nav.runState.gold, currentHp, maxHp)
    let rs' := { nav.runState with
      gold := gFinal
      currentRoom := room
      players := playersRev.reverse
      totalFloors := nav.runState.totalFloors + 1 }
    ({ nav with
       runState := rs'
     , currentCoord := dest
     , visited := nav.visited ++ [dest] }, hpFinal, maxFinal, true)
  else
    (nav, currentHp, maxHp, false)

/-- `Hook.AfterItemPurchased` (`MawBank.cs:52–69`): positive-gold purchase disables the relic. -/
def afterMerchantPurchase (runRelics : RunRelicRegistry) (player : Player) (goldSpent : Nat) : Player :=
  if !player.isActiveForHooks || goldSpent == 0 then player
  else
    { player with relics := player.relics.map fun r =>
        if !r.isMelted && (runRelics r.modelId).disableOnPurchase then
          { r with internalData := r.internalData.setBool InternalKey.mawBankBought true }
        else r }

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

private def modifyNewDeckCard (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup) (owner : Player)
    (card : CardInstance) : Except String CardInstance :=
  if !owner.isActiveForHooks || card.ownerId != owner.playerId then .ok card else
    owner.relics.foldlM (fun current relic =>
      match passiveCardModifier runRelics upgradeSpec .addToDeck relic with
      | none => pure current
      | some modify => modify current) card

/-- Assign the acquired card its permanent identity, applying the pre-insertion hooks to the fresh instance. -/
def addNewCardToDeck (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup) (owner : Player)
    (source : CardInstance) (id : CardInstanceId) : Except String Player := do
  let fresh := { source with instanceId := id, ownerId := owner.playerId, deckVersionId := none, isCanonical := false }
  let card ← modifyNewDeckCard runRelics upgradeSpec owner fresh
  return { owner with deck := owner.deck ++ [card] }

/-- Reserve above the pre-selection deck, including any cards removed by this pickup. -/
def freshDeckId (deck : List CardInstance) (next : CardInstanceId) : CardInstanceId :=
  deck.foldl (fun n c => max n (c.instanceId + 1)) next

structure DeckAcquisition where
  owner : Player
  gold : Nat
  hp : Nat
  maxHp : Nat
  nextId : CardInstanceId

def DeckAcquisition.gainMaxHp (s : DeckAcquisition) (amount : Nat) : DeckAcquisition :=
  let cap := min Creature.statCap (s.maxHp + amount)
  { s with maxHp := cap, hp := min cap (s.hp + (cap - s.maxHp)) }

private def DeckAcquisition.gainGold (s : DeckAcquisition) (reg : RunRelicRegistry) (amount : Nat) :
    DeckAcquisition :=
  let (added, hp, maxHp) := applyRunGoldGain reg s.owner amount s.hp s.maxHp
  { s with gold := s.gold + added, hp, maxHp }

private def DeckAcquisition.insert (s : DeckAcquisition) (reg : RunRelicRegistry)
    (lookup : CardUpgradeLookup) (card : CardInstance) : Except String DeckAcquisition := do
  let owner ← addNewCardToDeck reg lookup s.owner card s.nextId
  return { s with owner, nextId := s.nextId + 1 }

/-- Dispatch in snapshot order, reading live counters after any nested addition.
    Only the original addition supplies a clone callback (`BingBong.cs:12–20`). -/
private def runDeckAdded (reg : RunRelicRegistry) (s : DeckAcquisition) (card : CardInstance)
    (cloneCard : Option (DeckAcquisition → CardInstance → Except String DeckAcquisition)) :
    Except String DeckAcquisition := do
  if !s.owner.isActiveForHooks then return s
  let mut acc := s
  for r in s.owner.relics, i in [:s.owner.relics.length] do
    if r.isMelted then continue
    for effect in (reg r.modelId).onDeckCardAdded do
      match effect with
      | .gainGold amount => acc := acc.gainGold reg amount
      | .gainMaxHpFor kind amount =>
          if card.cardType == kind then acc := acc.gainMaxHp amount
      | .cloneOnce =>
          if let some addClone := cloneCard then acc ← addClone acc card
      | .healEveryNCards every heal key =>
          if acc.hp == 0 then continue
          let some live := acc.owner.relics[i]? | throw "lost deck listener"
          let n := live.internalData.getNatD key 0 + 1
          let updated := { live with counter := Int.ofNat (n % every),
                                     internalData := live.internalData.setNatNonZero key n }
          acc := { acc with owner.relics := acc.owner.relics.set i updated,
                            hp := if n % every == 0 then min acc.maxHp (acc.hp + heal) else acc.hp }
  return acc

/-- The appended card has already passed `ModifyCardBeingAddedToDeck`. A hook-created
    copy runs both phases but cannot generate another copy (`CardPileCmd.cs:495–542`). -/
private def notifyDeckAddition (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (s : DeckAcquisition) (card : CardInstance) : Except String DeckAcquisition :=
  runDeckAdded reg s card (some fun acc source => do
    let next ← acc.insert reg lookup source
    let some clone := next.owner.deck.getLast? | throw "missing cloned deck card"
    runDeckAdded reg next clone none)

def afterDeckCardAdded (reg : RunRelicRegistry) (lookup : CardUpgradeLookup) (s : DeckAcquisition) :
    Except String DeckAcquisition := do
  let some card := s.owner.deck.getLast? | throw "missing added deck card"
  notifyDeckAddition reg lookup s card

/-- CardPileCmd.cs:476–544 inserts the whole batch before dispatching pile changes.
    This places hook-created copies after both the chosen card and the curse. -/
def DeckAcquisition.addBatch (s : DeckAcquisition) (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (cards : List CardInstance) : Except String DeckAcquisition := do
  let inserted ← cards.foldlM (fun acc card => acc.insert reg lookup card) s
  (inserted.owner.deck.drop s.owner.deck.length).foldlM (notifyDeckAddition reg lookup) inserted

def DeckAcquisition.add (s : DeckAcquisition) (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (card : CardInstance) : Except String DeckAcquisition := do
  afterDeckCardAdded reg lookup (← s.insert reg lookup card)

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
  | .basicTag tag =>
      unless selected.isNone do throw "unexpected deck enchantment selection"
      let deck ← deck.mapM fun c =>
        if c.rarity == .basic && c.hasTag tag && kind.canEnchant c then enchant c else pure c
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

def upgradeDeckInstances (lookup : CardUpgradeLookup) (deck : List CardInstance)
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

/-- `List.Remove` removes the *first* equal save, not necessarily the sampled instance.
    `SerializableCard.cs:73–88` and `SerializableEnchantment.cs:40–55` ignore saved props. -/
def removeStoredCard (relic : RelicInstance) (chosen : CardInstance) : RelicInstance :=
  let enchant := fun (c : CardInstance) => c.enchantment.map (fun e => (e.modelId, e.amount))
  let remaining := relic.storedCards.eraseP fun c =>
    c.modelId == chosen.modelId && c.upgradeLevel == chosen.upgradeLevel && enchant c == enchant chosen
  { relic with storedCards := remaining, counter := Int.ofNat remaining.length }

/-- Restore from the permanent snapshot, not a combat clone (`CardModel.cs:2429–2470`).
    Reapply the enchantment before upgrades. Persistent growth lives in the deck's
    base damage/block and private data; transient costs and combat flags do not survive. -/
private def restoreStoredCard (lookup : CardUpgradeLookup) (factory : CardFactory)
    (pid : PlayerId) (id : CardInstanceId) (saved : CardInstance) : Except String CardInstance := do
  let some base := factory saved.modelId.entry pid id | throw s!"unknown stored card: {saved.modelId.entry}"
  let mut card := { base with internalData := saved.internalData }
  if let some ench := saved.enchantment then
    let some kind := DeckEnchantment.fromModelId ench.modelId
      | throw s!"unsupported stored enchantment: {ench.modelId.entry}"
    card ← kind.applyToCard ench.amount card false
  for _ in [:saved.upgradeLevel] do
    card ← Command.upgradeCardWith lookup card
  return { card with baseDamage := saved.baseDamage, baseBlock := saved.baseBlock }

/-- One living owner's combat-end callback. Sample even the last card, then upgrade
    and dispatch the ordinary deck addition before updating the live relic. -/
def returnStoredDeckCard (reg : RunRelicRegistry) (lookup : CardUpgradeLookup) (factory : CardFactory)
    (s : DeckAcquisition) (index : Nat) (rewards : Option Rng) :
    Except String (DeckAcquisition × Option Rng) := do
  let some relic := s.owner.relics[index]? | throw "missing card storage relic"
  if relic.storedCards.isEmpty then return (s, rewards)
  let some stream := rewards | throw "missing player Rewards RNG"
  let (some saved, next) := stream.nextItem relic.storedCards | throw "missing sampled card"
  let ready := { s with nextId := freshDeckId s.owner.deck s.nextId }
  let card ← restoreStoredCard lookup factory s.owner.playerId ready.nextId saved
  let result ← ready.add reg lookup (← Command.upgradeCardWith lookup card)
  let relics := result.owner.relics.modify index (removeStoredCard · saved)
  return ({ result with owner.relics := relics }, some next)

/-- Player.MeltRelicInternal keeps the relic in its slot; only the oldest live
    wax instance stops listening, even if several have the same model ID. -/
def meltFirstWax : List RelicInstance → List RelicInstance
  | [] => []
  | r :: rs =>
      if r.isWax && !r.isMelted then { r with isMelted := true } :: rs
      else r :: meltFirstWax rs

/-- ToyBox.cs:99–116 counts even fights on which no wax relic remains. -/
def advanceWax (owner : Player) (index count interval : Nat) (relic : RelicInstance) : Player :=
  let prior := relic.internalData.getNatD InternalKey.waxCombats
  if prior ≥ count * interval then owner
  else
    let seen := prior + 1
    let item := { relic with counter := Int.ofNat (seen % interval)
                             internalData := relic.internalData.setNatNonZero InternalKey.waxCombats seen }
    let relics := owner.relics.set index item
    { owner with relics := if seen % interval == 0 then meltFirstWax relics else relics }

/-- Permanent upgrades and in-place replacements after victory, before rolling rewards
    (`WarHammer.cs:19–33`, `SwordOfStone.cs:40–51`, `RelicCmd.cs:74–82`).
    Use the player's live stream, including any changes during the battle. -/
def applyVictoryRelics (runRelics : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (factory : CardFactory) (room : RoomType) (initial : DeckAcquisition) (rewards : Option Rng) :
    Except String (DeckAcquisition × Option Rng) := do
  if !initial.owner.isActiveForHooks then return (initial, rewards)
  let mut acc := initial
  let mut stream := rewards
  for i in [:initial.owner.relics.length] do
    let mut owner := acc.owner
    let some r := owner.relics[i]? | throw "lost victory listener"
    if r.isMelted then continue
    let behavior := runRelics r.modelId
    match behavior.pickup with
    | .waxRelics count interval => owner := advanceWax owner i count interval r
    | .storeDeckCards _ =>
        if acc.hp > 0 then
          let (result, next) ← returnStoredDeckCard runRelics lookup factory acc i stream
          acc := result
          stream := next
          owner := result.owner
    | _ => pure ()
    if let some (target, threshold, replacement) := behavior.replaceOnVictory then
      if room == target then
        let counter := r.counter + 1
        let updated ← if counter < threshold then pure { r with counter } else do
          let next := runRelics replacement
          let some rarity := next.rarity | throw s!"unknown replacement relic: {replacement.entry}"
          unless next.pickup == .none do throw s!"unsupported replacement pickup: {replacement.entry}"
          pure { modelId := replacement, rarity, counter := next.initialCounter }
        owner := { owner with relics := owner.relics.set i updated }
    if let some (target, count) := behavior.upgradeDeckOnVictory then
      if room == target then
        let (deck, next) ← upgradeRandomDeck lookup none count owner.deck owner.nonCombatGenerationRng
        owner := { owner with deck, nonCombatGenerationRng := next }
    if let some (target, every) := behavior.upgradeDeckEveryNCombats then
      if room == target && every > 0 then
        let seen := r.counter + 1
        owner := { owner with relics := owner.relics.set i { r with counter := seen } }
        if seen % Int.ofNat every == 0 then
          let some generation := owner.nonCombatGenerationRng | throw "missing player non-combat generation RNG"
          let eligible := owner.deck.filter (Command.canOfferCardUpgradeWith lookup)
          let (picked?, next) := generation.nextItem eligible
          let deck ← match picked? with
            | none => pure owner.deck
            | some card => upgradeDeckInstances lookup owner.deck [card.instanceId]
          owner := { owner with deck, nonCombatGenerationRng := some next }
    acc := { acc with owner }
  return (acc, stream)

/-- Use the same damage and death-prevention hooks as combat, but without combat
    piles or an active turn (`CreatureCmd.cs:285`, `FragrantMushroom.cs:31`, `EventModel`). -/
def applyRunDamage (behaviors : Option (CombatState → BehaviorRegistry))
    (rs : RunState) (p : Player) (hp maxHp amount : Nat) (props : ValueProp) :
    Except String (Player × Nat × Nat) := do
  let some registry := behaviors | throw "missing damage hooks for out-of-combat damage"
  let pc : Creature := { id := p.creatureId, modelId := p.characterId, playerId := some p.playerId
                         side := .player, currentHp := hp, maxHp }
  let state : CombatState :=
    { isInProgress := false, allies := [pc], players := [p], modifiers := rs.modifiers
      badges := rs.badges, runModels := rs.runModels, dominion := rs.dominion, roomType := rs.currentRoom }
  let (next, _) := Command.damageSingleTarget state (registry state) pc.id (Dec.ofNat amount) props none none
  if let some error := next.deathEffectError then throw error
  let some player := next.findPlayer p.playerId | throw "out-of-combat damage lost its player"
  let some creature := next.findCreature pc.id | throw "out-of-combat damage lost the player creature"
  return (player, creature.currentHp, creature.maxHp)

private def applyPickupDamage (behaviors : Option (CombatState → BehaviorRegistry))
    (rs : RunState) (p : Player) (hp maxHp amount : Nat) (props : ValueProp) :
    Except String (Player × Nat × Nat) :=
  applyRunDamage behaviors rs p hp maxHp amount props

def removeSelectedCards (deck : List CardInstance) (count : Nat)
    (selected : Option (List CardInstanceId)) : Except String (List CardInstance) := do
  let eligible := deck.filterMap fun c => if c.isRemovable then some c.instanceId else none
  let ids ← selectDeckInstances eligible count selected
  return deck.filter (fun c => !ids.contains c.instanceId)

private def duplicateDeckCardPickup (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (s : DeckAcquisition) (selected : Option (List CardInstanceId)) : Except String DeckAcquisition := do
  let eligible := s.owner.deck.filter (·.cardType != .quest)
  if eligible.isEmpty then
    unless selected.isNone || selected == some [] do throw "unexpected deck duplicate selection"
    return s
  let some [cid] := selected | throw "missing or invalid deck duplicate selection"
  let some src := eligible.find? (·.instanceId == cid) | throw "invalid deck duplicate selection"
  -- Dolly's Mirror calls Add without clonedBy, unlike an AfterCardChangedPiles clone.
  let ready := { s with nextId := freshDeckId s.owner.deck s.nextId }
  ready.add reg lookup src

def loseRunMaxHp (behaviors : Option (CombatState → BehaviorRegistry)) (rs : RunState)
    (s : DeckAcquisition) (amount : Nat) : Except String DeckAcquisition := do
  -- CreatureCmd.cs:961–971 deals the excess damage before reducing maximum HP.
  let cap := max 1 (s.maxHp - amount)
  if s.hp + amount > s.maxHp then
    let (owner, hp, _) ← applyRunDamage behaviors rs s.owner s.hp s.maxHp
      (s.hp + amount - s.maxHp) DamageProps.nonCardHpLoss
    return { s with owner, hp := min cap hp, maxHp := cap }
  return { s with maxHp := cap }

private def losePickupMaxHp (behaviors : Option (CombatState → BehaviorRegistry)) (rs : RunState)
    (s : DeckAcquisition) (amount : Nat) : Except String DeckAcquisition :=
  loseRunMaxHp behaviors rs s amount

private def grantDeckCards (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (factory : CardFactory) (behaviors : Option (CombatState → BehaviorRegistry)) (rs : RunState)
    (s : DeckAcquisition) (entry : String) (count : Nat) (effect : DeckGrantEffect)
    (selected : Option (List CardInstanceId)) : Except String DeckAcquisition := do
  let mut acc := { s with nextId := freshDeckId s.owner.deck s.nextId }
  if let .removeFirst n := effect then
    let deck ← removeSelectedCards acc.owner.deck n selected
    acc := { acc with owner.deck := deck }
  else unless selected.isNone do throw "unexpected deck grant selection"
  if let .loseMaxHpFirst amount := effect then
    acc ← losePickupMaxHp behaviors rs acc amount
    if acc.hp == 0 then return acc  -- `CardPileCmd.Add` rejects a dead owner.
  for _ in [:count] do
    let some card := factory entry acc.owner.playerId acc.nextId | throw s!"unknown granted card: {entry}"
    acc ← acc.add reg lookup card
  if let .gainGoldAfter amount := effect then acc := acc.gainGold reg amount
  return acc

def transformTargets (deck : List CardInstance) (selection : TransformSelection)
    (selected : Option (List CardInstanceId)) : Except String (List CardInstanceId) := do
  match selection with
  | .chosen n _ =>
    selectDeckInstances ((deck.filter fun c => c.cardType != .quest && c.isRemovable).map (·.instanceId)) n selected
  | .chosenToCard _ maxCount =>
    let eligible := (deck.filter fun c => c.cardType != .quest && c.isRemovable).map (·.instanceId)
    if eligible.isEmpty then
      if selected.isNone || selected == some [] then .ok [] else .error "unexpected automatic deck selection"
    else match selected with
      | none => .error "missing deck selection"
      | some ids =>
        if ids.length ≤ maxCount && ids.eraseDups.length == ids.length && ids.all eligible.contains then .ok ids
        else .error "invalid deck selection"
  | .firstBasics _ =>
    unless selected.isNone do throw "unexpected basic card selection"
    return [CardTag.strike, .defend].filterMap fun tag =>
      (deck.find? fun c => c.rarity == .basic && c.hasTag tag).map (·.instanceId)
  | .allBasics =>
    unless selected.isNone do throw "unexpected basic card selection"
    return (deck.filter fun c => c.isRemovable && c.rarity == .basic &&
      (c.hasTag .strike || c.hasTag .defend)).map (·.instanceId)
  | .firstTranscendence pairs =>
    unless selected.isNone do throw "unexpected transcendence card selection"
    match deck.find? fun c =>
      c.modelId.category == ModelCategory.card.slug && (pairs.lookup c.modelId.entry).isSome with
    | none => throw "missing transcendence starter card"
    | some src =>
      unless src.isRemovable do throw "untransformable transcendence starter card"
      return [src.instanceId]
  | .allByModel fromEntry _ _ =>
    unless selected.isNone do throw "unexpected automatic card selection"
    return (deck.filter fun c =>
      c.isRemovable && c.modelId == ModelId.mkCard fromEntry).map (·.instanceId)

private def buildFixedTransformCard (lookup : CardUpgradeLookup) (factory : CardFactory)
    (pid : PlayerId) (nextId : CardInstanceId) (src : CardInstance)
    (entry : String) (requireCompat : Bool) : Except String CardInstance := do
  let some card := factory entry pid nextId | throw s!"unknown transformation card: {entry}"
  let card ← if src.upgradeLevel > 0 && (!requireCompat || Command.canOfferCardUpgradeWith lookup card) then
    Command.upgradeCardWith lookup card else pure card
  match src.enchantment with
  | none => pure card
  | some ench =>
      let some kind := DeckEnchantment.fromModelId ench.modelId
        | throw s!"unsupported transformation enchantment: {ench.modelId.entry}"
      if requireCompat && !kind.canEnchant card false then pure card
      else kind.applyToCard ench.amount card false

/-- CardCmd.cs:378–458. Allocate replacements in request order, remove the originals,
    then append in order of their indices at removal. Individual calls settle immediately. -/
private def transformDeckCards (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (factory : CardFactory) (pool : Player → CardInstance → Except String (List String))
    (nav : RunNavigationState) (s : DeckAcquisition) (selection : TransformSelection)
    (selected : Option (List CardInstanceId)) : Except String (RunNavigationState × DeckAcquisition) := do
  let pid := s.owner.playerId
  let ids ← transformTargets s.owner.deck selection selected
  if ids.isEmpty then return (nav, s)
  let streams := nav.rngsFor pid
  let needsRng := match selection with
    | .chosenToCard .. | .firstTranscendence .. | .allByModel .. => false
    | _ => true
  let mut rng? := streams.transformations
  if needsRng && rng?.isNone then throw "missing player Transformations RNG"
  let mut history := nav.relicCardHistory
  let mut acc := { s with nextId := freshDeckId s.owner.deck s.nextId }
  let groups := match selection with
    | .chosen .. => ids.map List.singleton
    | _ => [ids]
  for group in groups do
    let mut batch : List (Nat × ModelId × CardInstance) := []
    for id in group do
      let some i := acc.owner.deck.findIdx? (·.instanceId == id) | throw "missing transformation target"
      let some src := acc.owner.deck[i]? | throw "invalid deck index"
      unless src.isRemovable && src.ownerId == pid do throw "invalid transformation target"
      let card ← match selection with
        | .chosenToCard entry _ =>
            buildFixedTransformCard lookup factory pid acc.nextId src entry true
        | .firstTranscendence pairs =>
            let some entry := pairs.lookup src.modelId.entry
              | throw s!"missing transcendence target: {src.modelId.entry}"
            buildFixedTransformCard lookup factory pid acc.nextId src entry false
        | .allByModel _ toEntry preserveUpgrades =>
            let some raw := factory toEntry pid acc.nextId | throw s!"unknown transformation card: {toEntry}"
            if preserveUpgrades && src.upgradeLevel > 0 then Command.upgradeCardWith lookup raw else pure raw
        | _ => do
            let some stream := rng? | throw "missing player Transformations RNG"
            let (some entry, next) := stream.nextItem (← pool acc.owner src) | throw "empty transformation pool"
            let some card := factory entry pid acc.nextId | throw s!"unknown transformation card: {entry}"
            rng? := some next
            match selection with
            | .chosen _ true => Command.upgradeCardWith lookup card
            | _ => pure card
      batch := batch ++ [(i, src.modelId, card)]
      acc := { acc with owner.deck := acc.owner.deck.eraseIdx i }
    for (_, original, card) in batch.mergeSort (fun a b => a.1 ≤ b.1) do
      acc ← acc.add reg lookup card
      history := history ++ [.cardTransformation nav.runState.currentActIndex nav.runState.totalFloors
        pid original card.modelId]
  let nav' := if needsRng then nav.setPlayerRngs pid { streams with transformations := rng? } else nav
  return ({ nav' with relicCardHistory := history }, acc)

/-- `CardSelectCmd.FromDeckForTransformation` + `CardCmd.TransformToRandom(_, rng)` using an explicit
    stream (e.g., `EventModel.Rng` in `AromaOfChaos.cs:33`, `MorphicGrove.cs:50`, `WhisperingHollow.cs:66`). -/
def transformDeckCardsWithRng (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (factory : CardFactory) (pool : Player → CardInstance → Except String (List String))
    (nav : RunNavigationState) (s : DeckAcquisition) (count : Nat) (rng : Rng)
    (selected : Option (List CardInstanceId)) : Except String (RunNavigationState × DeckAcquisition × Rng) := do
  let pid := s.owner.playerId
  let eligible := (s.owner.deck.filter fun c => c.cardType != .quest && c.isRemovable).map (·.instanceId)
  let ids ← selectDeckInstances eligible count selected
  if ids.isEmpty then return (nav, s, rng)
  let mut stream := rng
  let mut history := nav.relicCardHistory
  let mut acc := { s with nextId := freshDeckId s.owner.deck s.nextId }
  for id in ids do
    let some i := acc.owner.deck.findIdx? (·.instanceId == id) | throw "missing transformation target"
    let some src := acc.owner.deck[i]? | throw "invalid deck index"
    unless src.isRemovable && src.ownerId == pid do throw "invalid transformation target"
    let (some entry, next) := stream.nextItem (← pool acc.owner src) | throw "empty transformation pool"
    let some card := factory entry pid acc.nextId | throw s!"unknown transformation card: {entry}"
    stream := next
    acc := { acc with owner.deck := acc.owner.deck.eraseIdx i }
    acc ← acc.add reg lookup card
    history := history ++ [.cardTransformation nav.runState.currentActIndex nav.runState.totalFloors
      pid src.modelId card.modelId]
  return ({ nav with relicCardHistory := history }, acc, stream)

/-- `CardSelectCmd.FromDeckGeneric(IsTransformable && Basic, 1)` + `CardCmd.TransformTo<T>`
    creating a fresh canonical replacement (`CardCmd.cs:342–346`, `WoodCarvings.cs:55–59,80–84`). -/
def transformDeckCardToFresh (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (factory : CardFactory) (nav : RunNavigationState) (s : DeckAcquisition)
    (toEntry : String) (selected : Option (List CardInstanceId)) :
    Except String (RunNavigationState × DeckAcquisition) := do
  let pid := s.owner.playerId
  let eligible := (s.owner.deck.filter fun c => c.rarity == .basic && c.isRemovable).map (·.instanceId)
  let ids ← selectDeckInstances eligible 1 selected
  if ids.isEmpty then return (nav, s)
  let mut history := nav.relicCardHistory
  let mut acc := { s with nextId := freshDeckId s.owner.deck s.nextId }
  for id in ids do
    let some i := acc.owner.deck.findIdx? (·.instanceId == id) | throw "missing transformation target"
    let some src := acc.owner.deck[i]? | throw "invalid deck index"
    unless src.rarity == .basic && src.isRemovable && src.ownerId == pid do
      throw "invalid basic transformation target"
    let some card := factory toEntry pid acc.nextId | throw s!"unknown transformation card: {toEntry}"
    acc := { acc with owner.deck := acc.owner.deck.eraseIdx i }
    acc ← acc.add reg lookup card
    history := history ++ [.cardTransformation nav.runState.currentActIndex nav.runState.totalFloors
      pid src.modelId card.modelId]
  return ({ nav with relicCardHistory := history }, acc)

/-- `CardSelectCmd.FromDeckForEnchantment` + `CardCmd.Enchant` (`CardSelectCmd.cs:505–523`,
    `SapphireSeed.cs:49–54`, `WoodCarvings.cs:65–68`, `SelfHelpBook.cs:104–114`). -/
def enchantSelectedDeckCardsFiltered (kind : DeckEnchantment) (amount : Int) (count : Nat)
    (cardType : Option CardType) (deck : List CardInstance) (selected : Option (List CardInstanceId)) :
    Except String (List CardInstance) := do
  let eligible := (deck.filter fun c =>
    kind.canEnchant c true && cardType.all (c.cardType == ·)).map (·.instanceId)
  let ids ← selectDeckInstances eligible count selected
  deck.mapM fun c => if ids.contains c.instanceId then kind.applyToDeckCard amount c else pure c

def enchantSelectedDeckCards (kind : DeckEnchantment) (amount : Int) (count : Nat)
    (deck : List CardInstance) (selected : Option (List CardInstanceId)) :
    Except String (List CardInstance) :=
  enchantSelectedDeckCardsFiltered kind amount count none deck selected

/-- `CardSelectCmd.FromDeckForRemoval` with tag/Basic filter (`Amalgamator.cs:43,57,69–80`). -/
def removeSelectedCardsMatching (tag : CardTag) (basicOnly : Bool) (count : Nat)
    (deck : List CardInstance) (selected : Option (List CardInstanceId)) :
    Except String (List CardInstance) := do
  let eligible := (deck.filter fun c =>
    c.isRemovable && c.hasTag tag && (!basicOnly || c.rarity == .basic)).map (·.instanceId)
  let ids ← selectDeckInstances eligible count selected
  pure (deck.filter fun c => !ids.contains c.instanceId)

def preventsPotionProcurement (reg : RunRelicRegistry) (p : Player) : Bool :=
  p.isActiveForHooks && p.relics.any fun r => !r.isMelted && (reg r.modelId).preventPotionProcurement

/-- The native out-of-combat pool includes potions not eligible for in-combat generation. -/
structure RunPotionSource where
  pool : List RewardPotionCandidate
  modeled : ModelId → Bool

private def stockPotions (reg : RunRelicRegistry) (p : Player) (source : Option RunPotionSource)
    (rng : Option Rng) (slots count : Nat) (newSlotsOnly : Bool) : Except String (Player × Rng) := do
  let some source := source | throw "missing out-of-combat potion pool"
  let some stream := rng | throw "missing player NonCombatGeneration RNG"
  -- Generate the whole batch before trying to procure any potion, even if blocked or full.
  let (batch, next) ← rollDistinctPotions source.pool count stream
  let mut owner := { p with potions := p.potions ++ List.replicate slots none }
  if preventsPotionProcurement reg p then return (owner, next)
  for candidate in batch, i in [:count] do
    unless source.modeled candidate.modelId do throw s!"unknown generated potion: {candidate.modelId.entry}"
    let potion : PotionInstance := ⟨candidate.modelId⟩
    if newSlotsOnly then
      owner := { owner with potions := owner.potions.set (p.potions.length + i) (some potion) }
    else if let some filled := owner.addPotionToFirstEmptySlot potion then
      owner := filled
  return (owner, next)

/-- The removal screen filters before auto-selection. Stable ordinal sorting retains
    the submitted order among copies of the same model (`CardSelectCmd.cs:573–611`). -/
private def storeDeckCards (lookup : CardUpgradeLookup) (owner : Player) (hp count : Nat)
    (selected : Option (List CardInstanceId)) : Except String (List CardInstance × List CardInstance) := do
  let candidates ← if hp == 0 then pure [] else owner.deck.filterM fun card => do
    if !card.isRemovable then return false
    let some (limit, _) := lookup card.modelId.entry | throw s!"unknown deck card: {card.modelId.entry}"
    return card.upgradeLevel < limit
  let ids ← selectDeckInstances (candidates.map (·.instanceId)) count selected
  let cards ← ids.mapM fun id => do
    let some card := candidates.find? (·.instanceId == id) | throw "missing stored deck card"
    return card
  return (owner.deck.filter (fun c => !ids.contains c.instanceId),
          cards.mergeSort (fun a b => decide (a.modelId.entry ≤ b.modelId.entry)))

/-- A route contains the interior rows. Its starting point and boss lie on the
    same column as the grid (GoldenPathActMap.cs:39–72). -/
def linearActMap (route : List MapPointType) : ActMap :=
  let last := route.length + 1
  let points := (MapPointType.ancient :: route).zipIdx.map fun (kind,i) =>
    MapPoint.mk ⟨3,i⟩ kind [⟨3,i+1⟩]
  { mapLength := last, bossPoint := ⟨3,last⟩, points := points ++ [⟨⟨3,last⟩,.boss,[]⟩] }

/-- ActMap.GetAllMapPoints enumerates columns before rows. Reuse saved marks
    when all still refer to combat rooms on the reconstructed map. -/
def markCombatRooms (nav : RunNavigationState) (pid : PlayerId) (mid : ModelId) (count : Nat) :
    Except String RunNavigationState := do
  let some slot := nav.runState.players.findIdx? (·.playerId == pid) | throw "missing map owner"
  let combat := fun (p : MapPoint) => p.pointType == .monster || p.pointType == .elite
  let eligible := (nav.actMap.points.filter combat).mergeSort fun a b =>
    a.coord.col < b.coord.col || (a.coord.col == b.coord.col && a.coord.row ≤ b.coord.row)
  let attach := fun (coords : List MapCoord) =>
    coords.foldl (fun m c => m.addQuest c mid) nav.actMap
  let marks := nav.markedCombats
  if let some (_,_,saved) := marks.find? (fun (p,m,_) => p == pid && m == mid) then
    if saved.all (fun c => (nav.actMap.getPoint c).any combat) then return { nav with actMap := attach saved }
  let others := marks.filter (fun (p,m,_) => p != pid || m != mid)
  let pool := eligible.filterMap fun p =>
    if others.any (fun (_,m,cs) => m == mid && cs.contains p.coord) then none else some p.coord
  let rng := Rng.ofSeed (nav.runState.rngSet.seed + slot.toUInt64 + xxh64String mid.entry)
  let selected := (Rng.unstableShuffle pool rng).1.take count
  return { nav with markedCombats := others ++ [(pid, mid, selected)], actMap := attach selected }

/-- `SpoilsMap.cs:63–98` (`ModifyGeneratedMapLate` + `AfterMapGenerated`): locate the first
    treasure node on `actMap`, store its coordinate on matching `spoilsMapQuest` deck cards,
    and attach the quest marker to that map point. -/
def attachSpoilsMapToActMap (players : List Player) (actMap : ActMap) (actIndex : Nat) :
    List Player × ActMap :=
  match actMap.firstTreasureCoord? with
  | none => (players, actMap)
  | some coord =>
      players.foldl (fun (accPlayers, m) p =>
        if !p.isActiveForHooks then (accPlayers ++ [p], m)
        else
          let (deck', m') := p.deck.foldl (fun (accDeck, mapCur) c =>
            match c.spoilsMapQuest with
            | some q =>
                if q.actIndex == actIndex then
                  let c' := { c with spoilsMapQuest := some { q with coord := some (coord.col, coord.row) } }
                  (accDeck ++ [c'], mapCur.addQuest coord c.modelId)
                else (accDeck ++ [c], mapCur)
            | none => (accDeck ++ [c], mapCur)) ([], m)
          (accPlayers ++ [{ p with deck := deck' }], m')) ([], actMap)

/-- ModifyGeneratedMapLate, AfterMapGenerated, then RemoveStaleVisitedMapCoords.
    Combat marks are act-local and cleared on act transition. Revalidate them
    on regeneration, including an immediate path replacement on pickup. -/
private def finishGeneratedMap (nav : RunNavigationState) (reg : RunRelicRegistry) :
    Except String RunNavigationState := do
  let m := nav.actMap
  let mut updated := nav
  for p in nav.runState.players do
    if !p.isActiveForHooks then continue
    for r in p.relics do
      if r.isMelted then continue
      if let .markCombatRooms count := (reg r.modelId).pickup then
        if nav.markedCombats.any (fun (pid,id,_) => pid == p.playerId && id == r.modelId) then
          updated ← markCombatRooms updated p.playerId r.modelId count
  let (players, marked) := attachSpoilsMapToActMap nav.runState.players updated.actMap nav.runState.currentActIndex
  let visited := nav.visited.filter fun c => (m.getPoint c).isSome
  return { updated with
    visited, currentCoord := ActMap.lastCoord m.startPoint visited
    runState.players := players, actMap := marked }

/-- Obtain a resolved run relic and apply its pickup program to the owning player's permanent deck,
    gold, max HP / heal, or potion slots, returning `(nav, currentHp, maxHp, nextCardId)`. -/
def obtainRunRelicWithState (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup)
    (nav : RunNavigationState) (currentHp maxHp : Nat) (nextCardId : CardInstanceId)
    (pid : PlayerId) (mid : ModelId) (selected : Option (List CardInstanceId) := none)
    (behaviors : Option (CombatState → BehaviorRegistry) := none)
    (cardFactory : CardFactory := fun _ _ _ => none) (potionSource : Option RunPotionSource := none)
    (transformPool : Player → CardInstance → Except String (List String) :=
      fun _ _ => .error "missing transformation pool") (deferOffers : Bool := false) (isWax : Bool := false)
    (initialData : InternalData := InternalData.empty) :
    Except String (RunNavigationState × Nat × Nat × CardInstanceId) := do
  let beh := runRelics mid
  match beh.pickup with
  | .generatedDeck _ | .cardBundles .. | .offerRewards _ | .grantCardAndOfferRewards ..
  | .classCardGrid .. | .mixedClassRewards | .upgradedClassCard .. | .sampleThenGrant ..
  | .multiplayerCardChoice _ | .tryPotionAndGrant .. | .pullRelicsThenBasics .. | .waxRelics .. | .requiredRelicsThenCurse .. =>
    unless deferOffers do throw "relic offer requires Expedition"
  | _ => pure ()
  let some rarity := beh.rarity | throw s!"unsupported relic obtain: {mid.entry}"
  let some owner := nav.runState.players.find? (·.playerId == pid) | throw s!"unknown relic recipient: {pid}"
  let relic : RelicInstance := { modelId := mid, rarity, counter := beh.initialCounter, isWax, internalData := initialData }
  let (owner, relic, nextCardId) ← match beh.pickup with
    | .storeDeckCards count => do
        let (deck, storedCards) ← storeDeckCards upgradeSpec owner currentHp count selected
        pure ({ owner with deck }, { relic with storedCards, counter := Int.ofNat storedCards.length },
              freshDeckId owner.deck nextCardId)
    | .initWuppy defaultMaxHp =>
        let maxHpVal := relic.internalData.getNatD InternalKey.wuppyMaxHp defaultMaxHp
        let relic' := { relic with
          counter := Int.ofNat maxHpVal
          internalData := relic.internalData.setNatNonZero InternalKey.wuppyMaxHp maxHpVal }
        pure (owner, relic', nextCardId)
    | _ => pure (owner, relic, nextCardId)
  let owner := { owner with relics := owner.relics ++ [relic] }
  let nav := if beh.stackable then nav else { nav with grabBag := nav.grabBag.removeRelic mid }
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
        pure (← removeSelectedCards owner.deck count selected, rngs.nonCombatGeneration)
    | .duplicateDeckCard | .grantDeckCards .. | .grantCardAndOfferRewards .. | .transformDeck ..
    | .storeDeckCards _ =>
        pure (owner.deck, rngs.nonCombatGeneration)
    | _ => do
        unless selected.isNone do throw "unexpected deck enchantment selection"
        pure (owner.deck, rngs.nonCombatGeneration)
  let nav := if next.isSome then nav.setPlayerRngs pid { rngs with nonCombatGeneration := next } else nav
  let (nav, owner, nextHp, nextMaxHp, nextIdOut) ← match beh.pickup with
    | .replacePath solo multi => do
        let map := linearActMap (if nav.runState.players.length > 1 then multi else solo)
        pure ({ nav with actMap := map, eventOnlyAct := some nav.runState.currentActIndex },
          owner, currentHp, maxHp, nextCardId)
    | .markCombatRooms count => do
        pure (← markCombatRooms nav pid mid count, owner, currentHp, maxHp, nextCardId)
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
    | .stockPotions slots count newSlotsOnly => do
        let (p, stream) ← stockPotions runRelics owner potionSource rngs.nonCombatGeneration slots count newSlotsOnly
        pure (nav.setPlayerRngs pid { rngs with nonCombatGeneration := some stream }, p, currentHp, maxHp, nextCardId)
    | .gainMaxPotionSlots count =>
        let updated := { owner with deck, potions := owner.potions ++ List.replicate count none }
        pure (nav, updated, currentHp, maxHp, nextCardId)
    | .transformDeck selection => do
        unless nav.runState.players.length == 1 do throw "unsupported multiplayer transformation"
        let state : DeckAcquisition := ⟨owner, nav.runState.gold, currentHp, maxHp, nextCardId⟩
        let state ← match selection with
          | .firstBasics amount => losePickupMaxHp behaviors nav.runState state amount
          | _ => pure state
        let (nav, result) ← transformDeckCards runRelics upgradeSpec cardFactory transformPool nav state selection selected
        pure ({ nav with runState.gold := result.gold }, result.owner, result.hp, result.maxHp, result.nextId)
    | .duplicateDeckCard => do
        unless nav.runState.players.length == 1 do throw s!"unsupported multiplayer duplicate for {mid.entry}"
        let result ← duplicateDeckCardPickup runRelics upgradeSpec
          ⟨owner, nav.runState.gold, currentHp, maxHp, nextCardId⟩ selected
        pure ({ nav with runState.gold := result.gold }, result.owner, result.hp, result.maxHp, result.nextId)
    | .grantDeckCards entry count effect => do
        unless nav.runState.players.length == 1 do throw s!"unsupported multiplayer deck grant for {mid.entry}"
        let result ← grantDeckCards runRelics upgradeSpec cardFactory behaviors nav.runState
          ⟨owner, nav.runState.gold, currentHp, maxHp, nextCardId⟩ entry count effect selected
        pure ({ nav with runState.gold := result.gold }, result.owner, result.hp, result.maxHp, result.nextId)
    | .grantCardAndOfferRewards entry _ => do
        unless nav.runState.players.length == 1 do throw s!"unsupported multiplayer deck grant for {mid.entry}"
        let result ← grantDeckCards runRelics upgradeSpec cardFactory behaviors nav.runState
          ⟨owner, nav.runState.gold, currentHp, maxHp, nextCardId⟩ entry 1 .none selected
        pure ({ nav with runState.gold := result.gold }, result.owner, result.hp, result.maxHp, result.nextId)
    | .replaceStarterRelic upgrades fallback => do
        unless nav.runState.players.length == 1 do throw s!"unsupported multiplayer starter replacement for {mid.entry}"
        let some idx := owner.relics.findIdx? (·.rarity == .starter) | throw "missing starter relic"
        let orig := owner.relics[idx]!
        let nextEntry := (upgrades.lookup orig.modelId.entry).getD fallback
        let nextMid := ModelId.mkRelic nextEntry
        let nextBeh := runRelics nextMid
        let some nextRarity := nextBeh.rarity | throw s!"unknown replacement relic: {nextEntry}"
        unless nextBeh.pickup == .none do throw s!"unsupported replacement pickup: {nextEntry}"
        let replacement : RelicInstance := { modelId := nextMid, rarity := nextRarity, counter := nextBeh.initialCounter }
        let owner := { owner with relics := owner.relics.set idx replacement }
        let nav := if nextBeh.stackable then nav else { nav with grabBag := nav.grabBag.removeRelic nextMid }
        pure (nav, owner, currentHp, maxHp, nextCardId)
    | _ => pure (nav, { owner with deck }, currentHp, maxHp, nextCardId)
  let nav' := { nav with runState.players := nav.runState.players.map fun p =>
    if p.playerId == pid then owner else p }
  let nav' ← match beh.pickup with
    | .replacePath .. => finishGeneratedMap nav' runRelics
    | _ => pure nav'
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

/-- Execute `EvolveRestSiteOption` (`RelicCmd.Replace` + replacement pickup, e.g. `BYRDPIP` -> `BYRDINE`). -/
def replaceEvolveRelicWithState (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup)
    (nav : RunNavigationState) (currentHp maxHp : Nat) (nextCardId : CardInstanceId)
    (pid : PlayerId) (cardFactory : CardFactory)
    (transformPool : Player → CardInstance → Except String (List String) :=
      fun _ _ => .error "missing transformation pool") :
    Except String (RunNavigationState × Nat × Nat × CardInstanceId × ModelId) := do
  let some owner := nav.runState.players.find? (·.playerId == pid) | throw s!"unknown relic recipient: {pid}"
  unless owner.isActiveForHooks do throw "rest site evolve is not available"
  let some idx := owner.relics.findIdx? (fun r =>
    !r.isMelted && (runRelics r.modelId).addsRestSiteOption == some .evolve && r.counter ≥ 6)
    | throw "rest site evolve option is not available"
  let orig := owner.relics[idx]!
  let some nextMid := (runRelics orig.modelId).restSiteEvolveTarget
    | throw s!"missing evolve replacement target for {orig.modelId.entry}"
  let nextBeh := runRelics nextMid
  let some nextRarity := nextBeh.rarity | throw s!"unknown replacement relic: {nextMid.entry}"
  let replacement : RelicInstance := { modelId := nextMid, rarity := nextRarity, counter := nextBeh.initialCounter }
  let ownerReplaced := { owner with relics := owner.relics.set idx replacement }
  let nav0 := if nextBeh.stackable then nav else { nav with grabBag := nav.grabBag.removeRelic nextMid }
  let (nav1, owner1, nextHp, nextMaxHp, nextIdOut) ← match nextBeh.pickup with
    | .none => pure (nav0, ownerReplaced, currentHp, maxHp, nextCardId)
    | .transformDeck selection => do
        unless nav0.runState.players.length == 1 do throw "unsupported multiplayer transformation"
        let state : DeckAcquisition := ⟨ownerReplaced, nav0.runState.gold, currentHp, maxHp, nextCardId⟩
        let (nav', result) ← transformDeckCards runRelics upgradeSpec cardFactory transformPool nav0 state selection none
        pure ({ nav' with runState.gold := result.gold }, result.owner, result.hp, result.maxHp, result.nextId)
    | _ => throw s!"unsupported evolve replacement pickup: {nextMid.entry}"
  let navFinal := { nav1 with runState.players := nav1.runState.players.map fun p =>
    if p.playerId == pid then owner1 else p }
  return (navFinal, nextHp, nextMaxHp, nextIdOut, nextMid)

-- ============================================================================
-- Run Card Modifiers & Deck Addition (`CardCmd.AddToDeck`, Reward/Shop Hooks)
-- ============================================================================

structure RunCardResolution where
  cards : List CardInstance
  rewardsRng : Option Rng
  relics : List RelicInstance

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

def hasUnknownPointQuest (players : List Player) : Bool :=
  players.any fun p => p.isActiveForHooks && p.deck.any (·.unknownPointQuest.isSome)

/-- `Dowsing.cs:50–67`, `PlayerCmd.cs:298–301`, `CardCmd.cs:342–345,378–459`.
    Called on top-level unknown points before advancing the floor. Iterate the original deck:
    replacements and any clones produced by pile-change hooks are not new listeners. -/
def beforeUnknownMapPointEntered (reg : RunRelicRegistry) (lookup : CardUpgradeLookup)
    (factory : CardFactory) (nav : RunNavigationState) (currentHp maxHp nextId : Nat) :
    Except String (DeckAcquisition × List RunHistoryEntryEx × List (Nat × Nat × PlayerId × ModelId)) := do
  let [p] := nav.runState.players | throw "quest progression requires one persistent player"
  let act := nav.runState.currentActIndex
  let floor := nav.runState.totalFloors + 1
  let mut history := nav.relicCardHistory
  let mut completed := nav.completedQuests
  let mut acc : DeckAcquisition := ⟨p, nav.runState.gold, currentHp, maxHp, nextId⟩
  if !p.isActiveForHooks then return (acc, history, completed)
  let mut removed := 0
  for src in p.deck, index in [:p.deck.length] do
    let some q := src.unknownPointQuest | continue
    let visits := src.internalData.getNatD InternalKey.questRoomsEntered + 1
    -- Replacements append, so only original cards removed earlier shift this index.
    let i := index - removed
    if visits < q.visits then
      let updated := { src with internalData := src.internalData.setNatNonZero InternalKey.questRoomsEntered visits }
      acc := { acc with owner.deck := acc.owner.deck.set i updated }
    else
      unless src.isRemovable && src.ownerId == p.playerId do throw "invalid quest transformation target"
      let id := freshDeckId acc.owner.deck acc.nextId
      let some card := factory q.reward p.playerId id | throw s!"unknown transformation card: {q.reward}"
      unless card.ownerId == p.playerId do throw "quest replacement has a different owner"
      acc := { acc with owner.deck := acc.owner.deck.eraseIdx i, nextId := id }
      removed := removed + 1
      acc ← acc.add reg lookup card
      completed := completed ++ [(act, floor, p.playerId, src.modelId)]
      history := history ++ [.cardTransformation act floor p.playerId src.modelId card.modelId]
  return (acc, history, completed)

/-- RunManager.GenerateMap (fresh maps, all epochs revealed). RunState.cs:576–603
    visits all permanent decks before relics. The quest replacement has its own
    RNG and skips StandardActMap's final geometric passes. -/
def RunNavigationState.applyGeneratedMapHooks (nav : RunNavigationState)
    (reg : RunRelicRegistry) (spec : StandardMapSpec) (moreElites : Bool) :
    Except String (RunNavigationState × Option Rng) := do
  let index := nav.runState.currentActIndex
  let active := nav.runState.players.filter (·.isActiveForHooks)
  let multi := nav.runState.players.length > 1
  let mut m := nav.actMap
  let mut questRng := none
  -- Every matching card constructs the same map from the same independent seed.
  if active.any (fun p => p.deck.any fun c => c.spoilsMapQuest.any (·.actIndex == index)) then
    let raw ← StandardMap.generateHourglass nav.runState.rngSet.seed spec multi moreElites
    let (typed, rng) := StandardMap.assignTypes raw false
    let (pruned, rng) ← StandardMap.pruneAndRepair typed raw.quotas rng
    m := pruned
    questRng := some rng
  if nav.eventOnlyAct == some index then
    for p in active do
      for r in p.relics do
        if r.isMelted then continue
        if let .replacePath solo party := (reg r.modelId).pickup then
          m := linearActMap (if multi then party else solo)
  return (← finishGeneratedMap { nav with actMap := m } reg, questRng)

/-- NMapScreen.cs:915–953 and MapTravel.cs:14–21. Before the first visit
    only the ancient is selectable. Both bosses lie outside the grid. -/
def RunNavigationState.travelable (nav : RunNavigationState) (reg : RunRelicRegistry) :
    Except String (List MapCoord) := do
  let m := nav.actMap
  let some point := m.getPoint nav.currentCoord | throw "map cursor is missing"
  if nav.visited.isEmpty then
    unless point.coord == m.startPoint do throw "unvisited map cursor is not at start"
    return [m.startPoint]
  unless nav.visited.getLast? == some nav.currentCoord do throw "map cursor disagrees with history"
  if point.coord.row + 1 < m.mapLength && shouldAllowFreeTravel reg nav.runState.players then
    return ((m.points.filter (·.coord.row == point.coord.row + 1)).map (·.coord)).mergeSort
      (fun a b => a.col ≤ b.col)
  for dest in point.children do
    unless dest.row == point.coord.row + 1 && (m.getPoint dest).isSome do
      throw "invalid map edge"
  return point.children

/-- Preview a route without entering rooms. Account for free travel on the
    preview copy only, so later choices respect the remaining uses. -/
def RunNavigationState.previewStep (nav : RunNavigationState) (reg : RunRelicRegistry)
    (dest : MapCoord) : Except String RunNavigationState := do
  let choices ← nav.travelable reg
  unless choices.contains dest do throw s!"illegal map step to {dest.col},{dest.row}"
  let fly := !nav.visited.isEmpty && !nav.actMap.hasEdge nav.currentCoord dest
  let players := if fly then nav.runState.players.map fun p =>
      if !p.isActiveForHooks then p else
        { p with relics := p.relics.map fun r =>
            if r.isMelted then r else spendFreeTravel (reg r.modelId) r }
    else nav.runState.players
  return { nav with currentCoord := dest, visited := nav.visited ++ [dest], runState.players := players }

end Sts2Model.Run
