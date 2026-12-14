import Sts2Model.Run.Rooms
import Sts2Model.Run.CrystalSphere

namespace Sts2Model.Run

open Sts2Model.Multiplayer
open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Combat Sts2Model.Command

inductive ExpeditionOutcome where
  | victory | defeat | abandoned
  deriving Repr, DecidableEq, Inhabited

inductive AncientRoomPhase where
  | choosing (ancientId : String) (offers : List ModelId) (supportedPickups : List ModelId)
      (payload : Option ModelId)
  | settled
  deriving Repr, DecidableEq

inductive EventRoomPhase where
  | active (eventId : String) (page : String) (rng : Rng) (vars : InternalData := InternalData.empty)
  | resumingCombat (eventId page : String) (rng : Rng) (escaped : Bool)
  | settled (eventId : String)
  deriving Repr, DecidableEq

inductive ExpeditionPhase where
  | map | room | ancient (visit : AncientRoomPhase) | event (visit : EventRoomPhase)
  | crystalSphere (game : CrystalSphereState) (eventId : String)
  | combat | rewards | nextAct | finalEvent
  | merchantRelicSelection (slot : Nat)
  | merchantRemoval
  | relicCardChoice (cards : List CardInstance) (extraCard : Option String) (resume : ExpeditionPhase)
  | relicBundleChoice (bundles : List (List CardInstance)) (resume : ExpeditionPhase)
  | relicCardGrid (cards : List CardInstance) (resume : ExpeditionPhase)
  | eventCardGrid (cards : List CardInstance) (pickCount : Nat) (resume : ExpeditionPhase)
  | terminal (outcome : ExpeditionOutcome)
  deriving Repr, DecidableEq, Inhabited

inductive ExpeditionOffer where
  | gold (amount : Nat)
  /-- Native draws carry identities and upgrades even when a selected card cannot be simulated. -/
  | rolledCards (options : List RolledRewardCard)
  | cards (options : List CardInstance) (noHookUpgrades : Bool := false) (noModifyHooks : Bool := false)
  /-- A populated native potion reward; rolling drop odds or the potion is not part of claiming it. -/
  | potion (modelId : ModelId)
  /-- A resolved relic reward (e.g., from an Elite combat or relic source). -/
  | relic (modelId : ModelId)
  | waxRelic (modelId : ModelId)
  /-- A card removal reward (e.g., `ForbiddenGrimoirePower`). -/
  | cardRemoval
  deriving Repr, DecidableEq, Inhabited

/-- CardReward.RerollOptions: the source cannot be inferred from the room,
    nor the original option count from a list with bonus cards. -/
inductive CardRewardRoll where
  | encounter (kind : CardRarityOddsType) (fromCombat : Bool)
  | other
  | uniform (rarity : CardRarity)
  deriving Repr, DecidableEq

inductive ExpeditionRewardState where
  | pending | skipped | claimed (offer : Nat) (card : Option Nat)
  deriving Repr, DecidableEq, Inhabited

/-- An independent offer or an explicitly linked set; offering three cards is one card reward. -/
inductive ExpeditionReward where
  | independent (offer : ExpeditionOffer) (status : ExpeditionRewardState := .pending)
  | linked (offers : List ExpeditionOffer) (status : ExpeditionRewardState := .pending)
  | rerollable (offer : ExpeditionOffer) (source : CardRewardRoll) (count : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace ExpeditionReward

def status : ExpeditionReward → ExpeditionRewardState
  | .independent _ s | .linked _ s => s
  | .rerollable .. => .pending

def setStatus (r : ExpeditionReward) (s : ExpeditionRewardState) : ExpeditionReward :=
  match r with
  | .independent offer _ | .rerollable offer .. => .independent offer s
  | .linked offers _ => .linked offers s

private def select (r : ExpeditionReward) (idx : Nat) : Except String ExpeditionOffer := do
  unless r.status == .pending do throw "reward already resolved"
  match r with
  | .independent offer _ | .rerollable offer .. =>
      if idx == 0 then pure offer else throw "independent reward has no such alternative"
  | .linked offers _ =>
      let linked : LinkedRewardSet ExpeditionOffer := { rewards := offers }
      let some offer := (linked.selectIndex idx).2 | throw "linked reward index out of range"
      pure offer
end ExpeditionReward

/-- Escape rule for encounters where the carrier receives a power per stolen amount.
    Escape clears powers, so inspect the recorded transfer, not the detached creature. -/
structure EscapeGoldRule where
  carrier : ModelId
  transferPower : ModelId
  deriving Repr, DecidableEq

def EscapeGoldRule.share (rule : EscapeGoldRule) (cs : CombatState) : Except String MonsterGoldShare := do
  let some escaped := cs.escapedCreatures.find? (·.modelId == rule.carrier) | return .full
  let transferred := cs.history.any fun
    | .powerReceived _ power target _ amount =>
        power == rule.transferPower && target == escaped.id && amount > Dec.zero
    | _ => false
  if transferred then return .none
  unless cs.historyComplete do throw "missing escape reward history"
  return .half

/-- Resolved enemies and offers. Only `defaultBossRewards` represents native boss drops;
    `rewards` holds other resolved rewards, including explicit extras on a last-act boss. -/
structure ExpeditionEncounter where
  id : ModelId
  enemies : List Creature
  escapeGoldRule : Option EscapeGoldRule := none
  rewards : List ExpeditionReward := []
  extraRewards : List ExpeditionReward := []
  extraRewardSpecs : List RunRewardSpec := []
  shouldGiveRewards : Bool := true
  fixedGoldReward : Option Nat := none
  resumeParent : Bool := false
  defaultBossRewards : List ExpeditionReward := []
  deriving Repr, DecidableEq

inductive ExpeditionCombatInput where
  | playCard (card : CardInstanceId) (target : Option CreatureId := none)
  | usePotion (slot : Nat) (target : Option CreatureId := none)
  | discardPotion (slot : Nat)
  | answerCardChoice (player : PlayerId) (choice : Nat) (result : ChoiceResult)
  | endTurn
  | undoEndTurn
  | endTurnWithChoices (choices : ChoiceStream)
  deriving Repr, DecidableEq, Inhabited

inductive ExpeditionAction where
  | enterPoint (coord : MapCoord) (resolvedRoom : RoomType)
  | chooseAncientRelic (slot : Nat) (selectedCardIds : Option (List CardInstanceId) := none)
  | chooseRelicCard (slot : Option Nat)
  | chooseRelicBundle (slot : Nat)
  | chooseRelicCards (slots : List Nat)
  | enterSubroom (room : RoomType)
  /-- An already resolved room pickup; includes confirmed deck choices when required. -/
  | obtainRelic (modelId : ModelId) (selectedCardIds : Option (List CardInstanceId) := none)
  | leaveRoom
  | stockMerchant (cards : List MerchantCardOffer)
  | stockNativeMerchant (pools : StandardMerchantPools)
  | stockCharacterMerchant
  | buyMerchantCard (slot : Nat)
  | buyMerchantPotion (slot : Nat)
  | buyMerchantRelic (slot : Nat) (selected : Option (List CardInstanceId) := none)
  | removeMerchantCard (card : CardInstanceId)
  | restHeal
  | restSmith (card : CardInstanceId)
  | restLift
  | restDig (selectedCardIds : Option (List CardInstanceId) := none)
  | restCook (cardIds : List CardInstanceId)
  | restClone
  | restKindle
  | restEvolve
  | restRestore
  | restHatch
  | openTreasureChest
  | enterEvent (eventId : String)
  | chooseEventOption (slot : Nat) (selectedCardIds : Option (List CardInstanceId) := none)
  | crystalSphereSetTool (tool : CrystalSphereTool)
  | crystalSphereClick (x y : Nat)
  | startEncounter (encounter : ExpeditionEncounter)
  | restoreRewards (rewards : List ExpeditionReward) (resumeParent : Bool := false)
  | combatInput (input : ExpeditionCombatInput)
  | claimGold (reward : Nat) (offer : Nat := 0)
  | chooseCard (reward card : Nat) (offer : Nat := 0)
  | rerollCardReward (reward : Nat)
  | sacrificeCardReward (reward : Nat) (offer : Nat := 0) (selectedCardIds : Option (List CardInstanceId) := none)
  | claimPotion (reward : Nat) (offer : Nat := 0)
  | claimRelic (reward : Nat) (offer : Nat := 0) (selectedCardIds : Option (List CardInstanceId) := none)
  | claimCardRemoval (reward : Nat) (card : CardInstanceId) (offer : Nat := 0)
  /-- Discard from a persistent slot outside combat (including while rewards are open). -/
  | discardPotion (slot : Nat)
  | skipReward (reward : Nat)
  | leaveRewards
  | enterNextAct (map : ActMap)
  /-- Enter the distinct Architect room after the final boss, as in `RunManager.EnterNextAct`. -/
  | enterFinalEvent
  /-- The Architect's only game-state-changing choice, `PROCEED`, after the resolved dialogue. -/
  | confirmVictory
  | abandon
  deriving Repr, DecidableEq

/-- Per-player room progress. In a party the map, queues, RNG set and card
    instance allocator are shared, while HP, choices, shop and rewards are local. -/
structure ExpeditionProgress where
  currentHp : Nat
  maxHp : Nat
  phase : ExpeditionPhase := .map
  isBlitz : Bool := false
  escapeGoldRule : Option EscapeGoldRule := none
  parentRooms : List RoomType := []
  combat : Option CombatState := none
  encounter : Option ModelId := none
  rewards : List ExpeditionReward := []
  extraRewards : List ExpeditionReward := []
  extraRewardSpecs : List RunRewardSpec := []
  shouldGiveRewards : Bool := true
  fixedGoldReward : Option Nat := none
  /-- Non-skippable parent rewards resume only when a nested pickup has finished. -/
  requiredRewardCurse : Option (List String) := none
  suspendedRewards : List (List ExpeditionReward × Option (List String)) := []
  /-- Optional ordinary A0 native rewards; callers resolve complete pools, not reward rolls. -/
  standardRewardPools : Option StandardCombatRewardPools := none
  nativeCharacterPools : Option CharacterPoolSpec := none
  resumeParent : Bool := false
  resumeAncient : Bool := false
  resumeEvent : Option EventRoomPhase := none
  openedTreasureChest : Bool := false
  choiceSync : PlayerChoiceSynchronizer := {}
  pendingCard : Option PendingCardChoice := none
  resumeMerchantSlot : Option Nat := none
  merchantStock : Option MerchantStock := none
  /-- An already populated personal relic bag; `nav.grabBag` is the shared bag. -/
  personalRelicBag : Option RelicGrabBag := none
  shopRemovals : Nat := 0
  usedRestSite : Bool := false
  usedRestOptions : List RestSiteOptionKind := []
  deriving Repr, BEq

/-- Execution context for one player's out-of-combat effects. -/
structure Expedition extends ExpeditionProgress where
  nav : RunNavigationState
  actCount : Nat
  nextInstanceId : Nat := 1000
  playerSlot : Nat := 0
  companions : List Player := []
  partyControlled : Bool := false
  eventEnemies : Option (List Creature) := none
  deriving Repr, BEq

namespace Expedition

private def isCombatRoom (room : RoomType) : Bool :=
  room == .monster || room == .elite || room == .boss

private def roomMatches (point : MapPointType) (room : RoomType) : Bool :=
  match point with
  | .unknown => room == .event || room == .monster || room == .elite || room == .shop || room == .treasure
  | .unassigned => room == .event || room == .map
  | .ancient => room == .event
  | .monster => room == .monster
  | .elite => room == .elite
  | .boss => room == .boss
  | .shop => room == .shop
  | .restSite => room == .restSite
  | .treasure => room == .treasure

private def singlePlayer (s : Expedition) : Except String Player :=
  match s.nav.runState.players with
  | [p] => pure p
  | _ => throw "expedition requires one persistent player"

private def checkStandardRun (s : Expedition) (allowDreadRoom := false) : Except String Unit := do
  let rs := s.nav.runState
  unless rs.modifiers.isEmpty && rs.runModels.isEmpty && rs.badges.isEmpty &&
      (rs.dominion.isNone || (allowDreadRoom && rs.isDread && rs.ascensionLevel == 10)) do
    throw "unsupported run modifier for this room action"

/-- Event callbacks read the owner first, then the rest of the party. -/
def eventContext (s : Expedition) : RunState :=
  { s.nav.runState with players := s.nav.runState.players ++ s.companions }

/-- Initialize new ordinary native run pools & relic grab bags before entering any resolved room.
    `UpFront` here stops after the relic bags, before native room generation. -/
def initializeNativeRunPools (s : Expedition) (spec : CharacterPoolSpec) : Except String Expedition := do
  checkStandardRun s
  let p ← s.singlePlayer
  let rs := s.nav.runState
  unless s.phase == .map && s.nav.visited.isEmpty && rs.totalFloors == 0 && rs.currentActIndex == 0 &&
      rs.ascensionLevel == 0 && s.actCount == 3 && p.characterId == spec.characterId do
    throw s!"native {spec.label} startup requires a new standard solo A0 {spec.label} run"
  unless s.nativeCharacterPools.isNone && s.personalRelicBag.isNone && s.standardRewardPools.isNone &&
      s.nav.grabBag == {} && rs.rngSet == RunRngSet.fromNativeSeed rs.runSeed do
    throw s!"native {spec.label} startup cannot replace existing pools or random state"
  let seeded := PlayerRngSet.fromNativeSeed rs.runSeed
  let streams : PlayerRunRngs :=
    { rewards := some seeded.rewards, shops := some seeded.shops, nonCombatGeneration := some seeded.nonCombatGeneration
      transformations := some seeded.transformations }
  let prior := s.nav.rngsFor p.playerId
  unless prior == {} || prior == streams do throw s!"native {spec.label} startup cannot replace advanced player streams"
  let ids := fun rows : List NativeRelicRow => rows.map fun r => (r.rarity, ModelId.mkRelic r.id)
  let (sharedBag, upfront) ← RelicGrabBag.fromOrderedStartupPool (ids spec.sharedRelics) rs.rngSet.upfront
  let personal := (ids (spec.sharedRelics ++ spec.classRelics)).filter (fun (rarity, _) => RelicGrabBag.isPersonalRarity rarity)
  let (personalBag, upfront) ← RelicGrabBag.fromOrderedStartupPool personal upfront
  let nav := s.nav.setPlayerRngs p.playerId streams
  pure { s with
    nav := { nav with grabBag := sharedBag, runState.rngSet.upfront := upfront }
    personalRelicBag := some personalBag
    standardRewardPools := some spec.combatRewardPools
    nativeCharacterPools := some spec }

private def setRoom (s : Expedition) (room : RoomType) : Expedition :=
  { s with nav.runState.currentRoom := room }

private def resolved (s : Expedition) : Expedition :=
  let lastBoss := s.nav.actMap.secondBossPoint.getD s.nav.actMap.bossPoint
  let doneAct := s.nav.runState.currentRoom == .boss && s.nav.currentCoord == lastBoss
  { s.setRoom .map with
    phase := if doneAct then .nextAct else .map
    parentRooms := [], encounter := none, escapeGoldRule := none, rewards := [], extraRewards := []
    extraRewardSpecs := [], resumeParent := false
    resumeEvent := none, openedTreasureChest := false
    merchantStock := none, usedRestSite := false, usedRestOptions := [] }

private def resumeParentRoom (s : Expedition) (room : RoomType) (rest : List RoomType) : Expedition :=
  { s.setRoom room with
    phase := .room, parentRooms := rest, encounter := none
    rewards := [], extraRewards := [], extraRewardSpecs := [], resumeParent := false }

private def preparePoint (env : EffectEnv) (s : Expedition) (kind : MapPointType) (room : RoomType) :
    Except String (Option (DeckAcquisition × List RunHistoryEntryEx × List (Nat × Nat × PlayerId × ModelId))) := do
  if kind != .unknown then return none
  let players := s.nav.runState.players
  if (s.nav.unknownExclusions env.runRelic).contains room then
    throw "room excluded at unknown map point"
  unless hasUnknownPointQuest players do return none
  return some (← beforeUnknownMapPointEntered env.runRelic env.upgradeSpec env.cardFactory
    s.nav s.currentHp s.maxHp s.nextInstanceId)

private def enterPoint (env : EffectEnv) (s : Expedition) (coord : MapCoord)
    (room : RoomType) : Except String Expedition := do
  let some point := s.nav.actMap.getPoint coord | throw "map point does not exist"
  unless roomMatches point.pointType room do throw "resolved room does not match map point type"
  let runRelics := env.runRelic
  let s := match ← preparePoint env s point.pointType room with
    | none => s
    | some (acc, history, completed) =>
        { s with nav.runState.players := [acc.owner], nav.runState.gold := acc.gold
                 nav.relicCardHistory := history, nav.completedQuests := completed
                 currentHp := acc.hp, maxHp := acc.maxHp, nextInstanceId := acc.nextId }
  if s.nav.visited.isEmpty then
    unless coord == s.nav.actMap.startPoint do throw "first point must be the act start"
    let (playersRev, gFinal, hpFinal, maxFinal) := s.nav.runState.players.foldl (fun (acc, g, hp, mhp) p =>
      let (p', g', hp', mhp') := afterRunRoomEnteredFull runRelics room point.pointType false false p g hp mhp
      (p' :: acc, g', hp', mhp')) ([], s.nav.runState.gold, s.currentHp, s.maxHp)
    pure { s.setRoom room with
      phase := .room
      currentHp := hpFinal
      maxHp := maxFinal
      nav.currentCoord := coord
      nav.visited := [coord]
      nav.runState.gold := gFinal
      nav.runState.totalFloors := s.nav.runState.totalFloors + 1
      nav.runState.players := playersRev.reverse }
  else
    if s.nav.visited.contains coord then throw "map point already visited"
    else
      let (next, hpFinal, maxFinal, moved) :=
        enterMapPointFull runRelics s.nav coord room point.pointType s.currentHp s.maxHp
      if moved then pure { s with nav := next, currentHp := hpFinal, maxHp := maxFinal, phase := .room }
      else throw "map edge does not exist"

private def populateCardRewards (runRelics : RunRelicRegistry) (upgradeSpec : CardUpgradeLookup)
    (p : Player) (rewards : List ExpeditionReward) (rng : Option Rng) :
    Except String (List ExpeditionReward × (List RelicInstance × Option Rng)) :=
  let populate : ExpeditionOffer → StateT (List RelicInstance × Option Rng) (Except String) ExpeditionOffer :=
    fun offer => match offer with
    | .cards candidates noHookUpgrades noModifyHooks => fun (relics, stream) => do
        let result ← modifyRunCards runRelics upgradeSpec { p with relics }
          (.reward noHookUpgrades true noModifyHooks) candidates stream
        return (.cards result.cards noHookUpgrades noModifyHooks, (result.relics, result.rewardsRng))
    | .gold _ | .potion _ | .relic _ | .waxRelic _ | .rolledCards _ | .cardRemoval => pure offer
  let work : StateT (List RelicInstance × Option Rng) (Except String) (List ExpeditionReward) :=
    rewards.mapM fun r => match r with
      | .independent offer status => return .independent (← populate offer) status
      | .rerollable offer source count => return .rerollable (← populate offer) source count
      | .linked offers status => return .linked (← offers.mapM populate) status
  work.run (p.relics, rng)

private def validateStandardRewards (env : EffectEnv) (s : Expedition) (p : Player) (e : ExpeditionEncounter) :
    Except String Unit := do
  checkStandardRun s
  let rs := s.nav.runState
  unless rs.ascensionLevel == 0 && s.actCount == 3 && rs.currentActIndex < 3 &&
      (rs.currentRoom == .monster || rs.currentRoom == .elite || rs.currentRoom == .boss) &&
      !s.nav.rarityOdds.isScarcity && s.parentRooms.isEmpty && !e.resumeParent do
    throw "unmodeled standard combat reward context"
  unless e.rewards.isEmpty && e.defaultBossRewards.isEmpty do
    throw "native reward generation cannot mix with resolved rewards"
  if let some relic := p.relics.find? (fun r => !r.isMelted && !(env.runRelic r.modelId).modeledInStandardReward) then
    throw s!"unmodeled native reward relic: {relic.modelId.entry}"
  unless (rs.currentRoom == .boss && rs.currentActIndex == 2) ||
      (s.nav.rngsFor p.playerId).rewards.isSome do throw "missing player Rewards RNG"

private def toCardRarityOddsType : RewardCardOfferKind → CardRarityOddsType
  | .regularEncounter => .regularEncounter
  | .eliteEncounter => .eliteEncounter
  | .bossEncounter => .bossEncounter

private def pullRelicOfRarity (shared : RelicGrabBag) (personal : Option RelicGrabBag)
    (rarity : RelicRarity) : ModelId × RelicGrabBag × Option RelicGrabBag :=
  let (bag, chosen) := (personal.getD shared).pullFromFront rarity
  let mid := chosen.getD (ModelId.mkRelic "CIRCLET") -- RelicFactory.FallbackRelic
  (mid, if personal.isSome then shared.removeRelic mid else bag, personal.map (fun _ => bag))

private def pullRelicOfRarityMatching (shared : RelicGrabBag) (personal : Option RelicGrabBag)
    (rarity : RelicRarity) (eligible : ModelId → Bool) : ModelId × RelicGrabBag × Option RelicGrabBag :=
  let (bag, chosen) := (personal.getD shared).pullFromFrontMatching rarity eligible
  let mid := chosen.getD (ModelId.mkRelic "CIRCLET")
  (mid, if personal.isSome then shared.removeRelic mid else bag, personal.map (fun _ => bag))

/-- RelicFactory.PullNextRelicForRewardFromFront consumes one Rewards draw and
    removes the personal pick from the shared bag even if the offer is skipped. -/
private def pullRewardRelic (shared : RelicGrabBag) (personal : Option RelicGrabBag) (stream : Rng) :
    ModelId × RelicGrabBag × Option RelicGrabBag × Rng :=
  let (sample, next) := CardRarityOddsF32.nextFloat stream
  let (mid, shared', personal') := pullRelicOfRarity shared personal (rarityOfRelicSample sample)
  (mid, shared', personal', next)

/-- `RewardsSet.GenerateWithoutOffering` populates first, then sorts by RewardsSetIndex.
    Do not sort resolved or linked offers supplied by callers. -/
private def rewardOrder : ExpeditionReward → Nat
  | .independent (.gold _) _ => 1
  | .independent (.potion _) _ => 2
  | .independent (.relic _) _ | .independent (.waxRelic _) _ => 3
  | .independent (.cards [_] true true) _ => 4
  | _ => 5

private def displayOrder (offers : List ExpeditionReward) : List ExpeditionReward :=
  offers.mergeSort fun a b => rewardOrder a ≤ rewardOrder b

private def bonusRelicDrops (rule : CombatRelicBonus) (rs : RunState) (r : RelicInstance) :
    Nat × RelicInstance :=
  match rule with
  | .inRoom room n => (if rs.currentRoom == room then n else 0, r)
  | .onceInAct act room n =>
    if rs.currentActIndex == act && rs.currentRoom == room && r.counter == 0 then
      (n, { r with counter := 1 })
    else (0, r)
  | .onCountdown n =>
    if r.counter > 0 then (if r.counter == 1 then n else 0, { r with counter := r.counter - 1 })
    else (0, r)

private def classCandidates (env : EffectEnv) (p : Player) (id : ModelId) :
    Except String (List RewardCardCandidate) := do
  return (← env.classRewardCards p id).map fun (entry, rarity) => ⟨ModelId.mkCard entry, rarity, none⟩

/-- PrismaticGem.cs:28–48 prepends unlocked classes in native order. Dingy Rug's
    colorless pool stays last. Both require IsCardReward. -/
private def rewardCardsFor (env : EffectEnv) (p : Player) (pool : StandardCombatRewardPools) :
    Except String (List RewardCardCandidate) := do
  if !p.isActiveForHooks then return pool.cards
  let active := fun (f : RunRelicBehavior → Bool) =>
    p.relics.any fun r => !r.isMelted && f (env.runRelic r.modelId)
  let cards ← if active (·.addClassesToCardRewards) then do
      let classes := env.unlockedClasses p
      if classes.isEmpty then throw "missing unlocked class pools"
      let ids := if classes.contains p.characterId then classes else classes ++ [p.characterId]
      let pools ← ids.mapM fun id =>
        if id == p.characterId then pure pool.cards else classCandidates env p id
      pure pools.flatten
    else pure pool.cards
  return if active (·.addColorlessToCardRewards) then cards ++ pool.colorlessCards else cards

private def canReroll (env : EffectEnv) (p : Player) : Bool :=
  p.isActiveForHooks && p.relics.any fun r => !r.isMelted && (env.runRelic r.modelId).rerollCardRewards

private def cardReward (enabled : Bool) (source : CardRewardRoll) (offer : ExpeditionOffer) : ExpeditionReward :=
  if enabled then .rerollable offer source 3 else .independent offer

/-- Only RewardsSet's standard drop has IsFromCombat. The Hunt, Prayer Wheel,
    White Star and Dream Catcher use ForRoom without it. Rerolls see the counter
    after BeforeCombatRewardOffered (CombatRoom.cs:264–269). -/
private def appendCombatBonus (env : EffectEnv) (p : Player) (pool : List RewardCardCandidate)
    (cards : List RolledRewardCard) (act : Nat) (kind : CardRarityOddsType)
    (odds : CardRarityOddsF32) (rng : Rng) :
    Except String (List RolledRewardCard × CardRarityOddsF32 × Rng) := do
  let active := p.isActiveForHooks && p.relics.any fun r =>
    !r.isMelted && match (env.runRelic r.modelId).bonusPowerCardEveryNCombats with
      | some (n, key) => n > 0 && r.internalData.getNatD key % n == n - 1
      | none => false
  if !active then return (cards, odds, rng)
  let typeOf := fun (id : ModelId) => do
    let some card := env.cardFactory id.entry p.playerId 0 | throw s!"unknown reward card: {id.entry}"
    pure card.cardType
  let (power, odds, next) ← rollLastingCandyPowerCard env.upgradeSpec pool typeOf cards act kind odds rng
  return (cards ++ power.toList, odds, next)

private def materializeOfferedCard (env : EffectEnv) (owner : PlayerId) (source : String)
    (candidate : RewardCardCandidate) (upgraded : Bool := false) : Except String CardInstance := do
  let mid := candidate.modelId
  let some prefab := candidate.template.orElse (fun _ => env.cardFactory mid.entry owner 0) |
    throw s!"unmodeled {source} card construction: {mid.entry}"
  let card := { prefab with isCanonical := false, ownerId := owner }
  let card ← if upgraded then upgradeCardWith env.upgradeSpec card else pure card
  unless (env.cardEffect card).any (!·.isOpaque) do
    throw s!"unmodeled {source} card behavior: {mid.entry}"
  return card

/-- CardFactory.cs:105–109 runs reward modifiers on each batch before the next
    reward is populated, including the first roll when an Egg is still live. -/
private def finishCardOffer (env : EffectEnv) (p : Player) (rolled : List RolledRewardCard)
    (combat : Bool) (rng : Rng) : Except String (ExpeditionOffer × List RelicInstance × Rng) := do
  if p.isActiveForHooks && p.relics.any (fun r => !r.isMelted && (env.runRelic r.modelId).cardModifier != .none) then
    let cards ← rolled.mapM fun c => materializeOfferedCard env p.playerId "reward" c.candidate c.upgraded
    let result ← modifyRunCards env.runRelic env.upgradeSpec p (.reward false true false combat) cards (some rng)
    let some next := result.rewardsRng | throw "missing player Rewards RNG"
    return (.cards result.cards, result.relics, next)
  return (.rolledCards rolled, p.relics, rng)

/-- Reuse the original creation options, not the visible cards or map point. -/
private def generateCardOffer (env : EffectEnv) (s : Expedition) (p : Player) (source : CardRewardRoll)
    (count : Nat) (odds : CardRarityOddsF32) (rng : Rng) :
    Except String (ExpeditionOffer × Player × CardRarityOddsF32 × Rng) := do
  let some pool := s.standardRewardPools | throw "missing card reward pools"
  let candidates ← rewardCardsFor env p pool
  let act := s.nav.runState.currentActIndex
  let combat := isCombatRoom s.nav.runState.currentRoom
  let (rolled, odds, rng) ← match source with
    | .uniform rarity => do
        let (cards, next) ← rollUniformCards candidates rarity count rng
        pure (cards, odds, next)
    | .other => rollStandardCombatCardsCount env.upgradeSpec candidates act .regularEncounter odds rng count true
    | .encounter kind fromCombat => do
        let (cards, odds, rng) ← rollStandardCombatCardsCount env.upgradeSpec candidates act kind odds rng count
        if fromCombat then appendCombatBonus env p candidates cards act kind odds rng
        else pure (cards, odds, rng)
  let (offer, relics, next) ← finishCardOffer env p rolled combat rng
  return (offer, { p with relics }, odds, next)

private def rollExtraRunRewardSpecs (env : EffectEnv) (s : Expedition) (owner : Player)
    (shared : RelicGrabBag) (personal : Option RelicGrabBag) (odds : CardRarityOddsF32)
    (rng : Option Rng) (specs : List RunRewardSpec) :
    Except String (List ExpeditionReward × Player × RelicGrabBag × Option RelicGrabBag × CardRarityOddsF32 × Option Rng) := do
  let mut curRng := rng
  let mut curOdds := odds
  let mut curPersonal := personal
  let mut curShared := shared
  let mut curOwner := owner
  let mut offers := []
  for spec in specs do
    match spec with
    | .relic =>
      let some stream := curRng | throw "missing player Rewards RNG"
      let (mid, nextShared, nextPersonal, next) := pullRewardRelic curShared curPersonal stream
      curShared := nextShared
      curPersonal := nextPersonal
      curRng := some next
      offers := ExpeditionReward.independent (.relic mid) :: offers
    | .relicOfRarity rarity =>
      let (mid, nextShared, nextPersonal) := pullRelicOfRarity curShared curPersonal rarity
      curShared := nextShared
      curPersonal := nextPersonal
      offers := ExpeditionReward.independent (.relic mid) :: offers
    | .specificRelic mid =>
      offers := ExpeditionReward.independent (.relic mid) :: offers
    | .potion =>
      let some stream := curRng | throw "missing player Rewards RNG"
      let some pool := s.standardRewardPools | throw "missing standard reward pools for custom potions"
      unless validOrderedPotionPool pool.potions do throw "invalid ordered potion reward pool"
      let (candidate, next) ← rollPotionCandidate pool.potions stream
      curRng := some next
      offers := ExpeditionReward.independent (.potion candidate.modelId) :: offers
    | .cards _ | .uniformCards _ =>
      let some stream := curRng | throw "missing player Rewards RNG"
      let source ← match spec with
        | .uniformCards rarity => pure (CardRewardRoll.uniform rarity)
        | .cards true => pure (.encounter .regularEncounter false)
        | .cards false => pure .other
        | _ => throw "expected a card reward"
      let (offer, updated, nextOdds, next) ← generateCardOffer env s curOwner source 3 curOdds stream
      curOdds := nextOdds
      curRng := some next
      curOwner := updated
      offers := cardReward (canReroll env curOwner) source offer :: offers
    | .colorlessCards =>
      let some stream := curRng | throw "missing player Rewards RNG"
      let some pool := s.standardRewardPools | throw "missing colorless reward pool"
      let (rolled, _, next) ← rollStandardCombatCardsCount env.upgradeSpec pool.colorlessCards
        s.nav.runState.currentActIndex .regularEncounter curOdds stream 3 true
      let (offer, relics, after) ← finishCardOffer env curOwner rolled false next
      curOwner := { curOwner with relics }
      curRng := some after
      offers := cardReward (canReroll env curOwner) .other offer :: offers
    | .classUniformCards charId rarity =>
      let some stream := curRng | throw "missing player Rewards RNG"
      let candidates ← classCandidates env curOwner charId
      let (rolled, next) ← rollUniformCards candidates rarity 3 stream
      let (offer, relics, after) ← finishCardOffer env curOwner rolled false next
      curOwner := { curOwner with relics }
      curRng := some after
      offers := cardReward (canReroll env curOwner) (.uniform rarity) offer :: offers
    | .filteredClassCards rarity cardType upgradeAll =>
      let some stream := curRng | throw "missing player Rewards RNG"
      let some pool := s.standardRewardPools | throw "missing card reward pools"
      let filtered ← pool.cards.filterM fun cand => do
        let some prefab := cand.template.orElse (fun _ => env.cardFactory cand.modelId.entry curOwner.playerId 0)
          | throw s!"unknown reward card: {cand.modelId.entry}"
        return cand.rarity == rarity && prefab.cardType == cardType
      let (rolled, next) ← rollUniformCards filtered rarity 3 stream
      let cards ← rolled.mapM fun c => materializeOfferedCard env curOwner.playerId "reward" c.candidate upgradeAll
      let result ← modifyRunCards env.runRelic env.upgradeSpec curOwner (.reward false true false false) cards (some next)
      let some after := result.rewardsRng | throw "missing player Rewards RNG"
      curOwner := { curOwner with relics := result.relics }
      curRng := some after
      offers := cardReward (canReroll env curOwner) (.uniform rarity) (.cards result.cards) :: offers
  return (offers.reverse, curOwner, curShared, curPersonal, curOdds, curRng)

private def resolveCombatRewards (env : EffectEnv) (s : Expedition) (p : Player)
    (rng : Option Rng) (cs : CombatState) :
    Except String (RunNavigationState × Option RelicGrabBag × List ExpeditionReward × List RelicInstance × Option Rng) := do
  let rs := s.nav.runState
  let finalBoss := rs.currentRoom == .boss && rs.currentActIndex == 2
  if s.standardRewardPools.isNone || finalBoss || !s.shouldGiveRewards then
    -- Resolved defaults and the last boss can still receive relic-generated rewards and CombatRoom.ExtraRewards.
    let (offers, relics, next) ← populateCardRewards env.runRelic env.upgradeSpec p (s.rewards ++ s.extraRewards) rng
    let mut nav := s.nav
    let mut personal := s.personalRelicBag
    let mut stream := next
    let mut items := relics
    let mut extras := []
    if p.isActiveForHooks then
      for r in relics, i in [:relics.length] do
        if r.isMelted then continue
        if let some rule := (env.runRelic r.modelId).combatRelicBonus then
          let (n, updated) := bonusRelicDrops rule rs r
          items := items.set i updated
          for _ in [:n] do
            let some current := stream | throw "missing player Rewards RNG"
            let (mid, shared, bag, after) := pullRewardRelic nav.grabBag personal current
            nav := { nav with grabBag := shared }
            personal := bag
            stream := some after
            extras := ExpeditionReward.independent (.relic mid) :: extras
    let (specOffers, ownerSpec, sharedSpec, personalSpec, oddsSpec, streamSpec) ←
      rollExtraRunRewardSpecs env s { p with relics := items } nav.grabBag personal nav.rarityOdds stream s.extraRewardSpecs
    let navSpec := { nav with grabBag := sharedSpec, rarityOdds := oddsSpec }
    return (navSpec, personalSpec, offers ++ extras.reverse ++ specOffers, ownerSpec.relics, streamSpec)
  let some pool := s.standardRewardPools | throw "missing standard combat reward pools"
  -- `EncounterModel.CalculateGoldProportion` changes the ordinary gold range after escapes.
  let share ← if (rs.currentRoom == .monster || rs.currentRoom == .elite) &&
      !cs.escapedCreatures.isEmpty then do
    let some rule := s.escapeGoldRule | throw "unmodeled gold share after enemy escape"
    rule.share cs
  else pure MonsterGoldShare.full
  let some stream := rng | throw "missing player Rewards RNG"
  let activePoolCards ← rewardCardsFor env p pool
  let effPool : StandardCombatRewardPools := { pool with cards := activePoolCards }
  let force := p.isActiveForHooks && p.relics.any fun r => !r.isMelted && (env.runRelic r.modelId).forcePotionReward
  let rolled ← rollStandardCombatRewards env.upgradeSpec effPool rs.currentActIndex rs.currentRoom s.nav.potionOdds
    s.nav.rarityOdds stream force share
  let mut curOdds := rolled.rarityOdds
  let mut curRng := rolled.rewardsRng
  let mut sharedBag := s.nav.grabBag
  let mut personalBag := s.personalRelicBag
  let goldExtras : List ExpeditionReward :=
    if !p.isActiveForHooks || (rs.currentRoom == .boss && rs.currentActIndex + 1 ≥ s.actCount) then []
    else p.relics.foldl (fun acc r =>
      if r.isMelted then acc
      else acc ++ ((env.runRelic r.modelId).extraCombatGoldRewards.map fun amt =>
        ExpeditionReward.independent (.gold amt))) []
  let goldAmount := s.fixedGoldReward.orElse (fun _ => rolled.gold)
  let mut offers := (goldAmount.toList.map fun n => ExpeditionReward.independent (.gold n)) ++
    goldExtras ++
    (rolled.potion.toList.map fun mid => ExpeditionReward.independent (.potion mid))
  let baseKind : CardRarityOddsType :=
    if rs.currentRoom == .boss then .bossEncounter
    else if rs.currentRoom == .elite then .eliteEncounter
    else .regularEncounter
  let (mainCards, nextOdds0, nextRng0) ← appendCombatBonus env p activePoolCards rolled.cards
    rs.currentActIndex baseKind curOdds curRng
  curOdds := nextOdds0
  let (main, activeRelics, afterMain) ← finishCardOffer env p mainCards true nextRng0
  let mut items := activeRelics
  curRng := afterMain
  let reroll := canReroll env p
  offers := offers ++ [cardReward reroll (.encounter baseKind true) main]
  if rs.currentRoom == .elite then
    let (mid, shared, personal, next) := pullRewardRelic sharedBag personalBag curRng
    sharedBag := shared
    personalBag := personal
    curRng := next
    offers := offers ++ [.independent (.relic mid)]
  let extraCount := cs.extraCardRewards.countP (· == p.playerId)
  for _ in [:extraCount] do
    let (extraCards, nextOdds, nextRng) ←
      rollStandardCombatCards env.upgradeSpec activePoolCards rs.currentActIndex baseKind curOdds curRng
    let (offer, updated, after) ← finishCardOffer env { p with relics := items } extraCards true nextRng
    items := updated
    offers := offers ++ [cardReward reroll (.encounter baseKind false) offer]
    curOdds := nextOdds
    curRng := after
  if p.isActiveForHooks then
    for relic in p.relics, i in [:p.relics.length] do
      if !relic.isMelted then
        let behavior := env.runRelic relic.modelId
        if let some rule := behavior.combatRelicBonus then
          let (n, updated) := bonusRelicDrops rule rs relic
          items := items.set i updated
          for _ in [:n] do
            let (mid, shared, personal, next) := pullRewardRelic sharedBag personalBag curRng
            sharedBag := shared
            personalBag := personal
            curRng := next
            offers := offers ++ [.independent (.relic mid)]
        for spec in behavior.extraCombatCardRewards do
          if spec.roomType == rs.currentRoom then
            let k := toCardRarityOddsType spec.offerKind
            let (extraCards, nextOdds, nextRng) ←
              rollStandardCombatCards env.upgradeSpec activePoolCards rs.currentActIndex k curOdds curRng
            let (offer, updated, after) ← finishCardOffer env { p with relics := items } extraCards true nextRng
            items := updated
            offers := offers ++ [cardReward reroll (.encounter k false) offer]
            curOdds := nextOdds
            curRng := after
  let hasCardOffer := offers.any fun
    | .independent (.rolledCards _) _ | .independent (.cards _ _ _) _ | .rerollable .. => true
    | .linked alts _ => alts.any fun | .rolledCards _ | .cards _ _ _ => true | _ => false
    | _ => false
  let relicsAfter :=
    if !p.isActiveForHooks || !hasCardOffer then items
    else items.map fun r =>
      if r.isMelted then r
      else match (env.runRelic r.modelId).bonusPowerCardEveryNCombats with
        | some (n, key) =>
            if n == 0 then r
            else
              let seen := r.internalData.getNatD key 0 + 1
              { r with
                counter := Int.ofNat (seen % n)
                internalData := r.internalData.setNatNonZero key seen }
        | none => r
  let (extraOffers, relicsFinal, extraRng) ←
    if s.extraRewards.isEmpty then pure ([], relicsAfter, some curRng)
    else populateCardRewards env.runRelic env.upgradeSpec { p with relics := relicsAfter } s.extraRewards (some curRng)
  let (specOffers, ownerSpec, sharedSpec, personalSpec, oddsSpec, finalRng) ←
    rollExtraRunRewardSpecs env s { p with relics := relicsFinal } sharedBag personalBag curOdds extraRng s.extraRewardSpecs
  let nav := { s.nav with potionOdds := rolled.potionOdds, rarityOdds := oddsSpec, grabBag := sharedSpec }
  return (nav, personalSpec, displayOrder (offers ++ extraOffers ++ specOffers), ownerSpec.relics, finalRng)

private def acceptCombat (env : EffectEnv) (s : Expedition) (cs : CombatState)
    (outcome : CombatOutcome) : Except String Expedition := do
  if outcome == .ongoing then pure { s with phase := .combat, combat := some cs }
  else
    let persistent ← s.singlePlayer
    let some p := cs.findPlayer persistent.playerId | throw "combat lost its player"
    let some creature := cs.findCreature persistent.creatureId | throw "combat lost the player creature"
    let rs := s.nav.runState
    let rng := rs.rngSet
    let won := outcome == .victory
    let rngs := s.nav.rngsFor p.playerId
    let initial : DeckAcquisition := ⟨p, p.gold, creature.currentHp, creature.maxHp, cs.nextInstanceId⟩
    let (after, stream) ← if won then
        applyVictoryRelics env.runRelic env.upgradeSpec env.cardFactory rs.currentRoom initial rngs.rewards
      else pure (initial, rngs.rewards)
    let p := after.owner
    let (nav, personalBag, rewards, relics, next) ← if won then
        resolveCombatRewards env s p stream cs
      else pure (s.nav, s.personalRelicBag, [], p.relics, rngs.rewards)
    let rewards := if won then
        rewards ++
        (cs.returnedGoldFor p.playerId).map (fun amount => ExpeditionReward.independent (.gold amount)) ++
        (cs.extraGoldRewardsFor p.playerId).map (fun amount => ExpeditionReward.independent (.gold amount)) ++
        List.replicate (cs.extraCardRemovalCountFor p.playerId) (ExpeditionReward.independent .cardRemoval)
      else rewards
    let rs' := { rs with
      gold := after.gold
      players := [{ p with relics, nonCombatGenerationRng := none, combatState := none }]
      rngSet := { rng with
        shuffle := cs.shuffleRng.getD rng.shuffle
        monsterAi := cs.monsterAiRng.getD rng.monsterAi
        combatEnergyCosts := cs.combatEnergyCostsRng.getD rng.combatEnergyCosts
        combatCardSelection := cs.combatCardSelectionRng.getD rng.combatCardSelection
        combatOrbs := cs.combatOrbsRng.getD rng.combatOrbs
        combatCardGeneration := cs.combatCardGenerationRng.getD rng.combatCardGeneration
        combatPotionGeneration := cs.combatPotionGenerationRng.getD rng.combatPotionGeneration
        niche := cs.nicheRng.getD rng.niche
        combatTargets := cs.rng } }
    let nav :=
      if next.isSome || p.nonCombatGenerationRng.isSome then
        nav.setPlayerRngs p.playerId
          { rngs with
            rewards := if next.isSome then next else rngs.rewards
            nonCombatGeneration := p.nonCombatGenerationRng.orElse (fun _ => rngs.nonCombatGeneration) }
      else nav
    let nextPhase : ExpeditionPhase :=
      if !won then .terminal .defeat
      else if !s.shouldGiveRewards then
        match s.resumeEvent with
        | some (.active evId page evRng _) =>
            .event (.resumingCombat evId page evRng (!cs.escapedCreatures.isEmpty))
        | _ => .rewards
      else .rewards
    let finalResumeEv := match nextPhase with
      | .event (.resumingCombat ..) => none
      | _ => s.resumeEvent
    pure { s with
      nav := { nav with runState := rs' }, personalRelicBag := personalBag, nextInstanceId := after.nextId
      currentHp := after.hp, maxHp := after.maxHp, combat := none
      phase := nextPhase
      rewards := rewards, resumeEvent := finalResumeEv
      extraRewards := [], extraRewardSpecs := []
      shouldGiveRewards := true, fixedGoldReward := none }

private def potionSource (env : EffectEnv) (s : Expedition) : Option RunPotionSource :=
  s.standardRewardPools.map fun pool => ⟨pool.potions, fun mid => (env.potionEffect mid).any (!·.isOpaque)⟩

/-- Delicate Frond calls the single-potion factory afresh until full or refused.
    Unlike a bulk grant, this can repeat a model and stops at the first refusal. -/
private def fillBeforeCombat (env : EffectEnv) (s : Expedition) (p : Player) : Except String Player := do
  if !p.isActiveForHooks || !p.potions.contains none ||
      !p.relics.any (fun r => !r.isMelted && (env.runRelic r.modelId).fillPotionsBeforeCombat) then return p
  let some source := potionSource env s | throw "missing out-of-combat potion pool"
  unless validOrderedPotionPool source.pool do throw "invalid ordered potion reward pool"
  let some stream := p.nonCombatGenerationRng | throw "missing player NonCombatGeneration RNG"
  let mut rng := stream
  let mut slots := p.potions
  for slot in p.potions, i in [:p.potions.length] do
    if slot.isSome then continue
    let (candidate, next) ← rollPotionCandidate source.pool rng
    rng := next
    if preventsPotionProcurement env.runRelic p then break
    unless source.modeled candidate.modelId do throw s!"unknown generated potion: {candidate.modelId.entry}"
    slots := slots.set i (some ⟨candidate.modelId⟩)
  return { p with potions := slots, nonCombatGenerationRng := some rng }

/-- Clone one seat in run order. Deck IDs and Shuffle are shared across seats. -/
def prepareCombatPlayer (env : EffectEnv) (s : Expedition) (nextId : Nat) :
    Except String (Creature × Player × Nat × Rng × List ModelId) := do
  let p ← s.singlePlayer
  let (piles, afterDeckId) := cloneDeckForCombat p nextId
  let rs := s.nav.runState
  let (draw, shuffle) := Rng.unstableShuffle piles.draw rs.rngSet.shuffle
  let pCombat : PlayerCombatState :=
    { baseMaxEnergy := p.baseMaxEnergy, piles := { draw := draw }
      orbQueue := { capacity := min OrbQueue.maxCapacity p.baseOrbSlots }
      arrows := List.replicate p.baseArrowSlots {} }
  let pc : Creature :=
    { id := p.creatureId, modelId := p.characterId, side := .player
      playerId := some p.playerId, currentHp := s.currentHp, maxHp := s.maxHp }
  let ncg := (s.nav.rngsFor p.playerId).nonCombatGeneration
  -- Marked encounters are fixed before opening hooks and before summons.
  let active := s.nav.markedCombats.filterMap fun (pid, mid, coords) =>
    if pid == p.playerId && coords.contains s.nav.currentCoord &&
       p.relics.any (fun r => r.modelId == mid && !r.isMelted) then some mid else none
  let relics := p.relics.map fun r =>
    match (env.runRelic r.modelId).pickup with
    | .markCombatRooms _ => { r with counter := if active.contains r.modelId then 1 else 0 }
    | _ => r
  let p := { p with relics }
  let entering ← fillBeforeCombat env s { p with gold := rs.gold, nonCombatGenerationRng := ncg, combatState := some pCombat }
  return (pc, entering, afterDeckId, shuffle, active)

def combatStateFor (rs : RunState) (allies enemies : List Creature) (players : List Player)
    (nextId : Nat) (shuffle : Rng) (isBlitz : Bool) : CombatState :=
    { allies, enemies, players
      modifiers := rs.modifiers, badges := rs.badges, runModels := rs.runModels
      dominion := rs.dominion, ascensionLevel := rs.ascensionLevel, isDread := rs.isDread, isBlitz
      totalFloors := rs.totalFloors, nextInstanceId := nextId
      rng := rs.rngSet.combatTargets, shuffleRng := some shuffle, monsterAiRng := some rs.rngSet.monsterAi
      combatEnergyCostsRng := some rs.rngSet.combatEnergyCosts
      combatCardSelectionRng := some rs.rngSet.combatCardSelection
      combatOrbsRng := some rs.rngSet.combatOrbs
      combatCardGenerationRng := some rs.rngSet.combatCardGeneration
      combatPotionGenerationRng := some rs.rngSet.combatPotionGeneration
      nicheRng := some rs.rngSet.niche }

private def startEncounter (env : EffectEnv) (s : Expedition) (e : ExpeditionEncounter) : Except String Expedition := do
  unless isCombatRoom s.nav.runState.currentRoom do throw "not a combat room"
  unless !e.resumeParent || !s.parentRooms.isEmpty do throw "encounter has no parent room to resume"
  -- RewardsSet.WithRewardsFromRoom gates defaults by act, not by which boss point this is.
  unless e.defaultBossRewards.isEmpty ||
      (s.nav.runState.currentRoom == .boss && s.nav.runState.currentActIndex + 1 < s.actCount) do
    throw "default boss rewards require a boss before the last act"
  let rewards := e.defaultBossRewards ++ e.rewards
  unless rewards.all (fun r => r.status == .pending) && e.extraRewards.all (fun r => r.status == .pending) do
    throw "new encounters require pending rewards"
  let p ← s.singlePlayer
  if s.standardRewardPools.isSome && e.shouldGiveRewards then validateStandardRewards env s p e
  unless e.enemies.any (fun c => c.isAlive && c.isPrimaryEnemy) do throw "encounter has no living primary enemy"
  let mut seen := [p.creatureId]
  let mut nextId := p.deck.foldl (fun n c => max n (c.instanceId + 1)) s.nextInstanceId
  for c in e.enemies do
    if c.side != .enemy || seen.contains c.id then throw "invalid enemy creature or duplicate creature ID"
    let mid := (c.monster.map (·.modelId)).getD c.modelId
    if let some bp := env.monsterBlueprint mid then
      if bp.stateMachine.initialStateId.isEmpty &&
          (c.monster.bind fun m => bp.stateMachine.nodes m.currentMoveId).isNone then
        throw s!"missing or invalid monster move state: {mid.entry}"
    seen := c.id :: seen
    for pow in c.powers do nextId := max nextId (pow.instanceId + 1)
  let rs := s.nav.runState
  let (pc, entering, afterDeckId, shuffle, active) ← prepareCombatPlayer env s nextId
  let cs := combatStateFor rs [pc] e.enemies [entering] afterDeckId shuffle s.isBlitz
  let res ← beginCombatResumable env cs rs (runMonsterRoomEntry env) [] s.choiceSync
  let s' :=
    { s with
      nav.markedCombatHistory := s.nav.markedCombatHistory ++ active.map (fun mid => (rs.totalFloors, p.playerId, mid))
      encounter := some e.id
      escapeGoldRule := e.escapeGoldRule
      rewards := rewards
      extraRewards := e.extraRewards
      extraRewardSpecs := e.extraRewardSpecs
      shouldGiveRewards := e.shouldGiveRewards
      fixedGoldReward := e.fixedGoldReward
      resumeParent := e.resumeParent
      choiceSync := res.sync
      pendingCard := res.pending }
  acceptCombat env s' res.combat res.outcome

def legalTarget (cs : CombatState) (p : Player) (kind : TargetType) (target : Option CreatureId) : Bool :=
  let living := target.bind cs.findCreature |>.filter Creature.isAlive
  match kind with
  | .anyEnemy => living.any fun c => c.side == .enemy && c.isHittableFlag
  | .anyAlly => living.any fun c => c.isPlayer && c.id != p.creatureId
  | .anyPlayer => living.any Creature.isPlayer
  | .osty => living.any fun c => c.petOwnerId == some p.playerId
  | .self => target.isNone || target == some p.creatureId
  | _ => target.isNone

/-- A resolved multiplayer pickup owns only its recipient's deck, personal bag
    and HP. Solo Expedition state must never be substituted for the other players. -/
structure MultiplayerRelicOffer where
  nav : RunNavigationState
  personal : RelicGrabBag
  recipient : DeckAcquisition
  cards : List CardInstance

/-- MassiveScroll.cs:19–46. Use the player's Rewards stream, with base encounter
    odds, upgrade rolls and direct selection (no IsCardReward flag). -/
def offerMultiplayerRelic (env : EffectEnv) (nav : RunNavigationState) (personal : RelicGrabBag)
    (pid : PlayerId) (currentHp maxHp nextId : Nat) (mid : ModelId) :
    Except String MultiplayerRelicOffer := do
  unless nav.runState.players.length > 1 do throw "relic requires multiplayer"
  let .multiplayerCardChoice count := (env.runRelic mid).pickup | throw "unsupported multiplayer pickup"
  let (nav,hp,cap,next) ← obtainRunRelicWithState env.runRelic env.upgradeSpec nav currentHp maxHp
    nextId pid mid (deferOffers := true)
  let some owner := nav.runState.players.find? (·.playerId == pid) | throw "missing multiplayer recipient"
  let streams := nav.rngsFor pid
  let some rng := streams.rewards | throw "missing player Rewards RNG"
  let pool := (← env.multiplayerRewardCards owner).map fun (id, rarity) =>
    RewardCardCandidate.mk (ModelId.mkCard id) rarity none
  let (rolled, _, rng) ← rollStandardCombatCardsCount env.upgradeSpec pool nav.runState.currentActIndex
    .regularEncounter nav.rarityOdds rng count true
  let cards ← rolled.mapM fun c => materializeOfferedCard env pid "multiplayer" c.candidate c.upgraded
  let result ← modifyRunCards env.runRelic env.upgradeSpec owner (.reward false false false false) cards (some rng)
  let some rng := result.rewardsRng | throw "lost player Rewards RNG"
  let recipient := { owner with relics := result.relics }
  let nav := nav.setPlayerRngs pid { streams with rewards := some rng }
  let players := nav.runState.players.map fun p => if p.playerId == pid then recipient else p
  return ⟨{ nav with runState.players := players }, personal.removeRelic mid,
    ⟨recipient, owner.gold, hp, cap, freshDeckId owner.deck next⟩, result.cards⟩

def MultiplayerRelicOffer.choose (offer : MultiplayerRelicOffer) (env : EffectEnv) (slot : Option Nat) :
    Except String (RunNavigationState × DeckAcquisition) := do
  let s ← match slot with
    | none => pure offer.recipient
    | some i => do
        let some card := offer.cards[i]? | throw "multiplayer card slot out of range"
        offer.recipient.add env.runRelic env.upgradeSpec card
  let rs := offer.nav.runState
  let pid := s.owner.playerId
  let players := rs.players.map fun p => if p.playerId == pid then { s.owner with gold := s.gold } else p
  let passed := offer.cards.zipIdx.filterMap fun (card,i) =>
    if slot == some i then none
    else some (RunHistoryEntryEx.cardChoice rs.currentActIndex rs.totalFloors pid card.modelId false)
  return ({ offer.nav with runState.players := players, relicCardHistory := offer.nav.relicCardHistory ++ passed }, s)

private def selectRewardCard (env : EffectEnv) (owner : PlayerId) (offer : ExpeditionOffer)
    (slot : Nat) : Except String CardInstance := do
  match offer with
  | .cards choices .. =>
      choices[slot]?.elim (.error "card reward index out of range") .ok
  | .rolledCards choices =>
      let some picked := choices[slot]? | throw "card reward index out of range"
      materializeOfferedCard env owner "reward" picked.candidate picked.upgraded
  | _ => throw "reward is not a card reward"

private def acceptCardResult (env : EffectEnv) (s : Expedition) (r : HeadlessCardResult) :
    Except String Expedition := do
  if let some error := r.error then throw error
  acceptCombat env { s with choiceSync := r.sync, pendingCard := r.pending } r.combat r.outcome

def withoutOpaqueEffects (env : EffectEnv) : EffectEnv :=
  { env with cardEffect := fun card => (env.cardEffect card).filter (!·.isOpaque) }

def executeCombatInput (env : EffectEnv) (cs : CombatState) (p : Player)
    (pendingCard : Option PendingCardChoice) (sync : PlayerChoiceSynchronizer)
    (input : ExpeditionCombatInput) : Except String HeadlessCardResult := do
  let some live := cs.findPlayer p.playerId | throw "missing combat player"
  let some pcs := live.combatState | throw "missing player combat state"
  unless cs.isInProgress && cs.currentSide == .player &&
      (pcs.phase == .play || (pendingCard.isSome && pcs.phase == .start)) do
    throw "not the player play phase"
  if let .answerCardChoice pid id result := input then
    let some pending := pendingCard | throw "no pending card choice"
    unless pending.accepts cs pid id result do throw "invalid or unreserved expedition card choice"
    let sync := sync.recordChoice pid id result
    let resumed ← resumeCardPlay (withoutOpaqueEffects env) cs pending 0 [(pid, id, result)] sync
    return resumed
  unless pendingCard.isNone do throw "a card choice is pending"
  match input with
  | .playCard id target =>
      let some card := pcs.piles.hand.find? (·.instanceId == id) | throw "card instance is not in hand"
      let targetType := (env.behaviorReg cs card.modelId).cardTargetType cs card
      unless legalTarget cs p targetType target do throw "invalid card target"
      let some spec := env.cardEffect card | throw s!"unmodeled card: {card.modelId.entry}"
      if spec.isOpaque then throw s!"unmodeled card operation: {card.modelId.entry}"
      let r := execPlayCardHeadless (withoutOpaqueEffects env) cs p.playerId id
        (if targetType == .self then some p.creatureId else target) 0 [] sync
      if !r.accepted && r.error.isNone then throw s!"card cannot be played: {card.modelId.entry}"
      pure r
  | .usePotion slot target =>
      let some pot := live.potions[slot]?.join | throw "empty potion slot"
      let some prog := env.potionEffect pot.modelId | throw s!"unmodeled potion: {pot.modelId.entry}"
      if prog.isOpaque then throw s!"unmodeled potion operation: {pot.modelId.entry}"
      let r := execUsePotionResumable (withoutOpaqueEffects env) cs p.playerId slot target 0 [] sync
      if !r.accepted && r.error.isNone then throw s!"potion cannot be used: {pot.modelId.entry}"
      pure r
  | .discardPotion slot =>
      let (next, ok) := discardCombatPotion cs env.behaviorReg p.playerId slot
      unless ok do throw "empty potion slot"
      let (checked, outcome) := checkWinCondition (checkAllPlayersDead next) (env.behaviorReg next)
      return { combat := checked, outcome, sync, accepted := true }
  | .answerCardChoice .. => throw "no pending card choice"
  | .undoEndTurn => throw "no pending end turn"
  | .endTurn | .endTurnWithChoices _ =>
      if rippleBasinTurnNeedsHistory cs then throw "missing combat history for turn-end Ripple Basin"
      for enemy in cs.enemies do
        let mid := (enemy.monster.map (·.modelId)).getD enemy.modelId
        if enemy.isAlive && (env.monsterBlueprint mid).isNone then throw s!"unmodeled enemy: {mid.entry}"
      let choices := match input with | .endTurnWithChoices xs => xs | _ => []
      let result ← execEnemyTurnResumable env cs 0 choices sync
      unless result.stream.isEmpty do throw "unused enemy turn choices"
      pure result

private def combatInput (env : EffectEnv) (s : Expedition) (input : ExpeditionCombatInput) : Except String Expedition := do
  let some cs := s.combat | throw "missing expedition combat"
  let p ← s.singlePlayer
  acceptCardResult env s (← executeCombatInput env cs p s.pendingCard s.choiceSync input)

private def rewardAt (s : Expedition) (i : Nat) : Except String ExpeditionReward := do
  let some r := s.rewards[i]? | throw "reward index out of range"
  pure r

private def settle (s : Expedition) (i : Nat) (r : ExpeditionReward) (status : ExpeditionRewardState) : Expedition :=
  { s with rewards := s.rewards.set i (r.setStatus status) }

private def checkPotionInventory (s : Expedition) (_p : Player) : Except String Unit := do
  checkStandardRun s

/-- Only admit verified combat-only programs here. A generated program by itself does not
    establish that all of the potion's hooks and legal use windows are modeled. -/
private def canClaimResolvedPotion (env : EffectEnv) (mid : ModelId) : Bool :=
  mid.category == ModelCategory.potion.slug &&
    ["BEETLE_JUICE", "BLOCK_POTION", "CUNNING_POTION", "DEXTERITY_POTION", "ENERGY_POTION", "EXPLOSIVE_AMPOULE",
     "FIRE_POTION", "POISON_POTION", "STRENGTH_POTION", "VULNERABLE_POTION"].contains mid.entry &&
    (env.potionEffect mid).any (!·.isOpaque)

private def procureResolvedPotion (s : Expedition) (env : EffectEnv) (p : Player) (mid : ModelId) :
    Except String Player := do
  checkPotionInventory s p
  if preventsPotionProcurement env.runRelic p then throw "potion procurement not allowed"
  unless canClaimResolvedPotion env mid do throw s!"unmodeled potion reward: {mid.entry}"
  let some slot := p.potions.findIdx? (·.isNone) | throw "potion inventory is full"
  return { p with potions := p.potions.set slot (some ⟨mid⟩) }

/-- The ordinary room actions below do not emulate unmodeled room modifiers or unknown relics. -/
private def standardRoomPlayer (env : EffectEnv) (s : Expedition) (room : RoomType) : Except String Player := do
  unless s.nav.runState.currentRoom == room do throw "wrong expedition room"
  let p ← s.singlePlayer
  checkStandardRun s true
  unless p.relics.all (fun r => r.isMelted || (env.runRelic r.modelId).modeledInStandardRoom) do
    throw "unsupported relic or modifier for this room action"
  return p

private def stockNative (env : EffectEnv) (s : Expedition) (pools : StandardMerchantPools) : Except String Expedition := do
  let p ← s.standardRoomPlayer env .shop
  unless s.merchantStock.isNone do throw "merchant stock already opened"
  unless s.nav.runState.ascensionLevel == 0 && s.actCount == 3 do
    throw "unmodeled native merchant context"
  let rngs := s.nav.rngsFor p.playerId
  let some shops := rngs.shops | throw "missing player Shops RNG"
  let some personal := s.personalRelicBag | throw "missing personal merchant relic bag"
  let (native, personal, shared, after) ←
    rollStandardMerchantStock pools s.nav.rarityOdds personal s.nav.grabBag shops
  let nav := { s.nav with grabBag := shared }.setPlayerRngs p.playerId { rngs with shops := some after }
  pure
    { s with
      nav := nav
      personalRelicBag := some personal
      merchantStock := some { native := some native, merchantPools := some pools } }

def enterAncient (s : Expedition) (spec : AncientSpec) (offers : List ModelId)
    (runRelics : RunRelicRegistry := fun _ => RunRelicBehavior.neutral)
    (rewardCharacter : Option ModelId := none) :
    Except String Expedition := do
  unless s.phase == .map do throw "action is not allowed in the current expedition phase"
  let start := s.nav.actMap.startPoint
  unless s.nav.runState.currentActIndex == spec.actIndex && s.nav.visited.isEmpty &&
      (s.nav.actMap.getPoint start).any (·.pointType == .ancient) do
    throw "ancient must be entered at the start of its act"
  checkStandardRun s true
  if s.isBlitz then throw "unsupported Blitz ancient options"
  let entered ← enterPoint { runRelic := runRelics } s start .event
  let p ← entered.singlePlayer
  unless spec.validOffers p offers do throw "invalid resolved ancient offers"
  -- Darv.cs:157–165, DustyTome.cs:SetupForPlayer: the roll belongs to display,
  -- even with one eligible card, and even if another relic is eventually taken.
  let mut nav := entered.nav
  let mut payload := rewardCharacter
  for mid in offers do
    if let .upgradedClassCard targets := (runRelics mid).pickup then
      let streams := nav.rngsFor p.playerId
      let some rng := streams.rewards | throw "missing player Rewards RNG"
      let ids := targets.filterMap fun (id, entry) =>
        if ModelId.mkCharacter id == p.characterId then some (ModelId.mkCard entry) else none
      let (some card, next) := rng.nextItem ids | throw "missing ancient card for character"
      payload := some card
      nav := nav.setPlayerRngs p.playerId { streams with rewards := some next }
  pure { entered with
    nav := { nav with runState.currentActAncient := some (ModelId.mkEvent spec.id) }
    currentHp := spec.entryHp s.nav.runState.ascensionLevel entered.currentHp entered.maxHp
    phase := .ancient (.choosing spec.id offers spec.supportedPickups payload) }

private def showCustomRewards (s : Expedition) (offers : List ExpeditionReward)
    (curse : Option (List String) := none) : Expedition :=
  let sorted := displayOrder offers
  let next := { s with phase := .rewards, rewards := sorted, requiredRewardCurse := curse }
  if s.phase == .rewards then
    { next with suspendedRewards := (s.rewards, s.requiredRewardCurse) :: s.suspendedRewards }
  else if s.phase == .ancient .settled then { next with resumeAncient := true }
  else if match s.phase with | .event _ => true | _ => false then next
  else { next with parentRooms := s.nav.runState.currentRoom :: s.parentRooms, resumeParent := true }

/-- CardReward.cs:328–338 records the old choices and clears the ability before repopulating. -/
private def rerollCardReward (env : EffectEnv) (s : Expedition) (i : Nat) : Except String Expedition := do
  let .rerollable offer source count ← s.rewardAt i | throw "reward cannot be rerolled"
  let p ← s.singlePlayer
  unless canReroll env p do throw "card reroll unavailable"
  let ids ← match offer with
    | .rolledCards cards => pure (cards.map (·.modelId))
    | .cards cards .. => pure (cards.map (·.modelId))
    | _ => throw "not a card reward"
  let streams := s.nav.rngsFor p.playerId
  let some rng := streams.rewards | throw "missing player Rewards RNG"
  let (next, owner, odds, rng) ← generateCardOffer env s p source count s.nav.rarityOdds rng
  let nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some rng }
  let rs := nav.runState
  let entries := ids.map fun id => RunHistoryEntryEx.cardChoice rs.currentActIndex rs.totalFloors p.playerId id false
  return { s with
    rewards := s.rewards.set i (.independent next)
    nav := { nav with runState.players := [owner], rarityOdds := odds, relicCardHistory := nav.relicCardHistory ++ entries } }

private def offerRunRewards (env : EffectEnv) (s : Expedition) (specs : List RunRewardSpec) :
    Except String Expedition := do
  if specs.isEmpty then return s
  let p ← s.singlePlayer
  let rngs := s.nav.rngsFor p.playerId
  let (offers, owner, shared, personal, odds, rng) ←
    rollExtraRunRewardSpecs env s p s.nav.grabBag s.personalRelicBag s.nav.rarityOdds rngs.rewards specs
  let nav := if rng.isSome then s.nav.setPlayerRngs p.playerId { rngs with rewards := rng } else s.nav
  let base :=
    { s with
      personalRelicBag := personal
      nav := { nav with rarityOdds := odds, grabBag := shared, runState.players := [owner] } }
  return showCustomRewards base offers

private def addPickupCards (env : EffectEnv) (s : Expedition) (cards : List CardInstance) :
    Except String Expedition := do
  let p ← s.singlePlayer
  let state : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, freshDeckId p.deck s.nextInstanceId⟩
  let result ← state.addBatch env.runRelic env.upgradeSpec cards
  return { s with nav.runState.players := [result.owner], nav.runState.gold := result.gold
                  currentHp := result.hp, maxHp := result.maxHp, nextInstanceId := result.nextId }

private def addBundleCards (env : EffectEnv) (s : Expedition) (cards : List CardInstance) :
    Except String Expedition := do
  let p ← s.singlePlayer
  let mut acc : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, freshDeckId p.deck s.nextInstanceId⟩
  for card in cards do
    acc ← acc.add env.runRelic env.upgradeSpec card
  return { s with nav.runState.players := [acc.owner], nav.runState.gold := acc.gold
                  currentHp := acc.hp, maxHp := acc.maxHp, nextInstanceId := acc.nextId }

/-- ScrollBoxes.cs:69–103: direct bundles lack IsCardReward. Only the designated
    character rolls for a triple, which does not reserve any ordinary card ID. -/
private def generateCardBundles (env : EffectEnv) (s : Expedition) (bonusCharacter : ModelId)
    (bonusCard : String) : Except String Expedition := do
  let p ← s.singlePlayer
  let streams := s.nav.rngsFor p.playerId
  let some startRng := streams.rewards | throw "missing player Rewards RNG"
  let some pool := s.standardRewardPools | throw "missing card pools for bundles"
  let commons := pool.cards.filter (·.rarity == .common)
  let uncommons := pool.cards.filter (·.rarity == .uncommon)
  let mut rng := startRng
  let mut used : List ModelId := []
  let mut bundles : List (List CardInstance) := []
  for _ in [:2] do
    if p.characterId == bonusCharacter then
      let (roll, next) := rng.nextInt 100
      rng := next
      if roll == 0 then
        let some raw := env.cardFactory bonusCard p.playerId 0 | throw s!"unknown bundle card: {bonusCard}"
        unless (env.cardEffect raw).any (!·.isOpaque) do throw s!"unmodeled bundle card: {bonusCard}"
        bundles := bundles ++ [List.replicate 3 { raw with isCanonical := false, ownerId := p.playerId }]
        continue
    let available := fun (cards : List RewardCardCandidate) =>
      if used.isEmpty then cards else cards.filter fun c => !used.contains c.modelId
    let (pair, next) ← sampleDistinctCards (available commons) 2 rng
    let (third, next) ← sampleDistinctCards (available uncommons) 1 next
    rng := next
    let cards ← (pair ++ third).mapM fun c => materializeOfferedCard env p.playerId "relic" c
    used := cards.map (·.modelId)
    bundles := bundles ++ [cards]
  let nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some rng }
  return { s with nav, phase := .relicBundleChoice bundles s.phase }

/-- CardFactory uses reward hooks but not the IsCardReward flag for direct Choose-a-Card screens. -/
private def generatePickupCards (env : EffectEnv) (s : Expedition) (kind : GeneratedDeckPickup) :
    Except String Expedition := do
  let p ← s.singlePlayer
  let streams := s.nav.rngsFor p.playerId
  let some rng := streams.rewards | throw "missing player Rewards RNG"
  let some pool := s.standardRewardPools | throw "missing card pools for generated pickup"
  let (rolled, next) ← match kind with
    | .chooseColorless => do
      let (cards, _, next) ← rollStandardCombatCardsCount env.upgradeSpec pool.colorlessCards
        s.nav.runState.currentActIndex .regularEncounter s.nav.rarityOdds rng 2 true
      pure (cards, next)
    | .singleRare | .chooseRare _ =>
      rollUniformCards pool.cards .rare (if kind == .singleRare then 1 else 3) rng
  let cards ← rolled.mapM fun c => materializeOfferedCard env p.playerId "relic" c.candidate c.upgraded
  let result ← modifyRunCards env.runRelic env.upgradeSpec p (.reward false false false false) cards (some next)
  let some finalRng := result.rewardsRng | throw "lost player Rewards RNG"
  let nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some finalRng }
  let base := { s with nav := { nav with runState.players := [{ p with relics := result.relics }] } }
  match kind with
  | .singleRare => addPickupCards env base result.cards
  | .chooseRare extra => return { base with phase := .relicCardChoice result.cards (some extra) s.phase }
  | .chooseColorless => return { base with phase := .relicCardChoice result.cards none s.phase }

private def settlePickupChoice (env : EffectEnv) (s : Expedition) (cards : List CardInstance)
    (extra : Option String) (slot : Option Nat) : Except String Expedition := do
  let p ← s.singlePlayer
  let picked ← slot.mapM fun i => cards[i]?.elim (.error "relic card slot out of range") .ok
  let curse ← extra.mapM fun entry => do
    let some card := env.cardFactory entry p.playerId 0 | throw s!"unknown extra pickup card: {entry}"
    unless (env.cardEffect card).any (!·.isOpaque) do throw s!"unmodeled extra pickup card: {entry}"
    return card
  let next ← addPickupCards env s (picked.toList ++ curse.toList)
  let rs := s.nav.runState
  let history := cards.zipIdx.filterMap fun (card, i) =>
    if some i == slot then none else
      some (RunHistoryEntryEx.cardChoice rs.currentActIndex rs.totalFloors p.playerId card.modelId false)
  return { next with nav.relicCardHistory := next.nav.relicCardHistory ++ history }

/-- SeaGlass.cs:69–84: three separate factory calls, hence three separate modifier passes. -/
private def generateCardGrid (env : EffectEnv) (s : Expedition) (character : ModelId) (count : Nat) :
    Except String Expedition := do
  let p ← s.singlePlayer
  let pools ← classCandidates env p character
  let streams := s.nav.rngsFor p.playerId
  let some start := streams.rewards | throw "missing player Rewards RNG"
  let mut rng := start
  let mut owner := p
  let mut grid := []
  for rarity in [CardRarity.common, .uncommon, .rare] do
    let (rolled, next) ← sampleDistinctCards (pools.filter (·.rarity == rarity)) count rng
    let cards ← rolled.mapM fun c => materializeOfferedCard env p.playerId "grid" c
    let result ← modifyRunCards env.runRelic env.upgradeSpec owner (.reward false false false false) cards (some next)
    let some after := result.rewardsRng | throw "lost player Rewards RNG"
    rng := after
    owner := { owner with relics := result.relics }
    grid := grid ++ result.cards
  let nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some rng }
  return { s with nav := { nav with runState.players := [owner] }, phase := .relicCardGrid grid s.phase }

/-- Kaleidoscope.cs:29–49 generates singles, then populates two manually supplied CardRewards. -/
private def offerMixedClassRewards (env : EffectEnv) (s : Expedition) : Except String Expedition := do
  let p ← s.singlePlayer
  let streams := s.nav.rngsFor p.playerId
  let some rng := streams.rewards | throw "missing player Rewards RNG"
  let some nc := streams.nonCombatGeneration | throw "missing player NonCombatGeneration RNG"
  let others := (env.unlockedClasses p).filter (· != p.characterId)
  let pools ← (others.mergeSort (fun a b => decide (a.entry ≤ b.entry))).mapM (classCandidates env p)
  let finish := fun (rolled : RolledRewardCard) (next : Rng) => do
    let card ← materializeOfferedCard env p.playerId "reward" rolled.candidate rolled.upgraded
    let result ← modifyRunCards env.runRelic env.upgradeSpec p (.reward false false false false) [card] (some next)
    let [card] := result.cards | throw "expected one generated card"
    let some stream := result.rewardsRng | throw "lost player Rewards RNG"
    pure (card, stream)
  let (groups, nc', rng') ← rollMixedClassRewards env.upgradeSpec pools s.nav.runState.currentActIndex
    s.nav.rarityOdds nc rng finish
  let offers := groups.map fun cards => ExpeditionReward.independent (.cards cards)
  let (populated, relics, next) ← populateCardRewards env.runRelic env.upgradeSpec p offers (some rng')
  let nav := s.nav.setPlayerRngs p.playerId { streams with nonCombatGeneration := some nc', rewards := next }
  return showCustomRewards { s with nav := { nav with runState.players := [{ p with relics }] } } populated

private def pickupCardFactory (env : EffectEnv) : CardFactory := fun entry owner id => do
  let card ← env.cardFactory entry owner id
  guard ((env.cardEffect card).any (!·.isOpaque))
  return card

private def acquireRelic (env : EffectEnv) (s : Expedition) (pid : PlayerId) (mid : ModelId)
    (selected : Option (List CardInstanceId)) (deferOffers isWax : Bool)
    (initialData : InternalData := InternalData.empty) : Except String Expedition := do
  let pBefore ← s.singlePlayer
  let factory := pickupCardFactory env
  -- Map relics consult the native party size and the owner's original slot.
  let context := match (env.runRelic mid).pickup with
    | .markCombatRooms .. | .replacePath .. =>
      { s.nav with runState.players := s.companions.insertIdx s.playerSlot pBefore }
    | _ => s.nav
  let (nav, nextHp, nextMaxHp, nextCardId) ←
    obtainRunRelicWithState env.runRelic env.upgradeSpec context s.currentHp s.maxHp s.nextInstanceId pid mid selected
      (some env.behaviorReg) factory (potionSource env s) env.transformationPool deferOffers isWax initialData
  let nav := { nav with runState.players := nav.runState.players.filter (·.playerId == pid) }
  let personalAfter :=
    let bag0 := if (env.runRelic mid).stackable then s.personalRelicBag
      else s.personalRelicBag.map (·.removeRelic mid)
    match (env.runRelic mid).pickup with
    | .replaceStarterRelic upgrades fallback =>
        match pBefore.relics.find? (·.rarity == .starter) with
        | none => bag0
        | some orig =>
            let repMid := ModelId.mkRelic ((upgrades.lookup orig.modelId.entry).getD fallback)
            if (env.runRelic repMid).stackable then bag0 else bag0.map (·.removeRelic repMid)
    | _ => bag0
  let base : Expedition :=
    { s with
      nav := nav
      currentHp := nextHp
      maxHp := nextMaxHp
      nextInstanceId := nextCardId
      personalRelicBag := personalAfter }
  if nextHp == 0 && s.currentHp > 0 then return { base with phase := .terminal .defeat, rewards := [] }
  return base

private def drawRelic (s : Expedition) (pid : PlayerId) : Except String (ModelId × Expedition) := do
  let streams := s.nav.rngsFor pid
  let some rng := streams.rewards | throw "missing player Rewards RNG"
  let (mid, shared, personal, next) := pullRewardRelic s.nav.grabBag s.personalRelicBag rng
  let nav := s.nav.setPlayerRngs pid { streams with rewards := some next }
  return (mid, { s with nav := { nav with grabBag := shared }, personalRelicBag := personal })

private def grantSampledCards (env : EffectEnv) (s : Expedition) (pid : PlayerId)
    (pool : List String) (draws : Nat) (extra : List String) : Except String Expedition := do
  let streams := s.nav.rngsFor pid
  let some rng := streams.nonCombatGeneration | throw "missing player NonCombatGeneration RNG"
  let candidates := pool.map fun id => RewardCardCandidate.mk (ModelId.mkCard id) .curse none
  let (picked, next) ← sampleDistinctCards candidates draws rng
  let cards ← (picked.map (·.modelId.entry) ++ extra).mapM fun id =>
    (pickupCardFactory env id pid 0).elim (.error s!"unknown granted card: {id}") .ok
  let nav := s.nav.setPlayerRngs pid { streams with nonCombatGeneration := some next }
  addBundleCards env { s with nav } cards

private def applyRelicPickupWithCustomRewards (env : EffectEnv) (s : Expedition)
    (pid : PlayerId) (mid : ModelId) (selected : Option (List CardInstanceId))
    (payload : Option ModelId := none) (isWax : Bool := false)
    (initialData : InternalData := InternalData.empty) : Except String Expedition := do
  if let .multiplayerCardChoice _ := (env.runRelic mid).pickup then
    let some personal := s.personalRelicBag | throw "missing personal relic bag"
    let rs := s.eventContext
    unless rs.players.length > 1 do throw "relic requires multiplayer"
    let offer ← offerMultiplayerRelic env { s.nav with runState := rs } personal pid
      s.currentHp s.maxHp s.nextInstanceId mid
    return { s with
      nav := { offer.nav with runState.players := [offer.recipient.owner] }
      personalRelicBag := some offer.personal, nextInstanceId := offer.recipient.nextId
      phase := .relicCardChoice offer.cards none s.phase }
  let base ← acquireRelic env s pid mid selected true isWax initialData
  if base.phase == .terminal .defeat then return base
  let factory := pickupCardFactory env
  match (env.runRelic mid).pickup with
  | .pullRelicsThenBasics count basics => do
      let p ← base.singlePlayer
      let some (strike, defend) := basics.lookup p.characterId.entry | throw "missing character basics"
      let mut cur := base
      for _ in [:count] do
        let (id, next) ← drawRelic cur pid
        cur ← acquireRelic env next pid id none false false
        if cur.phase == .terminal .defeat then return cur
      let cards ← [strike, defend].mapM fun id =>
        (factory id pid 0).elim (.error s!"unknown basic: {id}") .ok
      addBundleCards env cur cards
  | .waxRelics count _ => do
      let mut cur := base
      let mut offers := []
      for _ in [:count] do
        let (id, next) ← drawRelic cur pid
        cur := next
        offers := ExpeditionReward.independent (.waxRelic id) :: offers
      return showCustomRewards cur offers.reverse
  | .requiredRelicsThenCurse solo party count curses => do
      let pool := if s.companions.isEmpty then solo else party
      let p ← base.singlePlayer
      let streams := base.nav.rngsFor pid
      let some rng := streams.nonCombatGeneration | throw "missing player NonCombatGeneration RNG"
      let valid ← (pool.map ModelId.mkRelic).filterM (env.eligibleStartingRelic p)
      let (shuffled, next) := Rng.unstableShuffle valid rng
      let nav := base.nav.setPlayerRngs pid { streams with nonCombatGeneration := some next }
      let offers := (shuffled.take count).map fun id => ExpeditionReward.independent (.relic id)
      return showCustomRewards { base with nav } offers (some curses)
  | .offerRewards specs | .grantCardAndOfferRewards _ specs => offerRunRewards env base specs
  | .generatedDeck kind => generatePickupCards env base kind
  | .cardBundles character card => generateCardBundles env base character card
  | .classCardGrid count => do
      let some id := payload | throw "missing card grid character"
      generateCardGrid env base id count
  | .mixedClassRewards => offerMixedClassRewards env base
  | .upgradedClassCard targets => do
      let some id := payload | throw "missing resolved ancient card"
      let p ← base.singlePlayer
      unless targets.contains (p.characterId.entry, id.entry) && id == ModelId.mkCard id.entry do
        throw "invalid resolved ancient card"
      let some card := factory id.entry pid 0 | throw s!"unknown ancient card: {id.entry}"
      addBundleCards env base [← upgradeCardWith env.upgradeSpec card]
  | .sampleThenGrant pool draws entry copies =>
      grantSampledCards env base pid pool draws (List.replicate copies entry)
  | .tryPotionAndGrant potion entry => do
      let id := ModelId.mkPotion potion
      unless (env.potionEffect id).any (!·.isOpaque) do throw s!"unknown granted potion: {potion}"
      let some card := factory entry pid 0 | throw s!"unknown granted card: {entry}"
      let p ← base.singlePlayer
      let p := if preventsPotionProcurement env.runRelic p then p
        else (p.addPotionToFirstEmptySlot ⟨id⟩).getD p  -- PotionCmd.cs:29–55: refusal does not cancel the curse.
      addBundleCards env { base with nav.runState.players := [p] } [card]
  | _ => pure base

private def purchaseCard (env : EffectEnv) (s : Expedition) (slot : Nat) (free : Bool) : Except String Expedition := do
  let p ← s.standardRoomPlayer env .shop
  let some stock := s.merchantStock | throw "missing merchant stock"
  let fresh := freshDeckId p.deck s.nextInstanceId
  let (p, stock, nav, gold) ← match stock.native with
    | none =>
        let (p, stock, gold) ← buyMerchantCard env.upgradeSpec p stock slot s.nav.runState.gold fresh env.runRelic free
        pure (p, stock, s.nav, gold)
    | some native => do
      let some (some quote) := native.cards[slot]? | throw "merchant card slot is not stocked"
      let (p, gold) ← buyMerchantDeckCard env.upgradeSpec p (if free then 0 else quote.price) s.nav.runState.gold fresh
        (fun _ => materializeOfferedCard env p.playerId "merchant" quote.candidate) env.runRelic
      let (replacement, navAfter) ←
        if shouldRefillMerchantEntry env.runRelic p then
          match stock.merchantPools with
          | none => pure (none, s.nav)
          | some pools =>
              let rngs := s.nav.rngsFor p.playerId
              let some shops := rngs.shops | throw "missing player Shops RNG"
              let (rep, nextShops) ← restockMerchantCardSlot pools s.nav.rarityOdds native slot shops
              pure (rep, s.nav.setPlayerRngs p.playerId { rngs with shops := some nextShops })
        else pure (none, s.nav)
      let updated := { native with cards := native.cards.set slot replacement }
      pure (p, { stock with native := some updated }, navAfter, gold)
  let spent := s.nav.runState.gold - gold
  let result ← afterDeckCardAdded env.runRelic env.upgradeSpec ⟨p, gold, s.currentHp, s.maxHp, fresh + 1⟩
  let owner := afterMerchantPurchase env.runRelic result.owner spent
  pure { s with
    merchantStock := some stock, nextInstanceId := result.nextId
    currentHp := result.hp, maxHp := result.maxHp
    nav := { nav with runState.players := [owner], runState.gold := result.gold } }

private def purchasePotion (env : EffectEnv) (s : Expedition) (slot : Nat) (free : Bool) : Except String Expedition := do
  let p ← s.standardRoomPlayer env .shop
  let some stock := s.merchantStock | throw "missing merchant stock"
  let some native := stock.native | throw "missing native merchant stock"
  let some (some quote) := native.potions[slot]? | throw "merchant potion slot is not stocked"
  let price := if free then 0 else effectiveMerchantPrice env.runRelic p quote.price
  unless price ≤ s.nav.runState.gold do throw "insufficient gold for merchant potion"
  if free then
    unless quote.modelId.category == ModelCategory.potion.slug &&
        (env.potionEffect quote.modelId).any (!·.isOpaque) do throw "unknown automatic merchant potion"
    if preventsPotionProcurement env.runRelic p || !p.potions.contains none then return s
  let p ← if free then do
      let some next := p.addPotionToFirstEmptySlot ⟨quote.modelId⟩ | throw "invalid potion slot"
      pure next
    else procureResolvedPotion s env p quote.modelId
  let (replacement, navAfter) ←
    if shouldRefillMerchantEntry env.runRelic p then
      match stock.merchantPools with
      | none => pure (none, s.nav)
      | some pools =>
          let rngs := s.nav.rngsFor p.playerId
          let some shops := rngs.shops | throw "missing player Shops RNG"
          let (rep, nextShops) ← restockMerchantPotionSlot pools shops
          pure (rep, s.nav.setPlayerRngs p.playerId { rngs with shops := some nextShops })
    else pure (none, s.nav)
  let p := afterMerchantPurchase env.runRelic p price
  let updated := { native with potions := native.potions.set slot replacement }
  pure { s with
    merchantStock := some { stock with native := some updated }
    nav := { navAfter with runState.players := [p], runState.gold := s.nav.runState.gold - price } }

private def purchaseRelic (env : EffectEnv) (s : Expedition) (slot : Nat) (free : Bool)
    (selected : Option (List CardInstanceId)) : Except String Expedition := do
  let p ← s.standardRoomPlayer env .shop
  let some stock := s.merchantStock | throw "missing merchant stock"
  let some native := stock.native | throw "missing native merchant stock"
  let some (some quote) := native.relics[slot]? | throw "merchant relic slot is not stocked"
  let price := if free then 0 else effectiveMerchantPrice env.runRelic p quote.price
  unless price ≤ s.nav.runState.gold do throw "insufficient gold for merchant relic"
  unless (env.runRelic quote.modelId).rarity.isSome do
    throw s!"unmodeled merchant relic purchase: {quote.modelId.entry}"
  let paid := { s.nav with runState.gold := s.nav.runState.gold - price }
  let basePicked ← applyRelicPickupWithCustomRewards env { s with nav := paid } p.playerId quote.modelId selected
  let pAfter ← basePicked.singlePlayer
  let (replacement, personalAfter, navAfter) ←
    if shouldRefillMerchantEntry env.runRelic pAfter then
      match stock.merchantPools with
      | none => pure (none, basePicked.personalRelicBag, basePicked.nav)
      | some pools =>
          let rngs := basePicked.nav.rngsFor p.playerId
          let some shops := rngs.shops | throw "missing player Shops RNG"
          let bagIn := basePicked.personalRelicBag.getD basePicked.nav.grabBag
          let (rep, bagOut, sharedOut, nextShops) ←
            restockMerchantRelicSlot pools native bagIn basePicked.nav.grabBag shops
          let personal' := basePicked.personalRelicBag.map fun _ => bagOut
          let nav' := ({ basePicked.nav with grabBag := sharedOut }).setPlayerRngs p.playerId
            { rngs with shops := some nextShops }
          pure (rep, personal', nav')
    else pure (none, basePicked.personalRelicBag, basePicked.nav)
  let pFinal := afterMerchantPurchase env.runRelic pAfter price
  let navFinal := { navAfter with runState.players := navAfter.runState.players.map fun q =>
    if q.playerId == p.playerId then pFinal else q }
  let updated := { native with relics := native.relics.set slot replacement }
  pure { basePicked with
    nav := navFinal, personalRelicBag := personalAfter
    merchantStock := some { stock with native := some updated } }

private def purchaseRemoval (env : EffectEnv) (s : Expedition) (cid : Nat) (free : Bool) : Except String Expedition := do
  let p ← s.standardRoomPlayer env .shop
  let some stock := s.merchantStock | throw "missing merchant stock"
  let (p, stock, gold) ← removeMerchantCardWithRelics env.runRelic p stock cid
    s.nav.runState.ascensionLevel s.shopRemovals s.nav.runState.gold free
  let p := afterMerchantPurchase env.runRelic p (s.nav.runState.gold - gold)
  pure { s with
    merchantStock := some stock, shopRemovals := s.shopRemovals + 1
    nav.runState.players := [p], nav.runState.gold := gold }

private def autoShop (env : EffectEnv) (p : Player) : Bool :=
  p.isActiveForHooks && p.relics.any fun r => !r.isMelted && (env.runRelic r.modelId).purchaseAllOnShopEntry

private def needsShopSelection (pickup : RunRelicPickup) (p : Player) : Bool :=
  match pickup with
  | .enchantDeck kind _ (.range low _) | .enchantDeck kind _ (.shuffledRange low _) =>
      (p.deck.filter (kind.canEnchant ·)).length > low
  | .duplicateDeckCard => p.deck.any (·.cardType != .quest)
  | _ => false

/-- LordsParasol.cs:88–146. A suspended pickup resumes at the next slot.
    A refill never adds another iteration to the current pass. -/
private def continueShop (env : EffectEnv) (s : Expedition) (first : Nat) : Except String Expedition := do
  let some stock := s.merchantStock | throw "missing automatic merchant stock"
  let mut next := s
  if let some native := stock.native then
    for i in [first:native.relics.length] do
      if let some (some q) := native.relics[i]? then
        if needsShopSelection (env.runRelic q.modelId).pickup (← next.singlePlayer) then
          return { next with phase := .merchantRelicSelection i }
        next ← purchaseRelic env next i true none
        if next.phase == .rewards then return { next with resumeMerchantSlot := some (i + 1) }
    for (q,i) in native.potions.zipIdx do
      if q.isSome then next ← purchasePotion env next i true
  let owner ← next.singlePlayer
  if stock.removalUsed || !owner.deck.any (·.isRemovable) then return next
  return { next with phase := .merchantRemoval }

/-- The inventory becomes available at the Expedition stock action. The native
    list already contains character slots before colorless slots. -/
private def openShop (env : EffectEnv) (s : Expedition) : Except String Expedition := do
  unless autoShop env (← s.singlePlayer) do return s
  let some stock := s.merchantStock | throw "missing automatic merchant stock"
  let stocked := match stock.native with
    | some native => native.cards.map Option.isSome
    | none => stock.cards.map Option.isSome
  let mut next := s
  for (available,i) in stocked.zipIdx do
    if available then next ← purchaseCard env next i true
  continueShop env next 0

/-- `OneOffSynchronizer.DoTreasureRoomRewards` (`OneOffSynchronizer.cs:79–123`) &
    `SpoilsMap.OnQuestComplete` (`SpoilsMap.cs:150–156`). -/
private def openTreasureChestRoom (env : EffectEnv) (s : Expedition) : Except String Expedition := do
  let p ← s.standardRoomPlayer env .treasure
  unless !s.openedTreasureChest do throw "treasure chest already opened"
  if !shouldGenerateTreasure env.runRelic p then
    return { s with openedTreasureChest := true }
  if s.isBlitz then
    return { s with openedTreasureChest := true }
  let streams := s.nav.rngsFor p.playerId
  let some rng := streams.rewards | throw "missing player Rewards RNG"
  let (rawGoldInt, nextRng) := rng.nextIntRange 42 53
  let rawGold := rawGoldInt.toNat
  let baseAmount :=
    if s.nav.runState.ascensionLevel ≥ 3 then
      ((Dec.ofNat rawGold).mul (Dec.ofScaled 75 2)).truncate.toNat
    else rawGold
  let (gained, hp1, maxHp1) := applyRunGoldGain env.runRelic p baseAmount s.currentHp s.maxHp
  let mut nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some nextRng }
  nav := { nav with runState.gold := nav.runState.gold + gained }
  let mut hp := hp1
  let mut maxHp := maxHp1
  let mut owner := p
  if let some pt := nav.actMap.getPoint nav.currentCoord then
    let questsHere := nav.actMap.questsAt pt.coord
    let matching := owner.deck.filter fun (c : CardInstance) =>
      c.spoilsMapQuest.isSome && questsHere.contains c.modelId
    for card in matching do
      if let some q := card.spoilsMapQuest then
        let (extraGold, hp', maxHp') := applyRunGoldGain env.runRelic owner q.goldAmount hp maxHp
        hp := hp'
        maxHp := maxHp'
        nav := { nav with
          runState.gold := nav.runState.gold + extraGold
          completedQuests := nav.completedQuests ++
            [(nav.runState.currentActIndex, nav.runState.totalFloors, owner.playerId, card.modelId)]
          actMap := nav.actMap.removeQuest pt.coord card.modelId }
        owner := { owner with deck := owner.deck.filter (·.instanceId != card.instanceId) }
  return { s with
    nav := { nav with runState.players := [owner] }
    currentHp := hp, maxHp := maxHp
    openedTreasureChest := true }

/-- Execute one declarative `EventEffect` inside an active ordinary/shared event, threading
    the per-event `Rng` and an early-halt flag (`TabletOfTruth.cs:103–108` kill return). -/
private def applyEventEffect (env : EffectEnv) (s : Expedition) (rng : Rng)
    (selected : Option (List CardInstanceId)) :
    EventEffect → Except String (Expedition × Rng × Bool)
  | .gainGold amount => do
      let p ← s.singlePlayer
      let (gained, hp', maxHp') := applyRunGoldGain env.runRelic p amount s.currentHp s.maxHp
      pure ({ s with nav.runState.gold := s.nav.runState.gold + gained, currentHp := hp', maxHp := maxHp' }, rng, false)
  | .gainGoldDec amount => do
      let p ← s.singlePlayer
      let (gained, hp', maxHp') := applyRunGoldGainDec env.runRelic p amount s.currentHp s.maxHp
      pure ({ s with nav.runState.gold := s.nav.runState.gold + gained, currentHp := hp', maxHp := maxHp' }, rng, false)
  | .loseGold amount =>
      pure ({ s with nav.runState.gold := s.nav.runState.gold - amount }, rng, false)
  | .loseAllGold =>
      pure ({ s with nav.runState.gold := 0 }, rng, false)
  | .gainMaxHp amount =>
      let newMax := s.maxHp + amount
      let newHp := if s.currentHp == 0 then 0 else min newMax (s.currentHp + amount)
      pure ({ s with currentHp := newHp, maxHp := newMax }, rng, false)
  | .loseMaxHp amount => do
      let p ← s.singlePlayer
      let acc : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, s.nextInstanceId⟩
      let after ← loseRunMaxHp (some env.behaviorReg) s.nav.runState acc amount
      let base := { s with nav.runState.players := [after.owner], currentHp := after.hp, maxHp := after.maxHp }
      if after.hp == 0 && s.currentHp > 0 then pure ({ base with phase := .terminal .defeat, rewards := [] }, rng, false)
      else pure (base, rng, false)
  | .loseMaxHpOrKill amount => do
      let p ← s.singlePlayer
      let acc : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, s.nextInstanceId⟩
      if amount < s.maxHp then
        let after ← loseRunMaxHp (some env.behaviorReg) s.nav.runState acc amount
        let base := { s with nav.runState.players := [after.owner], currentHp := after.hp, maxHp := after.maxHp }
        if after.hp == 0 && s.currentHp > 0 then pure ({ base with phase := .terminal .defeat, rewards := [] }, rng, false)
        else pure (base, rng, false)
      else
        let after ← loseRunMaxHp (some env.behaviorReg) s.nav.runState acc (s.maxHp - 1)
        if after.hp == 0 && s.currentHp > 0 then
          pure ({ s with nav.runState.players := [after.owner], currentHp := 0, maxHp := after.maxHp
                         phase := .terminal .defeat, rewards := [] }, rng, true)
        else if after.hp > 0 then
          let (owner', hp', maxHp') ← applyRunDamage (some env.behaviorReg) s.nav.runState after.owner
            after.hp after.maxHp after.hp DamageProps.nonCardHpLoss
          let base := { s with nav.runState.players := [owner'], currentHp := hp', maxHp := maxHp' }
          if hp' == 0 then pure ({ base with phase := .terminal .defeat, rewards := [] }, rng, true)
          else pure (base, rng, true)
        else
          pure ({ s with nav.runState.players := [after.owner], currentHp := after.hp, maxHp := after.maxHp }, rng, true)
  | .heal amount =>
      let newHp := if s.currentHp == 0 then 0 else min s.maxHp (s.currentHp + amount)
      pure ({ s with currentHp := newHp }, rng, false)
  | .mimicRestSiteHeal => do
      let p ← s.singlePlayer
      let healed := restSiteHealWithRelics env.runRelic p s.currentHp s.maxHp
      let bonus := if !p.isActiveForHooks then 0 else p.relics.foldl (fun n r =>
        if r.isMelted then n else n + (env.runRelic r.modelId).afterRestHealMaxHp) 0
      let next ← offerRunRewards env { s with currentHp := healed + bonus, maxHp := s.maxHp + bonus }
        (restSiteHealRewards env.runRelic p)
      pure (next, rng, false)
  | .dealDamage amount props => do
      let p ← s.singlePlayer
      let (owner, hp', maxHp') ← applyRunDamage (some env.behaviorReg) s.nav.runState p s.currentHp s.maxHp amount props
      let base := { s with nav.runState.players := [owner], currentHp := hp', maxHp := maxHp' }
      if hp' == 0 && s.currentHp > 0 then pure ({ base with phase := .terminal .defeat, rewards := [] }, rng, false)
      else pure (base, rng, false)
  | .addCard entry => do
      let p ← s.singlePlayer
      let id := freshDeckId p.deck s.nextInstanceId
      let some card := pickupCardFactory env entry p.playerId id | throw s!"unknown event card: {entry}"
      let state : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, id⟩
      let res ← state.add env.runRelic env.upgradeSpec card
      let (players', map') := attachSpoilsMapToActMap [res.owner] s.nav.actMap s.nav.runState.currentActIndex
      pure ({ s with
        nav.runState.players := players', nav.runState.gold := res.gold, nav.actMap := map'
        currentHp := res.hp, maxHp := res.maxHp, nextInstanceId := res.nextId }, rng, false)
  | .addRandomCard entries => do
      let (picked?, rng') := rng.nextItem entries
      let some entry := picked? | throw "empty event card pool"
      let p ← s.singlePlayer
      let id := freshDeckId p.deck s.nextInstanceId
      let some card := pickupCardFactory env entry p.playerId id | throw s!"unknown event card: {entry}"
      let state : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, id⟩
      let res ← state.add env.runRelic env.upgradeSpec card
      let (players', map') := attachSpoilsMapToActMap [res.owner] s.nav.actMap s.nav.runState.currentActIndex
      pure ({ s with
        nav.runState.players := players', nav.runState.gold := res.gold, nav.actMap := map'
        currentHp := res.hp, maxHp := res.maxHp, nextInstanceId := res.nextId }, rng', false)
  | .addGeneratedRewardCard kind => do
      let p ← s.singlePlayer
      let streams := s.nav.rngsFor p.playerId
      let some rewRng := streams.rewards | throw "missing player Rewards RNG"
      let some pool := s.standardRewardPools | throw "missing standard reward pools for event card"
      let (rolled, nextRew) ← match kind with
        | .colorlessDefaultOdds => do
            let (cards, _, next) ← rollStandardCombatCardsCount env.upgradeSpec pool.colorlessCards
              s.nav.runState.currentActIndex .regularEncounter s.nav.rarityOdds rewRng 1 true
            pure (cards, next)
        | .classRareUniformNoUpgrade =>
            rollUniformCards pool.cards .rare 1 rewRng
        | .classPowerDefaultOdds => do
            let filtered ← pool.cards.filterM fun cand => do
              let some prefab := cand.template.orElse (fun _ => env.cardFactory cand.modelId.entry p.playerId 0)
                | throw s!"unknown reward card: {cand.modelId.entry}"
              return prefab.cardType == .power
            let (cards, _, next) ← rollStandardCombatCardsCount env.upgradeSpec filtered
              s.nav.runState.currentActIndex .regularEncounter s.nav.rarityOdds rewRng 1 true
            pure (cards, next)
        | .classZeroCostDefaultOdds => do
            let filtered ← pool.cards.filterM fun cand => do
              let some prefab := cand.template.orElse (fun _ => env.cardFactory cand.modelId.entry p.playerId 0)
                | throw s!"unknown reward card: {cand.modelId.entry}"
              return prefab.energyCost.canonical == 0 && !prefab.energyCost.costsX
            let (cards, _, next) ← rollStandardCombatCardsCount env.upgradeSpec filtered
              s.nav.runState.currentActIndex .regularEncounter s.nav.rarityOdds rewRng 1 true
            pure (cards, next)
      let cards ← rolled.mapM fun c => materializeOfferedCard env p.playerId "event" c.candidate c.upgraded
      let result ← modifyRunCards env.runRelic env.upgradeSpec p (.reward false false false false) cards (some nextRew)
      let some finalRew := result.rewardsRng | throw "lost player Rewards RNG"
      let nav1 := s.nav.setPlayerRngs p.playerId { streams with rewards := some finalRew }
      let owner1 := { p with relics := result.relics }
      let base1 := { s with nav := { nav1 with runState.players := [owner1] } }
      let added ← addPickupCards env base1 result.cards
      pure (added, rng, false)
  | .addMadScience cardType rider => do
      let p ← s.singlePlayer
      let id := freshDeckId p.deck s.nextInstanceId
      let some rawCard := pickupCardFactory env "MAD_SCIENCE" p.playerId id | throw "unknown card: MAD_SCIENCE"
      let configured : CardInstance :=
        { rawCard with
          cardType
          targetType := if cardType == .attack then .anyEnemy else .self
          gainsBlock := cardType == .skill
          internalData := rawCard.internalData.set InternalKey.madScienceRider (.str rider) }
      let state : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, id⟩
      let res ← state.add env.runRelic env.upgradeSpec configured
      let (players', map') := attachSpoilsMapToActMap [res.owner] s.nav.actMap s.nav.runState.currentActIndex
      pure ({ s with
        nav.runState.players := players', nav.runState.gold := res.gold, nav.actMap := map'
        currentHp := res.hp, maxHp := res.maxHp, nextInstanceId := res.nextId }, rng, false)
  | .addRandomCurse => do
      let p ← s.singlePlayer
      let streams := s.nav.rngsFor p.playerId
      let some ncg := streams.nonCombatGeneration | throw "missing player NonCombatGeneration RNG"
      let (picked?, ncg') := ncg.nextItem env.curseModifierPool
      let some entry := picked? | throw "empty curse modifier pool"
      let id := freshDeckId p.deck s.nextInstanceId
      let some card := pickupCardFactory env entry p.playerId id | throw s!"unknown curse card: {entry}"
      let state : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, id⟩
      let res ← state.add env.runRelic env.upgradeSpec card
      let (players', map') := attachSpoilsMapToActMap [res.owner] s.nav.actMap s.nav.runState.currentActIndex
      let nav1 := s.nav.setPlayerRngs p.playerId { streams with nonCombatGeneration := some ncg' }
      pure ({ s with
        nav := { nav1 with runState.players := players', runState.gold := res.gold, actMap := map' }
        currentHp := res.hp, maxHp := res.maxHp, nextInstanceId := res.nextId }, rng, false)
  | .removeChosenCards count => do
      let p ← s.singlePlayer
      let deck ← removeSelectedCards p.deck count selected
      pure ({ s with nav.runState.players := [{ p with deck }] }, rng, false)
  | .removeChosenCardsMatching tag basicOnly count => do
      let p ← s.singlePlayer
      let deck ← removeSelectedCardsMatching tag basicOnly count p.deck selected
      pure ({ s with nav.runState.players := [{ p with deck }] }, rng, false)
  | .removeCardByInstanceId cid => do
      let p ← s.singlePlayer
      let deck := p.deck.filter (·.instanceId != cid)
      pure ({ s with nav.runState.players := [{ p with deck }] }, rng, false)
  | .upgradeChosenCards count => do
      let p ← s.singlePlayer
      let eligible := p.deck.filter (Command.canOfferCardUpgradeWith env.upgradeSpec)
      let ids ← selectDeckInstances (eligible.map (·.instanceId)) count selected
      let deck ← upgradeDeckInstances env.upgradeSpec p.deck ids
      pure ({ s with nav.runState.players := [{ p with deck }] }, rng, false)
  | .upgradeRandomDeckCard upgradeAll => do
      let p ← s.singlePlayer
      let eligible := p.deck.filter (Command.canOfferCardUpgradeWith env.upgradeSpec)
      if upgradeAll then
        let deck ← upgradeDeckInstances env.upgradeSpec p.deck (eligible.map (·.instanceId))
        pure ({ s with nav.runState.players := [{ p with deck }] }, rng, false)
      else if eligible.isEmpty then
        pure (s, rng, false)
      else
        let (picked?, rng') := rng.nextItem eligible
        let deck ← match picked? with
          | none => pure p.deck
          | some card => upgradeDeckInstances env.upgradeSpec p.deck [card.instanceId]
        pure ({ s with nav.runState.players := [{ p with deck }] }, rng', false)
  | .upgradeRandomDeckCardsStable count => do
      let p ← s.singlePlayer
      let eligible := (p.deck.filter (Command.canOfferCardUpgradeWith env.upgradeSpec)).mergeSort
        Command.stableCombatCardOrder
      let (shuffled, rng') := Rng.unstableShuffle eligible rng
      let ids := (shuffled.take count).map (·.instanceId)
      let deck ← upgradeDeckInstances env.upgradeSpec p.deck ids
      pure ({ s with nav.runState.players := [{ p with deck }] }, rng', false)
  | .upgradeRandomDeckCardsDistinct count => do
      let p ← s.singlePlayer
      let mut eligible := p.deck.filter (Command.canOfferCardUpgradeWith env.upgradeSpec)
      let mut curRng := rng
      let mut pickedIds : List CardInstanceId := []
      for _ in [:count] do
        if eligible.isEmpty then break
        let (picked?, nextRng) := curRng.nextItem eligible
        curRng := nextRng
        if let some card := picked? then
          pickedIds := pickedIds ++ [card.instanceId]
          eligible := eligible.filter (·.instanceId != card.instanceId)
      let deck ← upgradeDeckInstances env.upgradeSpec p.deck pickedIds
      pure ({ s with nav.runState.players := [{ p with deck }] }, curRng, false)
  | .downgradeRandomDeckCards count => do
      let p ← s.singlePlayer
      let mut upgraded := p.deck.filter (·.upgradeLevel > 0)
      let mut curRng := rng
      let mut pickedIds : List CardInstanceId := []
      for _ in [:count] do
        if upgraded.isEmpty then break
        let (picked?, nextRng) := curRng.nextItem upgraded
        curRng := nextRng
        if let some card := picked? then
          pickedIds := pickedIds ++ [card.instanceId]
          upgraded := upgraded.filter (·.instanceId != card.instanceId)
      let deck ← p.deck.mapM fun c =>
        if pickedIds.contains c.instanceId then
          Command.downgradeCardWith (pickupCardFactory env) env.upgradeSpec c
        else pure c
      pure ({ s with nav.runState.players := [{ p with deck }] }, curRng, false)
  | .cloneEntireDeck => do
      let p ← s.singlePlayer
      let orig := p.deck
      let mut cur := s
      for src in orig do
        let pNow ← cur.singlePlayer
        let id := freshDeckId pNow.deck cur.nextInstanceId
        let cloned : CardInstance := { src with instanceId := id, deckVersionId := none }
        let state : DeckAcquisition := ⟨pNow, cur.nav.runState.gold, cur.currentHp, cur.maxHp, id⟩
        let res ← state.add env.runRelic env.upgradeSpec cloned
        let (players', map') := attachSpoilsMapToActMap [res.owner] cur.nav.actMap cur.nav.runState.currentActIndex
        cur := { cur with
          nav.runState.players := players', nav.runState.gold := res.gold, nav.actMap := map'
          currentHp := res.hp, maxHp := res.maxHp, nextInstanceId := res.nextId }
      pure (cur, rng, false)
  | .transformChosenCardsRandom count => do
      let p ← s.singlePlayer
      let state : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, s.nextInstanceId⟩
      let (nav', res, rng') ← transformDeckCardsWithRng env.runRelic env.upgradeSpec (pickupCardFactory env)
        env.transformationPool s.nav state count rng selected
      let (players', map') := attachSpoilsMapToActMap [res.owner] nav'.actMap nav'.runState.currentActIndex
      pure ({ s with
        nav := { nav' with runState.players := players', runState.gold := res.gold, actMap := map' }
        currentHp := res.hp, maxHp := res.maxHp, nextInstanceId := res.nextId }, rng', false)
  | .transformChosenBasicTo entry => do
      let p ← s.singlePlayer
      let state : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, s.nextInstanceId⟩
      let (nav', res) ← transformDeckCardToFresh env.runRelic env.upgradeSpec (pickupCardFactory env)
        s.nav state entry selected
      let (players', map') := attachSpoilsMapToActMap [res.owner] nav'.actMap nav'.runState.currentActIndex
      pure ({ s with
        nav := { nav' with runState.players := players', runState.gold := res.gold, actMap := map' }
        currentHp := res.hp, maxHp := res.maxHp, nextInstanceId := res.nextId }, rng, false)
  | .enchantChosenCards kind amount count => do
      let p ← s.singlePlayer
      let deck ← enchantSelectedDeckCards kind amount count p.deck selected
      pure ({ s with nav.runState.players := [{ p with deck }] }, rng, false)
  | .enchantChosenCardsFiltered kind amount count cardType => do
      let p ← s.singlePlayer
      let deck ← enchantSelectedDeckCardsFiltered kind amount count cardType p.deck selected
      pure ({ s with nav.runState.players := [{ p with deck }] }, rng, false)
  | .obtainRelic mid => do
      let p ← s.singlePlayer
      pure (← applyRelicPickupWithCustomRewards env s p.playerId mid selected, rng, false)
  | .obtainRelicWithData mid initialData => do
      let p ← s.singlePlayer
      pure (← applyRelicPickupWithCustomRewards env s p.playerId mid selected none false initialData, rng, false)
  | .obtainRandomRelic entries => do
      let (picked?, rng') := rng.nextItem entries
      let some entry := picked? | throw "empty event relic pool"
      let p ← s.singlePlayer
      pure (← applyRelicPickupWithCustomRewards env s p.playerId (ModelId.mkRelic entry) selected, rng', false)
  | .pullAndObtainRelic => do
      let p ← s.singlePlayer
      let (mid, shared1, personal1, rng') := pullRewardRelic s.nav.grabBag s.personalRelicBag rng
      let sMid := { s with nav.grabBag := shared1, personalRelicBag := personal1 }
      pure (← applyRelicPickupWithCustomRewards env sMid p.playerId mid selected, rng', false)
  | .pullAndObtainShopRelic rarity => do
      let p ← s.singlePlayer
      let (mid, shared1, personal1) := pullRelicOfRarityMatching s.nav.grabBag s.personalRelicBag rarity
        env.isRelicAllowedInShops
      let sMid := { s with nav.grabBag := shared1, personalRelicBag := personal1 }
      pure (← applyRelicPickupWithCustomRewards env sMid p.playerId mid selected, rng, false)
  | .removeRelicAt idx => do
      let p ← s.singlePlayer
      unless idx < p.relics.length do throw "event relic removal index out of range"
      pure ({ s with nav.runState.players := [{ p with relics := p.relics.eraseIdx idx }] }, rng, false)
  | .discardPotionAt slot => do
      let p ← s.singlePlayer
      let some (some _) := p.potions[slot]? | throw "empty event potion slot"
      pure ({ s with nav.runState.players := [{ p with potions := p.potions.set slot none }] }, rng, false)
  | .offerRewards specs => do
      pure (← offerRunRewards env s specs, rng, false)
  | .offerUniformPotion => do
      let p ← s.singlePlayer
      let streams := s.nav.rngsFor p.playerId
      let some rewRng := streams.rewards | throw "missing player Rewards RNG"
      let some pool := s.standardRewardPools | throw "missing standard reward pools for event potion"
      unless validOrderedPotionPool pool.potions do throw "invalid ordered potion reward pool"
      match rewRng.nextItem pool.potions with
      | (none, nextRng) =>
          pure ({ s with nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some nextRng } }, rng, false)
      | (some candidate, nextRng) =>
          let nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some nextRng }
          pure (showCustomRewards { s with nav } [.independent (.potion candidate.modelId)], rng, false)
  | .offerSpecificPotion entry count => do
      let offers := List.replicate count (ExpeditionReward.independent (.potion (ModelId.mkPotion entry)))
      pure (if offers.isEmpty then s else showCustomRewards s offers, rng, false)
  | .offerPotionOfRarity rarity => do
      let p ← s.singlePlayer
      let streams := s.nav.rngsFor p.playerId
      let some rewRng := streams.rewards | throw "missing player Rewards RNG"
      let matching := (env.outOfCombatPotionPool p).filter (·.2 == rarity)
      match rewRng.nextItem matching with
      | (none, nextRng) =>
          pure ({ s with nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some nextRng } }, rng, false)
      | (some (entry, _), nextRng) =>
          let nav := s.nav.setPlayerRngs p.playerId { streams with rewards := some nextRng }
          pure (showCustomRewards { s with nav } [.independent (.potion (ModelId.mkPotion entry))], rng, false)
  | .offerEventRngRelic => do
      let (mid, shared1, personal1, rng') := pullRewardRelic s.nav.grabBag s.personalRelicBag rng
      let sMid := { s with nav.grabBag := shared1, personalRelicBag := personal1 }
      pure (showCustomRewards sMid [.independent (.relic mid)], rng', false)
  | .chooseGeneratedCardsGrid kind generatedCount pickCount => do
      let p ← s.singlePlayer
      let streams := s.nav.rngsFor p.playerId
      let some rewRng := streams.rewards | throw "missing player Rewards RNG"
      let some pool := s.standardRewardPools | throw "missing standard reward pools for event card grid"
      let (rolled, nextRew) ← match kind with
        | .classDefaultOdds => do
            let (cards, _, next) ← rollStandardCombatCardsCount env.upgradeSpec pool.cards
              s.nav.runState.currentActIndex .regularEncounter s.nav.rarityOdds rewRng generatedCount true
            pure (cards, next)
        | .classCommonUniform =>
            rollUniformCards pool.cards .common generatedCount rewRng
      let cards ← rolled.mapM fun c => materializeOfferedCard env p.playerId "event" c.candidate c.upgraded
      let result ← modifyRunCards env.runRelic env.upgradeSpec p (.reward false false false false) cards (some nextRew)
      let some finalRew := result.rewardsRng | throw "lost player Rewards RNG"
      let nav1 := s.nav.setPlayerRngs p.playerId { streams with rewards := some finalRew }
      let owner1 := { p with relics := result.relics }
      pure ({ s with
        nav := { nav1 with runState.players := [owner1] }
        phase := .eventCardGrid result.cards pickCount s.phase }, rng, false)
  | .startCrystalSphere divinationCount => do
      let evId := match s.phase with
        | .event (.active id ..) => id
        | _ => "CRYSTAL_SPHERE"
      let game := CrystalSphereState.init rng divinationCount
      pure ({ s with phase := .crystalSphere game evId }, game.rng, false)
  | .addWongoPoints points => do
      let oldPts := s.nav.runState.wongoPoints
      let rem := oldPts % 2000
      let nextPts := oldPts + points
      let base := { s with nav.runState.wongoPoints := nextPts, nav.runState.earnedWongoPoints := points }
      if rem + points ≥ 2000 then
        let p ← base.singlePlayer
        let obtained ← applyRelicPickupWithCustomRewards env base p.playerId
          (ModelId.mkRelic "WONGO_CUSTOMER_APPRECIATION_BADGE") none
        pure (obtained, rng, false)
      else
        pure (base, rng, false)
  | .abandonRun =>
      pure ({ s with phase := .terminal .abandoned, combat := none, rewards := [], pendingCard := none }, rng, true)
  | .completeAndRemoveDeckCards mid firstOnly => do
      let p ← s.singlePlayer
      let act := s.nav.runState.currentActIndex
      let floor := s.nav.runState.totalFloors
      if firstOnly then
        match p.deck.findIdx? (·.modelId == mid) with
        | none => pure (s, rng, false)
        | some idx =>
            let deck' := p.deck.eraseIdx idx
            pure ({ s with
              nav.runState.players := [{ p with deck := deck' }]
              nav.completedQuests := s.nav.completedQuests ++ [(act, floor, p.playerId, mid)] }, rng, false)
      else
        let matching := p.deck.filter (·.modelId == mid)
        let deck' := p.deck.filter (·.modelId != mid)
        let records := matching.map fun _ => (act, floor, p.playerId, mid)
        pure ({ s with
          nav.runState.players := [{ p with deck := deck' }]
          nav.completedQuests := s.nav.completedQuests ++ records }, rng, false)
  | .setExtraFlag flag =>
      pure ({ s with nav.runState := s.nav.runState.setExtraFlag flag }, rng, false)

private def settleResumedEventCombat (env : EffectEnv) (s : Expedition) : Except String Expedition := do
  match s.phase with
  | .event (.resumingCombat evId page evRng escaped) =>
      let extraRewards := s.rewards
      let parentRest := match s.parentRooms with | .event :: rest => rest | rest => rest
      let base := { s.setRoom .event with
        phase := .event (.active evId page evRng InternalData.empty)
        rewards := [], encounter := none, parentRooms := parentRest }
      if escaped then
        return { base with phase := .event (.settled evId), rewards := [] }
      let some spec := env.eventSpec evId | throw s!"unknown event: {evId}"
      let mut cur := base
      let mut curRng := evRng
      for eff in spec.onCombatResume page escaped do
        let (next, nextRng, _) ← applyEventEffect env cur curRng none eff
        cur := next
        curRng := nextRng
      let combined := cur.rewards ++ extraRewards
      if !combined.isEmpty then
        pure { cur with phase := .rewards, rewards := displayOrder combined, resumeEvent := some (.settled evId) }
      else
        pure { cur with phase := .event (.settled evId) }
  | _ => pure s

private def completeCrystalSphere (env : EffectEnv) (s : Expedition) (game : CrystalSphereState)
    (eventId : String) : Except String Expedition := do
  let p ← s.singlePlayer
  let mut curRng := game.rng
  let mut sharedBag := s.nav.grabBag
  let mut personalBag := s.personalRelicBag
  let mut curOwner := p
  let mut offers : List ExpeditionReward := []
  for kind in game.revealedOrder do
    match kind with
    | .curse => pure ()
    | .gold isBig =>
        offers := offers ++ [.independent (.gold (CrystalSphereItemKind.goldAmount isBig))]
    | .relic =>
        let (mid, shared1, personal1, nextRng) := pullRewardRelic sharedBag personalBag curRng
        sharedBag := shared1
        personalBag := personal1
        curRng := nextRng
        offers := offers ++ [.independent (.relic mid)]
    | .potion rarity =>
        let matching := (env.outOfCombatPotionPool curOwner).filter (·.2 == rarity)
        let (picked?, nextRng) := curRng.nextItem matching
        curRng := nextRng
        if let some (entry, _) := picked? then
          offers := offers ++ [.independent (.potion (ModelId.mkPotion entry))]
    | .cardReward rarity =>
        let some pool := s.standardRewardPools | throw "missing standard reward pools for crystal sphere"
        let (rolled, nextRng) ← rollUniformCards pool.cards rarity 3 curRng
        let (offer, relics, after) ← finishCardOffer env curOwner rolled false nextRng
        curOwner := { curOwner with relics }
        curRng := after
        offers := offers ++ [cardReward (canReroll env curOwner) (.uniform rarity) offer]
  let updated := { s with
    nav.grabBag := sharedBag, personalRelicBag := personalBag
    nav.runState.players := [curOwner] }
  if offers.isEmpty then
    pure { updated with phase := .event (.settled eventId) }
  else
    pure { updated with
      phase := .rewards, rewards := displayOrder offers
      resumeEvent := some (.settled eventId) }

private def enterEventRoom (env : EffectEnv) (s : Expedition) (eventId : String) : Except String Expedition := do
  let _ ← s.standardRoomPlayer env .event
  let some spec := env.eventSpec eventId | throw s!"unknown event: {eventId}"
  let forced := ActRoomSet.isForcedEventForAct s.eventContext.players s.nav.runState.currentActIndex (ModelId.mkEvent spec.id)
  let hasRelics := (s.personalRelicBag.getD s.nav.grabBag).hasAvailableRelics
  let allowed := spec.isAllowed s.eventContext s.currentHp s.maxHp hasRelics &&
    spec.isAllowedWithEnv env.unlockedClasses env.isRelicTradable s.eventContext s.currentHp s.maxHp hasRelics
  unless allowed || forced do
    throw s!"event is not allowed: {spec.id}"
  let rng0 := ActRoomSet.eventRng s.nav.runState.runSeed spec.isShared s.playerSlot spec.id
  let (vars0, rng1) := match spec.calculateVarsWithEnv with
    | some fn => fn env.unlockedClasses env.isRelicTradable s.eventContext s.currentHp s.maxHp rng0
    | none => spec.calculateVars s.eventContext s.currentHp s.maxHp rng0
  let mut vars := vars0
  let mut curRng := rng1
  let mut sharedBag := s.nav.grabBag
  let mut personalBag := s.personalRelicBag
  for act in spec.initActions do
    match act with
    | .pullRelicsFromFront count keyPrefix =>
        for i in [:count] do
          let (mid, shared1, personal1, nextRng) := pullRewardRelic sharedBag personalBag curRng
          sharedBag := shared1
          personalBag := personal1
          curRng := nextRng
          vars := vars.set s!"{keyPrefix}{i}" (.str mid.entry)
    | .pullShopRelicOfRarity rarity key =>
        let (mid, shared1, personal1) := pullRelicOfRarityMatching sharedBag personalBag rarity
          env.isRelicAllowedInShops
        sharedBag := shared1
        personalBag := personal1
        vars := vars.set key (.str mid.entry)
  pure { s with
    nav.grabBag := sharedBag, personalRelicBag := personalBag
    nav.runState := s.nav.runState.addVisitedEvent (ModelId.mkEvent spec.id)
    phase := .event (.active spec.id "INITIAL" curRng vars) }

private def launchEventCombat (env : EffectEnv) (s : Expedition) (spec : EventSpec)
    (page : String) (rng : Rng) (vars : InternalData) (launch : EventCombatLaunch) : Except String Expedition := do
  unless spec.isShared do throw s!"cannot enter combat in non-shared event: {spec.id}"
  let p ← s.singlePlayer
  let members := launch.members.map fun m => EncounterMember.mk m.entry m.minHp m.maxHp
  let rs := s.nav.runState
  let act ← if h : rs.currentActIndex < 3 then pure (⟨rs.currentActIndex, h⟩ : Fin 3) else throw "invalid combat act"
  let (rawEnemies, niche') ← match s.eventEnemies with
    | some enemies => pure (enemies, rs.rngSet.niche)
    | none =>
      prepareEncounterEnemies env members rs.rngSet.niche 200 launch.openingMove launch.slotName
        (CombatState.enemyScale (1 + s.companions.length) act .monster)
  let enemies := List.zipWith (fun (e : Creature) (m : EventCombatMember) =>
    if s.eventEnemies.isNone && m.startingHpReduction > 0 then { e with currentHp := max 1 (e.currentHp - m.startingHpReduction) }
    else e) rawEnemies launch.members
  let mut nextId := freshDeckId p.deck s.nextInstanceId
  let mut specialRewards : List ExpeditionReward := []
  for entry in launch.extraSpecialCards do
    let some card := pickupCardFactory env entry p.playerId nextId | throw s!"unknown event reward card: {entry}"
    nextId := nextId + 1
    specialRewards := specialRewards ++ [.independent (.cards [card] true true)]
  let resumeEv := if launch.shouldResume then
    some (EventRoomPhase.active spec.id (launch.resumePage.getD page) rng vars)
  else none
  let parentRooms := if launch.shouldResume then .event :: s.parentRooms else s.parentRooms
  let preCombat : Expedition :=
    { s.setRoom .monster with
      phase := .room
      nav.runState.rngSet.niche := niche'
      nextInstanceId := nextId
      parentRooms
      resumeEvent := resumeEv }
  if s.partyControlled then
    return { preCombat with
      encounter := some launch.encounterId, eventEnemies := some enemies,
      extraRewards := specialRewards, extraRewardSpecs := launch.extraRunRewards,
      shouldGiveRewards := launch.shouldGiveRewards, fixedGoldReward := launch.fixedGoldReward }
  let started ← startEncounter env preCombat
    { id := launch.encounterId, enemies, extraRewards := specialRewards
    , extraRewardSpecs := launch.extraRunRewards
    , shouldGiveRewards := launch.shouldGiveRewards
    , fixedGoldReward := launch.fixedGoldReward
    , resumeParent := false }
  settleResumedEventCombat env started

private def chooseEventOptionStep (env : EffectEnv) (s : Expedition) (eventId page : String)
    (rng : Rng) (vars : InternalData) (slot : Nat) (selected : Option (List CardInstanceId)) :
    Except String Expedition := do
  let some spec := env.eventSpec eventId | throw s!"unknown event: {eventId}"
  let opts := spec.options page s.eventContext s.currentHp s.maxHp vars
  let some opt := opts[slot]? | throw "event option index out of range"
  unless !opt.isLocked do throw s!"event option is locked: {opt.optionId}"
  let mut cur := s
  let mut curRng := rng
  let mut halted := false
  for eff in opt.effects do
    if !halted then
      let (next, nextRng, stop) ← applyEventEffect env cur curRng selected eff
      cur := next
      curRng := nextRng
      halted := stop
      if cur.phase == .terminal .defeat || cur.phase == .terminal .abandoned then return cur
  let (nextVars, nextRng) := opt.postVars cur.eventContext cur.currentHp cur.maxHp vars curRng
  if let some mkLaunch := opt.enterCombat then
    return ← launchEventCombat env cur spec page nextRng nextVars (mkLaunch cur.nav.runState)
  let nextPhase : EventRoomPhase := match opt.nextPage cur.nav.runState with
    | some nextPage => .active eventId nextPage nextRng nextVars
    | none => .settled eventId
  if cur.phase == .rewards then
    pure { cur with resumeEvent := some nextPhase }
  else if match cur.phase with | .event _ => true | _ => false then
    pure { cur with phase := .event nextPhase }
  else
    -- Suspended relic choice/bundle/grid opened during event option: redirect its resume target.
    match cur.phase with
    | .relicCardChoice cards extra _ => pure { cur with phase := .relicCardChoice cards extra (.event nextPhase) }
    | .relicBundleChoice bundles _ => pure { cur with phase := .relicBundleChoice bundles (.event nextPhase) }
    | .relicCardGrid cards _ => pure { cur with phase := .relicCardGrid cards (.event nextPhase) }
    | .eventCardGrid cards pickCount _ => pure { cur with phase := .eventCardGrid cards pickCount (.event nextPhase) }
    | _ => pure cur

/-- The sole transition entry point. An error carries no successor state. -/
def step (env : EffectEnv) (s : Expedition) (action : ExpeditionAction) : Except String Expedition := do
  match s.phase, action with
  | .terminal _, _ => throw "expedition already ended"
  | _, .abandon => pure { s with phase := .terminal .abandoned, combat := none, rewards := [], pendingCard := none }
  | .map, .enterPoint coord room => enterPoint env s coord room
  | .ancient (.choosing _ offers supported payload), .chooseAncientRelic slot selected =>
      let some mid := offers[slot]? | throw "ancient relic slot out of range"
      unless supported.contains mid do throw s!"unsupported ancient relic effect: {mid.entry}"
      let p ← s.singlePlayer
      applyRelicPickupWithCustomRewards env { s with phase := .ancient .settled } p.playerId mid selected payload
  | .ancient .settled, .leaveRoom => pure s.resolved
  | .event (.active eventId page rng vars), .chooseEventOption slot selected =>
      chooseEventOptionStep env s eventId page rng vars slot selected
  | .event (.settled _), .leaveRoom => pure s.resolved
  | .crystalSphere game eventId, .crystalSphereSetTool tool =>
      pure { s with phase := .crystalSphere { game with tool } eventId }
  | .crystalSphere game eventId, .crystalSphereClick x y => do
      let (game', newCurses) ← game.clickCell x y
      let mut cur := { s with phase := .crystalSphere game' eventId }
      for _ in [:newCurses] do
        let (next, _, _) ← applyEventEffect env cur game'.rng none (.addCard "DOUBT")
        cur := next
      if game'.isFinished then
        completeCrystalSphere env cur game' eventId
      else
        pure cur
  | .relicCardChoice cards extra resume, .chooseRelicCard slot =>
      settlePickupChoice env { s with phase := resume } cards extra slot
  | .relicBundleChoice bundles resume, .chooseRelicBundle slot =>
      let some bundle := bundles[slot]? | throw "relic bundle slot out of range"
      addBundleCards env { s with phase := resume } bundle
  | .relicCardGrid cards resume, .chooseRelicCards slots =>
      unless slots.eraseDups.length == slots.length do throw "duplicate grid selection"
      let picked ← slots.mapM fun i => cards[i]?.elim (.error "grid slot out of range") .ok
      addBundleCards env { s with phase := resume } picked
  | .eventCardGrid cards pickCount resume, .chooseRelicCards slots =>
      unless slots.length == min pickCount cards.length do throw "invalid event card grid selection count"
      unless slots.eraseDups.length == slots.length do throw "duplicate grid selection"
      let picked ← slots.mapM fun i => cards[i]?.elim (.error "grid slot out of range") .ok
      addBundleCards env { s with phase := resume } picked
  | .room, .enterSubroom room =>
      unless s.nav.runState.currentRoom == .event && isCombatRoom room do throw "invalid combat subroom"
      pure { s.setRoom room with parentRooms := s.nav.runState.currentRoom :: s.parentRooms }
  | .room, .obtainRelic modelId selected =>
      if isCombatRoom s.nav.runState.currentRoom then throw "cannot obtain a room relic in combat"
      let p ← s.singlePlayer
      if s.nav.runState.currentRoom == .treasure && !shouldGenerateTreasure env.runRelic p then
        throw "treasure suppressed by run relic"
      applyRelicPickupWithCustomRewards env s p.playerId modelId selected
  | .room, .stockMerchant cards =>
      let p ← s.standardRoomPlayer env .shop
      unless s.merchantStock.isNone do throw "merchant stock already opened"
      if let some spec := s.nativeCharacterPools then
        throw s!"native {spec.label} shop requires its original candidate pools"
      let modified ← modifyRunCards env.runRelic env.upgradeSpec p .merchant (cards.map (·.card))
      let offers := List.zipWith (fun (o : MerchantCardOffer) c => some { o with card := c }) cards modified.cards
      openShop env { s with merchantStock := some { cards := offers } }
  | .room, .stockNativeMerchant pools =>
      if let some spec := s.nativeCharacterPools then
        throw s!"native {spec.label} shop requires its original candidate pools"
      openShop env (← s.stockNative env pools)
  | .room, .stockCharacterMerchant => do
      let some spec := s.nativeCharacterPools | throw "missing initialized native character pools"
      openShop env (← s.stockNative env (spec.merchantPoolsForFloor s.nav.runState.totalFloors))
  | .room, .buyMerchantCard slot => purchaseCard env s slot false
  | .room, .buyMerchantPotion slot => purchasePotion env s slot false
  | .room, .buyMerchantRelic slot selected => purchaseRelic env s slot false selected
  | .merchantRelicSelection expected, .buyMerchantRelic slot selected =>
      unless slot == expected do throw "wrong automatic relic slot"
      let next ← purchaseRelic env { s with phase := .room } slot true selected
      continueShop env next (slot + 1)
  | .merchantRemoval, .removeMerchantCard cid => purchaseRemoval env { s with phase := .room } cid true
  | .room, .removeMerchantCard cid => purchaseRemoval env s cid false
  | .room, .restHeal => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .heal then throw "rest site option already used"
      let healed := restSiteHealWithRelics env.runRelic p s.currentHp s.maxHp
      -- `AfterRestSiteHeal` runs after the percentage heal on the old maximum.
      let bonus := if !p.isActiveForHooks then 0 else p.relics.foldl (fun n r =>
        if r.isMelted then n else n + (env.runRelic r.modelId).afterRestHealMaxHp) 0
      let s := { s with currentHp := healed + bonus, maxHp := s.maxHp + bonus }
      let disableRemaining := shouldDisableRemainingRestSiteOptions env.runRelic p
      let usedOpts := s.usedRestOptions ++ [.heal]
      offerRunRewards env { s with usedRestSite := disableRemaining, usedRestOptions := usedOpts }
        (restSiteHealRewards env.runRelic p)
  | .room, .restSmith cid => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .smith then throw "rest site option already used"
      let upgraded ← smithRestSiteCard env.upgradeSpec p cid
      pure { s with
        nav.runState.players := [upgraded]
        usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic upgraded
        usedRestOptions := s.usedRestOptions ++ [.smith] }
  | .room, .restLift => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .lift then throw "rest site option already used"
      unless (availableRestSiteOptions env.runRelic p).contains .lift do
        throw "rest site lift option is not available"
      let lifted ← liftRestSiteRelic env.runRelic p
      pure { s with
        nav.runState.players := [lifted]
        usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic lifted
        usedRestOptions := s.usedRestOptions ++ [.lift] }
  | .room, .restDig selected => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .dig then throw "rest site option already used"
      unless (availableRestSiteOptions env.runRelic p).contains .dig do
        throw "rest site dig option is not available"
      let rngs := s.nav.rngsFor p.playerId
      let some stream := rngs.rewards | throw "missing player Rewards RNG"
      let (mid, shared1, personal1, nextRewards) := pullRewardRelic s.nav.grabBag s.personalRelicBag stream
      let nav1 := ({ s.nav with grabBag := shared1 }).setPlayerRngs p.playerId { rngs with rewards := some nextRewards }
      let sMid : Expedition :=
        { s with
          nav := nav1
          personalRelicBag := personal1
          usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic p
          usedRestOptions := s.usedRestOptions ++ [.dig] }
      applyRelicPickupWithCustomRewards env sMid p.playerId mid selected
  | .room, .restCook cids => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .cook then throw "rest site option already used"
      unless (availableRestSiteOptions env.runRelic p).contains .cook do
        throw "rest site cook option is not available"
      unless cids.length == 2 && cids.eraseDups.length == 2 do
        throw "cook requires two distinct cards"
      let removableIds := p.deck.filterMap fun c => if c.isRemovable then some c.instanceId else none
      unless cids.all removableIds.contains do throw "invalid card for rest site cook"
      let deck := p.deck.filter (fun c => !cids.contains c.instanceId)
      let newMax := min Creature.statCap (s.maxHp + 5)
      let newHp := if s.currentHp == 0 then 0 else min newMax (s.currentHp + (newMax - s.maxHp))
      let owner := { p with deck }
      pure { s with
        currentHp := newHp, maxHp := newMax
        nav.runState.players := [owner]
        usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic owner
        usedRestOptions := s.usedRestOptions ++ [.cook] }
  | .room, .restClone => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .clone then throw "rest site option already used"
      unless (availableRestSiteOptions env.runRelic p).contains .clone do
        throw "rest site clone option is not available"
      let targets := p.deck.filter fun c => c.enchantment.any (·.modelId == DeckEnchantment.clone.modelId)
      let cloned ← addBundleCards env s targets
      let owner ← cloned.singlePlayer
      pure { cloned with
        usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic owner
        usedRestOptions := s.usedRestOptions ++ [.clone] }
  | .room, .restKindle => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .kindle then throw "rest site option already used"
      unless (availableRestSiteOptions env.runRelic p).contains .kindle do
        throw "rest site kindle option is not available"
      let kindled ← kindleRestSiteRelic env.runRelic p
      pure { s with
        nav.runState.players := [kindled]
        usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic kindled
        usedRestOptions := s.usedRestOptions ++ [.kindle] }
  | .room, .restEvolve => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .evolve then throw "rest site option already used"
      unless (availableRestSiteOptions env.runRelic p).contains .evolve do
        throw "rest site evolve option is not available"
      let (nav', hp', maxHp', nextId', nextMid) ← replaceEvolveRelicWithState env.runRelic env.upgradeSpec
        s.nav s.currentHp s.maxHp s.nextInstanceId p.playerId (pickupCardFactory env) env.transformationPool
      let personalAfter := if (env.runRelic nextMid).stackable then s.personalRelicBag
        else s.personalRelicBag.map (·.removeRelic nextMid)
      let owner := (nav'.runState.players.find? (·.playerId == p.playerId)).getD p
      pure { s with
        nav := nav', currentHp := hp', maxHp := maxHp', nextInstanceId := nextId'
        personalRelicBag := personalAfter
        usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic owner
        usedRestOptions := s.usedRestOptions ++ [.evolve] }
  | .room, .restRestore => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .restore then throw "rest site option already used"
      unless (availableRestSiteOptions env.runRelic p).contains .restore do
        throw "rest site restore option is not available"
      let restored ← restoreRestSiteRelic env.runRelic p
      pure { s with
        nav.runState.players := [restored]
        usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic restored
        usedRestOptions := s.usedRestOptions ++ [.restore] }
  | .room, .restHatch => do
      let p ← s.standardRoomPlayer env .restSite
      unless !s.usedRestSite do throw "rest site already used"
      if s.usedRestOptions.contains .hatch then throw "rest site option already used"
      unless (availableRestSiteOptions env.runRelic p).contains .hatch do
        throw "rest site hatch option is not available"
      let some hatchMid := p.deck.findSome? (·.restSiteHatchRelic)
        | throw "rest site hatch option is not available"
      let hatched ← applyRelicPickupWithCustomRewards env s p.playerId hatchMid none
      let owner ← hatched.singlePlayer
      pure { hatched with
        usedRestSite := shouldDisableRemainingRestSiteOptions env.runRelic owner
        usedRestOptions := s.usedRestOptions ++ [.hatch] }
  | .room, .openTreasureChest => openTreasureChestRoom env s
  | .room, .enterEvent eventId => enterEventRoom env s eventId
  | .room, .leaveRoom =>
      if s.nav.runState.currentRoom == .shop && s.merchantStock.isNone &&
          s.nav.runState.players.any (autoShop env) then throw "automatic shop requires inventory"
      if isCombatRoom s.nav.runState.currentRoom then throw "combat room is not settled"
      else pure s.resolved
  | .room, .startEncounter e => do
      settleResumedEventCombat env (← startEncounter env s e)
  | .room, .restoreRewards rewards resume =>
      unless isCombatRoom s.nav.runState.currentRoom && (!resume || !s.parentRooms.isEmpty) do
        throw "invalid restored combat reward boundary"
      pure { s with phase := .rewards, rewards := rewards, resumeParent := resume }
  | .combat, .combatInput input => do
      settleResumedEventCombat env (← combatInput env s input)
  | .rewards, .claimGold i j =>
      let r ← s.rewardAt i
      match ← r.select j with
      | .gold n =>
          let p ← s.singlePlayer
          let (gained, nextHp, nextMaxHp) := applyRunGoldGain env.runRelic p n s.currentHp s.maxHp
          let settled := s.settle i r (.claimed j none)
          pure
            { settled with
              nav.runState.gold := settled.nav.runState.gold + gained
              currentHp := nextHp
              maxHp := nextMaxHp }
      | _ => throw "reward is not gold"
  | .rewards, .rerollCardReward i => rerollCardReward env s i
  | .rewards, .chooseCard i k j =>
      let r ← s.rewardAt i
      let offer ← r.select j
      let p ← s.singlePlayer
      let card ← selectRewardCard env p.playerId offer k
      let state : DeckAcquisition := ⟨p, s.nav.runState.gold, s.currentHp, s.maxHp, freshDeckId p.deck s.nextInstanceId⟩
      let result ← state.add env.runRelic env.upgradeSpec card
      pure
        { s.settle i r (.claimed j (some k)) with
          nav.runState.players := [result.owner]
          nav.runState.gold := result.gold
          currentHp := result.hp
          maxHp := result.maxHp
          nextInstanceId := result.nextId }
  | .rewards, .sacrificeCardReward i j selected =>
      let r ← s.rewardAt i
      match ← r.select j with
      | .cards .. | .rolledCards .. => pure ()
      | _ => throw "reward is not a card reward"
      let p ← s.singlePlayer
      let some idx := p.relics.findIdx? (fun x => p.isActiveForHooks && !x.isMelted &&
          (env.runRelic x.modelId).sacrificeCardsForRelicEvery.isSome)
        | throw "sacrifice alternative unavailable"
      let relic := p.relics[idx]!
      let some every := (env.runRelic relic.modelId).sacrificeCardsForRelicEvery
        | throw "missing sacrifice interval"
      let counter := relic.counter + 1
      let owner := { p with relics := p.relics.set idx { relic with counter } }
      let base := { s.settle i r (.claimed j none) with nav.runState.players := [owner] }
      if counter % Int.ofNat every != 0 then
        unless selected.isNone do throw "unexpected sacrifice pickup selection"
        return base
      let (mid, next) ← drawRelic base p.playerId
      applyRelicPickupWithCustomRewards env next p.playerId mid selected
  | .rewards, .claimPotion i j =>
      let r ← s.rewardAt i
      let .potion mid ← r.select j | throw "reward is not a potion"
      let p ← procureResolvedPotion s env (← s.singlePlayer) mid
      pure { s.settle i r (.claimed j none) with nav.runState.players := [p] }
  | .rewards, .claimRelic i j selected =>
      let r ← s.rewardAt i
      let (mid, wax) ← match ← r.select j with
        | .relic id => pure (id, false)
        | .waxRelic id => pure (id, true)
        | _ => throw "reward is not a relic"
      let p ← s.singlePlayer
      let settled := s.settle i r (.claimed j none)
      applyRelicPickupWithCustomRewards env settled p.playerId mid selected (isWax := wax)
  | .rewards, .claimCardRemoval i cid j =>
      let r ← s.rewardAt i
      match ← r.select j with
      | .cardRemoval =>
          let p ← s.singlePlayer
          let some card := p.deck.find? (·.instanceId == cid) | throw "card to remove is not in deck"
          unless card.isRemovable do throw "card cannot be removed from deck"
          let owner := { p with deck := p.deck.filter (·.instanceId != cid) }
          pure { s.settle i r (.claimed j none) with nav.runState.players := [owner] }
      | _ => throw "reward is not a card removal"
  | .map, .discardPotion slot | .room, .discardPotion slot | .ancient _, .discardPotion slot
  | .event _, .discardPotion slot
  | .rewards, .discardPotion slot | .nextAct, .discardPotion slot | .finalEvent, .discardPotion slot =>
      if let .event (.active evId ..) := s.phase then
        if (env.eventSpec evId).any (·.locksPotions) then
          throw "potions cannot be discarded during this event"
      let p ← s.singlePlayer
      checkPotionInventory s p
      let some (some _) := p.potions[slot]? | throw "empty potion slot"
      pure { s with nav.runState.players := [{ p with potions := p.potions.set slot none }] }
  | .rewards, .skipReward i =>
      if s.requiredRewardCurse.isSome then throw "these rewards must all be claimed"
      let r ← s.rewardAt i
      if r.status == .pending then pure (s.settle i r .skipped) else throw "reward already resolved"
  | .rewards, .leaveRewards =>
      if s.rewards.any (fun r => r.status == .pending) then throw "unresolved combat rewards"
      let s ← match s.requiredRewardCurse with
        | none => pure s
        | some pool => do
            let p ← s.singlePlayer
            grantSampledCards env { s with requiredRewardCurse := none } p.playerId pool 1 []
      if let (outer, curse) :: rest := s.suspendedRewards then
        pure { s with rewards := outer, requiredRewardCurse := curse, suspendedRewards := rest }
      else if s.resumeAncient then
        pure { s with phase := .ancient .settled, resumeAncient := false, rewards := [] }
      else if let some evPhase := s.resumeEvent then
        let parentRest := match s.parentRooms with | .event :: rest => rest | rest => rest
        pure { s.setRoom .event with
          phase := .event evPhase, resumeEvent := none, rewards := [], encounter := none, parentRooms := parentRest }
      else if s.resumeParent then
        match s.parentRooms with
        | room :: rest => do
          let parent := s.resumeParentRoom room rest
          if let some slot := parent.resumeMerchantSlot then
            continueShop env { parent with resumeMerchantSlot := none } slot
          else pure parent
        | [] => throw "missing parent room"
      else pure s.resolved
  | .nextAct, .enterNextAct map =>
      let next := s.nav.runState.currentActIndex + 1
      unless next < s.actCount do throw "last act is complete; enter the final event"
      let (players', map') := attachSpoilsMapToActMap s.nav.runState.players map next
      pure { s with
        phase := .map, nav.actMap := map', nav.currentCoord := map'.startPoint
        nav.visited := [], nav.markedCombats := [], nav.unknownOdds := s.nav.unknownOdds.resetToBase
        nav.runState.currentActIndex := next, nav.runState.players := players' }
  | .nextAct, .enterFinalEvent =>
      unless s.nav.runState.currentActIndex + 1 == s.actCount do throw "not the last act"
      let (playersRev, gFinal, hpFinal, maxFinal) := s.nav.runState.players.foldl (fun (acc, g, hp, mhp) p =>
        let (p', g', hp', mhp') := afterRunRoomEnteredFull env.runRelic .event .unassigned false false p g hp mhp
        (p' :: acc, g', hp', mhp')) ([], s.nav.runState.gold, s.currentHp, s.maxHp)
      pure { s.setRoom .event with
        phase := .finalEvent
        currentHp := hpFinal
        maxHp := maxFinal
        nav.runState.gold := gFinal
        nav.runState.players := playersRev.reverse }
  | .finalEvent, .confirmVictory => pure { s with phase := .terminal .victory }
  | _, _ => throw "action is not allowed in the current expedition phase"

/-- Pull the next allowed event from an `ActRoomSet` (applying `Hook.ModifyNextEvent`), enter it in
    `Expedition`, and advance the room set's event counter (`ActModel.cs:463–469`, `RoomSet.cs:98–125`). -/
def enterNextActEvent (env : EffectEnv) (s : Expedition) (rooms : ActRoomSet) :
    Except String (Expedition × ActRoomSet) := do
  let hasRelics := (s.personalRelicBag.getD s.nav.grabBag).hasAvailableRelics
  let (some evId, rooms1, _) := rooms.pullNextEvent s.nav.runState s.currentHp s.maxHp env.eventSpec hasRelics
    | throw "act room set has no events"
  let entered ← s.step env (.enterEvent evId.entry)
  pure (entered, rooms1.markVisited .event)

/-- A final-act boss cannot open combat with invented normal drops, even at the first
    boss point of a double-boss act. Explicit extra rewards are separate. -/
theorem lastAct_defaultBossRewards_rejected (env : EffectEnv) (s : Expedition) (e : ExpeditionEncounter)
    (phase : s.phase = .room) (room : s.nav.runState.currentRoom = .boss)
    (parent : !e.resumeParent || !s.parentRooms.isEmpty)
    (lastAct : s.nav.runState.currentActIndex + 1 = s.actCount)
    (defaults : e.defaultBossRewards.isEmpty = false) :
    s.step env (.startEncounter e) = .error "default boss rewards require a boss before the last act" := by
  simp [step, phase, startEncounter, isCombatRoom, room, parent, lastAct, defaults] <;> rfl

/-- A fresh ancient visit must resolve a relic before reopening map travel. -/
theorem pendingAncient_cannot_leave (env : EffectEnv) (s : Expedition)
    (ancientId : String) (offers supported : List ModelId) (payload : Option ModelId)
    (pending : s.phase = .ancient (.choosing ancientId offers supported payload)) :
    s.step env .leaveRoom = .error "action is not allowed in the current expedition phase" := by
  simp only [step, pending] <;> rfl

/-- The Architect records victory before native end-screen teardown kills the presentation actors. -/
theorem architect_proceed_records_victory (env : EffectEnv) (s : Expedition) (ready : s.phase = .finalEvent) :
    s.step env .confirmVictory = .ok { s with phase := .terminal .victory } := by
  simp only [step, ready] <;> rfl

/-- An invalid destination cannot return a successor, including a dangling child edge. -/
theorem missing_point_rejected (env : EffectEnv) (s : Expedition) (dest : MapCoord) (room : RoomType)
    (phase : s.phase = .map) (missing : s.nav.actMap.getPoint dest = none) :
    s.step env (.enterPoint dest room) = .error "map point does not exist" := by
  simp [step, phase, enterPoint, missing]
  rfl

/-- Entering a legal edge counts exactly one new floor, never the coordinate's row. -/
theorem legal_move_adds_one (env : EffectEnv) (s next : Expedition) (dest : MapCoord) (room : RoomType)
    (point : MapPoint) (phase : s.phase = .map) (found : s.nav.actMap.getPoint dest = some point)
    (compatible : roomMatches point.pointType room = true) (started : s.nav.visited.isEmpty = false)
    (fresh : dest ∉ s.nav.visited) (edge : s.nav.actMap.hasEdge s.nav.currentCoord dest = true)
    (moved : s.step env (.enterPoint dest room) = .ok next) :
    next.nav.runState.totalFloors = s.nav.runState.totalFloors + 1 := by
  cases prepared : preparePoint env s point.pointType room with
  | error msg =>
    simp [step, phase, enterPoint, found, compatible, prepared] at moved
    cases moved
  | ok result =>
    cases result <;>
      simp [step, phase, enterPoint, found, compatible, prepared, started, fresh, enterMapPointFull, edge,
        bind, Except.bind, pure, Except.pure] at moved <;>
      subst next <;> rfl

/-- Already consumed or skipped offers cannot award gold, even via an alternate index. -/
theorem resolved_gold_rejected (env : EffectEnv) (s : Expedition) (r : ExpeditionReward) (i j : Nat)
    (phase : s.phase = .rewards) (found : s.rewards[i]? = some r)
    (resolved : r.status ≠ .pending) :
    s.step env (.claimGold i j) = .error "reward already resolved" := by
  simp [step, phase, rewardAt, found, ExpeditionReward.select, resolved]
  rfl

/-- Already consumed or skipped offers cannot award a card. -/
theorem resolved_card_rejected (env : EffectEnv) (s : Expedition) (r : ExpeditionReward) (i j k : Nat)
    (phase : s.phase = .rewards) (found : s.rewards[i]? = some r)
    (resolved : r.status ≠ .pending) :
    s.step env (.chooseCard i k j) = .error "reward already resolved" := by
  simp [step, phase, rewardAt, found, ExpeditionReward.select, resolved]
  rfl

/-- A consumed or skipped potion reward cannot procure a second potion. -/
theorem resolved_potion_rejected (env : EffectEnv) (s : Expedition) (r : ExpeditionReward) (i j : Nat)
    (phase : s.phase = .rewards) (found : s.rewards[i]? = some r)
    (resolved : r.status ≠ .pending) :
    s.step env (.claimPotion i j) = .error "reward already resolved" := by
  simp [step, phase, rewardAt, found, ExpeditionReward.select, resolved]
  rfl

/-- `LuminousChoir.cs:48`, `WoodCarvings.cs:44`: choosing a locked event option is rejected
    before running any effects or leaving the event. -/
theorem lockedEventOption_rejected (env : EffectEnv) (s : Expedition)
    (eventId page : String) (rng : Rng) (vars : InternalData) (slot : Nat)
    (selected : Option (List CardInstanceId)) (spec : EventSpec) (opt : EventOptionSpec)
    (hPhase : s.phase = .event (.active eventId page rng vars))
    (hSpec : env.eventSpec eventId = some spec)
    (hOpt : (spec.options page s.eventContext s.currentHp s.maxHp vars)[slot]? = some opt)
    (hLocked : opt.isLocked = true) :
    s.step env (.chooseEventOption slot selected) = .error s!"event option is locked: {opt.optionId}" := by
  simp [step, hPhase, chooseEventOptionStep, hSpec, hOpt, hLocked]
  rfl

end Expedition
end Sts2Model.Run
