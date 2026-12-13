import Sts2Model.Content.Characters.Silent
import Sts2Model.Content.Encounters.Ancients
import Sts2Model.Content.Encounters.Acts
import Sts2Model.Content.Registry

/-! No-save/load Silent policy interface over the ordinary Expedition executor. A course is
resolved content, not serialized mutable run state. Only the current room's offers are policy input. -/
namespace Sts2Tests.SilentHarness

open Sts2Model
open Core Model Run Combat Content Command Multiplayer

def allowedCards : List String :=
  ["STRIKE_SILENT", "DEFEND_SILENT", "NEUTRALIZE", "SURVIVOR", "BACKFLIP", "DAGGER_THROW",
   "DEADLY_POISON", "DAGGER_SPRAY", "SLICE"]

/-- Mutable metadata for A0 Silent only. The existing programs execute both upgrade levels. -/
def makeCard (entry : String) (id : CardInstanceId := 0) : Except String CardInstance := do
  unless allowedCards.contains entry do throw s!"unsupported Silent card: {entry}"
  let some base := instantiateCard entry 1 id | throw s!"missing Silent card metadata: {entry}"
  let card := { base with isCanonical := false }
  unless (vanillaCardEffect card).isSome && (vanillaCardEffect { card with upgradeLevel := 1 }).isSome do
    throw s!"missing Silent card behavior: {entry}"
  return card

inductive Encounter where
  | seapunkWeak | seapunkNormal | cultistsNormal | devotedSculptorWeak
  deriving Repr, DecidableEq

def Encounter.entry : Encounter → String
  | .seapunkWeak => "SEAPUNK_WEAK"
  | .seapunkNormal => "SEAPUNK_NORMAL"
  | .cultistsNormal => "CULTISTS_NORMAL"
  | .devotedSculptorWeak => "DEVOTED_SCULPTOR_WEAK"

def parseEncounter (name : String) : Except String Encounter := do
  let some encounter := ([.seapunkWeak, .seapunkNormal, .cultistsNormal, .devotedSculptorWeak] : List Encounter).find?
    (·.entry == name) | throw s!"unsupported encounter: {name}"
  return encounter

private def calcified : EncounterMember := ⟨"CALCIFIED_CULTIST", 38, 41⟩
private def seapunk : EncounterMember := ⟨"SEAPUNK", 44, 46⟩

private def roster : Encounter → List EncounterMember
  | .seapunkWeak => [seapunk]
  | .seapunkNormal => [calcified, seapunk]
  | .cultistsNormal => [calcified, ⟨"DAMP_CULTIST", 51, 53⟩]
  | .devotedSculptorWeak => [⟨"DEVOTED_SCULPTOR", 162, 162⟩]

def Encounter.prepare (encounter : Encounter) (rng : Rng) : Except String (List Creature × Rng) :=
  prepareEncounterEnemies vanillaEffectEnv (roster encounter) rng 2

inductive RoomPlan where
  | neow (relics : List String)
  | combat (encounter : Encounter) (rewards : List ExpeditionReward)
  | shop (stock : List MerchantCardOffer)
  | restSite
  | unavailable
  deriving Repr, DecidableEq

structure ActPlan where
  map : ActMap
  rooms : List (MapCoord × RoomPlan)
  deriving Repr, DecidableEq

abbrev Course := List ActPlan

structure Episode where
  course : Course
  run : Expedition
  neowResolved : Bool := false
  deriving Repr, BEq

inductive Action where
  | travel (coord : MapCoord)
  | takeNeow (slot : Nat)
  | play (card : CardInstanceId) (target : Option CreatureId := none)
  | choose (choiceId : Nat) (cards : List CardInstanceId)
  | endTurn
  | claimGold (reward : Nat)
  | claimCard (reward slot : Nat)
  | skipReward (reward : Nat)
  | buy (slot : Nat)
  | remove (card : CardInstanceId)
  | heal
  | smith (card : CardInstanceId)
  | proceed
  deriving Repr, DecidableEq

structure OfferedAction where
  input : Action
  blocked : Option String := none
  deriving Repr, DecidableEq

private def option (a : Action) (legal : Bool) (reason : String) : OfferedAction :=
  ⟨a, if legal then none else some reason⟩

private def roomAt (act : ActPlan) (coord : MapCoord) : Option RoomPlan :=
  (act.rooms.find? (·.1 == coord)).map (·.2)

private def Episode.act (s : Episode) : Option ActPlan := s.course[s.run.nav.runState.currentActIndex]?

def Episode.neowOffers (s : Episode) : List String :=
  match s.act.bind (roomAt · s.run.nav.currentCoord) with
  | some (.neow relics) => relics
  | _ => []

private def canTakeNeow (entry : String) : Bool := entry == "GOLDEN_PEARL"

private def roomFitsPoint (room : RoomPlan) (pt : MapPointType) : Bool :=
  match room with
  | .neow _ => pt == .ancient
  | .combat .. => pt == .monster
  | .shop _ => pt == .shop
  | .restSite => pt == .restSite
  | .unavailable => true

private def validateCourseCard (card : CardInstance) : Except String Unit := do
  let base ← makeCard card.modelId.entry
  unless card == base do throw "unsupported mutable course card state"

private def validateRoom : RoomPlan → Except String Unit
  | .shop stock => stock.forM (fun offer => validateCourseCard offer.card)
  | .combat _ rewards => rewards.forM fun
    | .independent (.gold _) .pending => pure ()
    | .independent (.cards cards false false) .pending => do
        unless cards.length == 3 && (cards.map (·.modelId)).eraseDups.length == 3 do
          throw "expected three distinct reward cards"
        cards.forM validateCourseCard
    | _ => throw "unsupported course reward"
  | _ => pure ()

private def validateAct (a : ActPlan) : Except String Unit := do
  let points := a.map.points.map (·.coord)
  unless points.eraseDups.length == points.length && (a.rooms.map (·.1)).eraseDups.length == a.rooms.length do
    throw "duplicate course coordinate"
  for p in a.map.points do
    unless respectsPoint p do throw "unsupported course edge or placement"
    for child in p.children do
      let some cp := a.map.getPoint child | throw "missing course child point"
      unless child.row == p.coord.row + 1 && !(ActMap.cannotRepeatAdjacent p.pointType && p.pointType == cp.pointType) do
        throw "unsupported course edge or placement"
  unless points.contains a.map.startPoint &&
      a.map.points.any (fun p => p.coord == a.map.bossPoint && p.pointType == .boss) do
    throw "missing course start or boss"
  for (coord, room) in a.rooms do
    unless (a.map.getPoint coord).any (fun p => roomFitsPoint room p.pointType) do
      throw "course room does not match its map point"
    validateRoom room
where
  respectsPoint (p : MapPoint) : Bool := p.coord.col < a.map.width && ActMap.respectsLowestRow p

private def resetUsing (course : Course) (seed : UInt64)
    (prepare : Expedition → Except String Expedition) : Except String Episode := do
  let some first := course.head? | throw "missing first act"
  unless course.length ≤ 3 do throw "unsupported act count"
  course.forM validateAct
  let some (.neow options) := roomAt first first.map.startPoint | throw "missing resolved Neow options"
  unless options.length == 3 && options.eraseDups.length == 3 && options.any canTakeNeow do
    throw "no supported Neow option in resolved offer"
  let starting := List.replicate 5 "STRIKE_SILENT" ++ List.replicate 5 "DEFEND_SILENT" ++ ["NEUTRALIZE", "SURVIVOR"]
  let deck ← starting.zipIdx.mapM fun (entry, i) => makeCard entry (i + 1)
  let player : Player :=
    { playerId := 1, creatureId := 1, characterId := ModelId.mkCharacter "SILENT", deck
      relics := [{ modelId := ModelId.mkRelic "RING_OF_THE_SNAKE", rarity := .starter }]
      potions := List.replicate 3 none }
  let personal := PlayerRngSet.fromNativeSeed seed
  let nav : RunNavigationState :=
    { runState := { runSeed := seed, rngSet := RunRngSet.fromNativeSeed seed, players := [player] }
      actMap := first.map, currentCoord := first.map.startPoint
      playerRngs := [(1, { rewards := some personal.rewards, shops := some personal.shops
                           transformations := some personal.transformations
                           nonCombatGeneration := some personal.nonCombatGeneration })] }
  let run : Expedition := { nav, currentHp := 70, maxHp := 70, actCount := 3 }
  let run ← prepare run
  let run ← run.step vanillaEffectEnv (.enterPoint first.map.startPoint .event)
  return { course, run }

/-- New run with resolved room contents. Seed is the original numeric seed, not save state. -/
def reset (course : Course) (seed : UInt64) : Except String Episode :=
  resetUsing course seed pure

/-- The same starter and resolved map, with native rewards, relic bags and merchant pools. -/
def resetNative (course : Course) (seed : UInt64) (unlocks : SilentNativeUnlocks) : Except String Episode :=
  resetUsing course seed (·.initializeSilentNativePools unlocks)

private def combatActions (s : Episode) : List OfferedAction := Id.run do
  let some cs := s.run.combat | return []
  if let some choice := s.run.pendingCard then
    -- Every card admitted to the first course needs at most one manual choice.
    if choice.maximum > 1 then return []
    let cards := choice.candidates.map (fun id => [id])
    let candidates := if choice.minimum == 0 then [] :: cards else cards
    return candidates.map fun ids => option (.choose choice.choiceId ids)
      (choice.accepts cs 1 choice.choiceId (.cards ids)) "invalid card choice"
  let some p := cs.findPlayer 1 | return []
  let some pcs := p.combatState | return []
  let reg := vanillaEffectEnv.behaviorReg cs
  let choices := pcs.piles.hand.flatMap fun card =>
    let kind := (reg card.modelId).cardTargetType cs card
    let targets : List (Option CreatureId) :=
      if kind == .anyEnemy then cs.enemies.map (some ∘ Creature.id) else [none]
    let canPlay := (Command.canPlay cs reg 1 card).1
    targets.map fun target =>
      option (.play card.instanceId target) (canPlay && Expedition.legalTarget cs p kind target)
        "card cost, rule or target prevents play"
  return choices ++ [⟨.endTurn, none⟩]

private def rewardActions (rewards : List ExpeditionReward) : List OfferedAction :=
  (rewards.zipIdx.flatMap fun (reward, i) =>
    let pending := reward.status == .pending
    let pick := match reward with
      | .independent (.gold _) _ => [option (.claimGold i) pending "reward already resolved"]
      | .independent (.cards cards ..) _ => cards.zipIdx.map fun (_, j) =>
          option (.claimCard i j) pending "reward already resolved"
      | _ => []
    pick ++ [option (.skipReward i) pending "reward already resolved"]) ++ [⟨.proceed, none⟩]

def offered (s : Episode) : List OfferedAction := Id.run do
  let run := s.run
  let some p := run.nav.runState.players.head? | return []
  match run.phase with
  | .combat => return combatActions s
  | .rewards => return rewardActions run.rewards
  | .map =>
      let children := (run.nav.actMap.getPoint run.nav.currentCoord).elim [] (·.children)
      return children.map fun dest =>
        let allowed := match s.act.bind (roomAt · dest) with
          | some (.combat ..) | some (.shop _) | some .restSite => true
          | _ => false
        option (.travel dest) allowed "unsupported room in this course"
  | .room =>
      if run.nav.runState.currentRoom == .restSite then
        return [option .heal (!run.usedRestSite) "campfire already used"] ++
          p.deck.map (fun c => option (.smith c.instanceId) (!run.usedRestSite && vanillaCanOfferCardUpgrade c)
            "campfire already used or card cannot be upgraded") ++ [⟨.proceed, none⟩]
      if let some stock := run.merchantStock then
        let gold := run.nav.runState.gold
        let purchases := stock.cards.zipIdx.map fun (o, i) =>
          option (.buy i) (o.any (·.price ≤ gold)) "out of stock or insufficient gold"
        let fee := merchantRemovalPrice run.nav.runState.ascensionLevel run.shopRemovals
        let removals := p.deck.map fun c => option (.remove c.instanceId)
          (!stock.removalUsed && fee ≤ gold && c.isRemovable) "card or merchant service unavailable"
        return purchases ++ removals ++ [⟨.proceed, none⟩]
      if s.neowResolved then return [⟨.proceed, none⟩]
      return s.neowOffers.zipIdx.map fun (entry, idx) =>
        option (.takeNeow idx) (canTakeNeow entry) "unmodeled Neow relic"
  | .nextAct => return [option .proceed
      (run.nav.runState.currentActIndex == 2 || s.course[run.nav.runState.currentActIndex + 1]?.isSome)
      "missing supported next act"]
  | .finalEvent => return [⟨.proceed, none⟩]
  | .merchantRemoval => return p.deck.map fun c => option (.remove c.instanceId) c.isRemovable "card cannot be removed"
  | .merchantRelicSelection _ => return []  -- Course shops contain only card offers.
  | .ancient _ | .event _ | .crystalSphere .. | .relicCardChoice .. | .relicBundleChoice .. | .relicCardGrid .. | .eventCardGrid .. | .terminal _ => return []

private def Episode.go (s : Episode) (input : ExpeditionAction) : Except String Episode := do
  let run ← s.run.step vanillaEffectEnv input
  if let some pending := run.pendingCard then
    unless pending.maximum ≤ 1 do throw "unsupported multi-card choice in Silent course"
  return { s with run }

private def enter (s : Episode) (coord : MapCoord) : Except String Episode := do
  let some plan := s.act.bind (roomAt · coord) | throw "missing resolved course room"
  match plan with
  | .unavailable | .neow _ => throw "unsupported course destination"
  | .restSite => s.go (.enterPoint coord .restSite)
  | .shop stock => do
      let s ← s.go (.enterPoint coord .shop)
      s.go (.stockMerchant stock)
  | .combat spec rewards => do
      let s ← s.go (.enterPoint coord .monster)
      let (enemies, rng) ← spec.prepare s.run.nav.runState.rngSet.niche
      let s := { s with run.nav.runState.rngSet.niche := rng }
      s.go (.startEncounter { id := ⟨"ENCOUNTER", spec.entry⟩, enemies, rewards })

/-- Errors carry no successor. An unsupported rule or a masked action is never a defeat. -/
def step (s : Episode) (action : Action) : Except String Episode := do
  let some slot := (offered s).find? (·.input == action) | throw "action not offered"
  if let some cause := slot.blocked then throw cause
  match action with
  | .travel c => enter s c
  | .takeNeow i => do
      let some entry := s.neowOffers[i]? | throw "invalid Neow option"
      let next ← s.go (.obtainRelic (ModelId.mkRelic entry))
      return { next with neowResolved := true }
  | .play id target => s.go (.combatInput (.playCard id target))
  | .choose id ids => s.go (.combatInput (.answerCardChoice 1 id (.cards ids)))
  | .endTurn => s.go (.combatInput .endTurn)
  | .claimGold i => s.go (.claimGold i)
  | .claimCard i j => s.go (.chooseCard i j)
  | .skipReward i => s.go (.skipReward i)
  | .buy i => s.go (.buyMerchantCard i)
  | .remove id => s.go (.removeMerchantCard id)
  | .heal => s.go .restHeal
  | .smith id => s.go (.restSmith id)
  | .proceed =>
      match s.run.phase with
      | .room => s.go .leaveRoom
      | .rewards => do
          let mut next := s
          for (reward, i) in s.run.rewards.zipIdx do
            if reward.status == .pending then next ← next.go (.skipReward i)
          next.go .leaveRewards
      | .nextAct => do
          let next := s.run.nav.runState.currentActIndex + 1
          if next == 3 then s.go .enterFinalEvent
          else
            let some plan := s.course[next]? | throw "missing supported next act"
            s.go (.enterNextAct plan.map)
      | .finalEvent => s.go .confirmVictory
      | _ => throw "cannot proceed from this phase"

def encounterHpVector (seed : UInt64) : Except String String := do
  let (pair, rng) ← Encounter.seapunkNormal.prepare (RunRngSet.fromNativeSeed seed).niche
  let (single, rng) ← Encounter.devotedSculptorWeak.prepare rng
  let (last, rng) ← Encounter.seapunkWeak.prepare rng
  let hps := fun xs : List Creature => String.intercalate "," (xs.map (toString ∘ Creature.maxHp))
  return s!"{hps pair}|{hps single}|{hps last}|{rng.counter}"

def roomRuleVector : Except String String := do
  let first ← makeCard "STRIKE_SILENT" 11
  let second ← makeCard "STRIKE_SILENT" 12
  let eternal : CardInstance :=
    { instanceId := 13, ownerId := 1, modelId := ModelId.mkCard "ASCENDERS_BANE", cardType := .curse
      rarity := .curse, targetType := .none, energyCost := CardEnergyCost.mkCanonical (-1)
      keywords := [.eternal, .unplayable, .ethereal] }
  let p : Player := { playerId := 1, creatureId := 1, characterId := ModelId.mkCharacter "SILENT"
                      deck := [first, second, eternal] }
  let stock : MerchantStock := { cards := [
    some ⟨← makeCard "BACKFLIP" 90, 51⟩, some ⟨← makeCard "DAGGER_THROW" 91, 49⟩] }
  let ids := fun (p : Player) => String.intercalate "," (p.deck.map (toString ∘ CardInstance.instanceId))
  let rejected := fun (r : Except String (Player × MerchantStock × Nat)) => match r with
    | .ok _ => 0
    | .error _ => 1
  let (bought, stock, gold) ← buyMerchantCard lookupCardUpgrade p stock 1 200 1000
  let prices := String.intercalate "," (stock.cards.map (·.elim "-" (toString ∘ MerchantCardOffer.price)))
  let buy := s!"buy={gold}:{ids bought}:{prices}"
  let rebuy := rejected (buyMerchantCard lookupCardUpgrade bought stock 1 gold 1001)
  let eternalRejected := rejected (removeMerchantCard bought stock 13 5 0 gold)
  let (removed, used, gold) ← removeMerchantCard bought stock 12 5 0 gold
  let repeatRemoval := rejected (removeMerchantCard removed used 11 5 1 200)
  let nextRemoval := rejected (removeMerchantCard removed {} 11 5 1 gold)
  let smithed ← smithRestSiteCard lookupCardUpgrade removed first.instanceId
  let some after := smithed.deck.head? | throw "smith lost the deck"
  let nav ← obtainRunRelic vanillaRunRelicRegistry { runState := { players := [p] }, actMap := {}, currentCoord := ⟨0, 0⟩ }
    1 (ModelId.mkRelic "GOLDEN_PEARL")
  return s!"{buy}|rebuy={rebuy}|remove={merchantRemovalPrice 5 0}:{gold}:{ids removed}|repeatRemove={repeatRemoval}|nextRemove={merchantRemovalPrice 5 1}:{gold}:{nextRemoval}|eternal={eternalRejected}|inflation={merchantRemovalPrice 6 0},{merchantRemovalPrice 6 1}|heal={restSiteBaseHeal 37 71},{restSiteBaseHeal 70 71}|smith={after.instanceId}:{first.baseDamage.truncate}>{after.baseDamage.truncate}:{ids smithed}|pearl={nav.runState.gold}"

end Sts2Tests.SilentHarness
