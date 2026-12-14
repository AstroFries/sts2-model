import Sts2Model.Run.Party

namespace Sts2Model.Run

open Core Model Command Combat Multiplayer

/-- The room is frozen until the shared combat reaches a terminal outcome. -/
structure PartyBattle where
  run : PartyRun
  combat : CombatState
  queues : ActionQueueSet
  sync : PlayerChoiceSynchronizer
  pending : List (Nat × PendingCardChoice) := []
  outcome : CombatOutcome := .ongoing
  deriving Repr, BEq

namespace PartyBattle

private def finishAction (b : PartyBattle) (id : Option Nat)
    (r : HeadlessCardResult) : Except String PartyBattle := do
  if let some err := r.error then throw err
  if let some err := r.combat.deathEffectError then throw err
  unless r.stream.isEmpty do throw "unconsumed combat choices"
  let mut qs := b.queues
  let mut pending := b.pending
  if let some choice := r.pending then
    let actionId ← match id with
      | some current => pure current
      | none => do
        let (q, action, true) := qs.enqueue choice.actionOwner .combat false false (.hookAction qs.nextHookId)
          | throw "cannot queue turn setup"
        qs := { q.beginExecuting action with nextHookId := qs.nextHookId + 1 }
        pure action
    let (paused, true) := qs.pauseActionForPlayerChoice actionId
      { cancelPlayCardActions := choice.action.cancelsOtherPlays } | throw "choice has no executing action"
    qs := paused
    pending := pending ++ [(actionId,choice)]
  else if let some action := id then
    qs := qs.popAction action
  -- CombatManager.SetReadyToEndTurn marks downed seats as unable to back out.
  let cs := if r.outcome == .ongoing then r.combat.players.foldl (fun state p =>
      if (state.findCreature p.creatureId).any Creature.isDead then setReadyToEndTurn state p.playerId false
      else state) r.combat else r.combat
  if r.outcome != .ongoing then
    qs := qs.combatEnded
    pending := []
  return { b with combat := cs, queues := qs, sync := r.sync, pending, outcome := r.outcome }

def ready (cs : CombatState) (pid : PlayerId) : Bool :=
  cs.turnReady.any fun r => r.playerId == pid && r.readyToEnd

def waitingFor (cs : CombatState) (p : Player) : Bool :=
  (cs.findCreature p.creatureId).any Creature.isAlive && !ready cs p.playerId

private def enterPlay (b : PartyBattle) (env : EffectEnv) (pid : PlayerId) :
    Except String PartyBattle := do
  if b.outcome != .ongoing || b.pending.any (fun x => x.2.actionOwner == pid) then return b
  let some p := b.combat.findPlayer pid | throw "missing turn participant"
  unless waitingFor b.combat p do return b
  let (cs,_,_,stream) ← runAutoPrePlayPhase env b.combat pid b.queues.nextActionId
  let (combat,outcome) := checkWinCondition (checkAllPlayersDead cs) (env.behaviorReg cs)
  b.finishAction none { combat, outcome, stream, sync := b.sync }

/-- CombatManager.cs:793–856 waits only until each player's setup pauses
    or completes, then dispatches the side hooks once for the group. -/
private def setupPartyTurn (b : PartyBattle) (env : EffectEnv) : Except String PartyBattle := do
  let active := b.combat.players.filter (waitingFor b.combat)
  let mut next := b
  for p in active do
    let r ← setupPlayerTurnResumable env next.combat p.playerId 5 next.queues.nextActionId [] next.sync
    next ← next.finishAction none r
    if next.outcome != .ongoing then return next
  let (combat,outcome) := runSideTurnStartLifecycle next.combat (env.behaviorReg next.combat)
    .player [] (some (active.map (·.creatureId)))
  next ← next.finishAction none { combat, outcome, sync := next.sync }
  for p in active do next ← next.enterPlay env p.playerId
  return next

/-- Setup and shuffle each deck once. The first enemy's ID follows all player creatures. -/
def beginBattle (run : PartyRun) (env : EffectEnv) (enemies : List Creature) (weak : Bool)
    (escape : Option EscapeGoldRule) (scalingModel : ModelId) : Except String PartyBattle := do
  let rs := run.nav.runState
  let rs := if rs.players.length > 1 then { rs with runModels := scalingModel :: rs.runModels } else rs
  let some id := run.encounter | throw "no pending encounter"
  unless run.allAt .room && [.monster,.elite,.boss].contains rs.currentRoom do throw "not a combat room"
  let act ← if h : rs.currentActIndex < 3 then pure (⟨rs.currentActIndex,h⟩ : Fin 3)
    else throw "invalid combat act"
  let ids := rs.players.map (·.playerId)
  unless ids.length == run.seats.length && ids.length ∈ [1,2,3,4] && ids.eraseDups == ids do
    throw "invalid combat roster"
  let creatures := rs.players.map (·.creatureId) ++ enemies.map (·.id)
  unless creatures.eraseDups == creatures && enemies.any (fun c => c.isAlive && c.isPrimaryEnemy) do
    throw "invalid encounter creatures"
  for e in enemies do
    unless e.side == .enemy && (env.monsterBlueprint e.modelId).isSome do throw s!"invalid enemy: {e.modelId.entry}"
  let mut cur := run
  let mut players := []
  let mut allies := []
  let mut shuffle := rs.rngSet.shuffle
  for slot in [:ids.length] do
    let s ← cur.atSeat slot
    let (c,p,next,stream,marked) ← Expedition.prepareCombatPlayer env
      { s with nav.runState.rngSet.shuffle := shuffle } cur.nextInstanceId
    players := players ++ [p]
    allies := allies ++ [c]
    shuffle := stream
    let history := cur.nav.markedCombatHistory ++ marked.map (fun m => (rs.totalFloors,p.playerId,m))
    cur ← cur.updateSeat slot { s with
      nextInstanceId := next, nav.markedCombatHistory := history,
      encounter := some (ModelId.mkEncounter id), phase := .combat, escapeGoldRule := escape }
  let base := Expedition.combatStateFor rs allies enemies players cur.nextInstanceId shuffle false
  let cs := { base with actIndex := act, encounterSize := enemies.length, encounterIsWeak := weak }
  let qs := (ActionQueueSet.init ids run.nextActionId run.nextHookId).setUpForCombat.combatStarted
  let sync := if run.choiceSync.nextChoiceIds.isEmpty then PlayerChoiceSynchronizer.init ids else run.choiceSync
  let battle : PartyBattle := { run := cur, combat := cs, queues := qs, sync }
  if ids.length > 1 then
    let combat ← prepareCombatOpening env cs rs (runMonsterRoomEntry env)
    return ← setupPartyTurn { battle with combat } env
  let r ← beginCombatResumable env cs rs (runMonsterRoomEntry env) [] sync
  battle.finishAction none r

private def execute (b : PartyBattle) (env : EffectEnv) (pid : PlayerId)
    (payload : ReplayActionPayload) : Except String PartyBattle := do
  let cs := b.combat
  let some p := cs.findPlayer pid | throw "unknown player"
  unless (cs.findCreature p.creatureId).any Creature.isAlive do throw "player is down"
  unless cs.currentSide == .player && p.combatState.any (·.phase == .play) do throw "not in play phase"
  if b.pending.any (fun x => x.2.actionOwner == pid) then throw "action waiting for a choice"
  if ready cs pid && payload != .undoEndPlayerTurn then throw "player already ended turn"
  let isCard := match payload with | .playCard .. => true | _ => false
  let (qs,id,true) := b.queues.enqueue pid .combatPlayPhaseOnly true isCard payload | throw "action rejected"
  let (qs,some a) := qs.getReadyAction | throw "queue is paused"
  unless a.actionId == id do throw "earlier action must execute first"
  let runInput := Expedition.executeCombatInput env cs p none b.sync
  let r ← match a.payload with
    | .playCard cid target => runInput (.playCard cid target)
    | .usePotion slot target => runInput (.usePotion slot target)
    | .discardPotion slot => runInput (.discardPotion slot)
    | .endPlayerTurn canBackOut =>
      pure { combat := setReadyToEndTurn cs pid canBackOut, sync := b.sync, accepted := true }
    | .undoEndPlayerTurn => do
      let (cs,true) := tryUndoReadyToEndTurn cs pid | throw "cannot undo end turn"
      pure { combat := cs, sync := b.sync, accepted := true }
    | _ => throw "not a player combat action"
  finishAction { b with queues := qs.beginExecuting id } (some id) r

/-- A chooser may differ from the owner of the suspended action. -/
private def answer (b : PartyBattle) (env : EffectEnv) (pid : PlayerId)
    (choiceId : Nat) (result : ChoiceResult) : Except String PartyBattle := do
  let some (old,c) := b.pending.find? (fun x => x.2.accepts b.combat pid choiceId result)
    | throw "invalid or unreserved party choice"
  let (qs,id) := b.queues.resumeAction old
  let (qs,some a) := qs.getReadyAction | throw "no action to resume"
  unless a.actionId == id do throw "resumption out of order"
  let sync := b.sync.recordChoice pid choiceId result
  let r ← resumeCardPlay (Expedition.withoutOpaqueEffects env) b.combat c id [(pid,choiceId,result)] sync
  let resumed ← finishAction { b with
    queues := qs.beginExecuting id,
    pending := b.pending.filter (·.1 != old) } (some id) r
  if let .hookAction _ := a.payload then
    if b.combat.players.length > 1 then return ← resumed.enterPlay env a.ownerId
  return resumed

/-- Only the final ready action advances the enemy side. -/
def act (b : PartyBattle) (env : EffectEnv) (slot : Nat) (input : ExpeditionCombatInput)
    : Except String PartyBattle := do
  unless b.outcome == .ongoing && b.combat.isInProgress do throw "combat is over"
  let cs := b.combat
  if cs.shuffleRng.isNone || cs.monsterAiRng.isNone || cs.nicheRng.isNone ||
      cs.combatEnergyCostsRng.isNone || cs.combatCardSelectionRng.isNone || cs.combatOrbsRng.isNone ||
      cs.combatCardGenerationRng.isNone || cs.combatPotionGenerationRng.isNone then
    throw "missing named combat RNG"
  let some p := b.combat.players[slot]? | throw "unknown combat slot"
  let pid := p.playerId
  let next ← match input with
    | .answerCardChoice chooser id result => do
      unless chooser == pid do throw "wrong chooser"
      b.answer env pid id result
    | .playCard card tid => b.execute env pid (.playCard card tid)
    | .usePotion i tid => b.execute env pid (.usePotion i tid)
    | .discardPotion i => b.execute env pid (.discardPotion i)
    | .endTurn | .endTurnWithChoices _ =>
      b.execute env pid (.endPlayerTurn true)
    | .undoEndTurn => b.execute env pid .undoEndPlayerTurn
  let xs := match input with | .endTurnWithChoices choices => choices | _ => []
  if next.outcome != .ongoing || !next.pending.isEmpty || next.combat.players.any (waitingFor next.combat) then
    unless xs.isEmpty do throw "enemy choices before all players ready"
    return next
  if rippleBasinTurnNeedsHistory next.combat then throw "missing combat history for turn-end Ripple Basin"
  for e in next.combat.enemies do
    if e.isAlive && (env.monsterBlueprint e.modelId).isNone then throw s!"unknown enemy: {e.modelId.entry}"
  let team := next.combat.players.length > 1
  let r ← execEnemyTurnResumable env next.combat next.queues.nextActionId xs next.sync team
  let post ← next.finishAction none r
  if team && post.outcome == .ongoing then post.setupPartyTurn env else pure post

end PartyBattle
end Sts2Model.Run
