import Sts2Model.Replay.TraceCodec
import Sts2Model.Content.Registry
import Sts2Model.Run.Expedition

/- The only game inputs are the post-shuffle setup and the external commands. No
   expected snapshots, monster moves after setup, or history results cross this API. -/
namespace RecordedCombat

open Lean Sts2Model.Core Sts2Model.Model Sts2Model.Multiplayer Sts2Model.Replay
open Sts2Model.Combat Sts2Model.Content

private def env : EffectEnv :=
  { vanillaEffectEnv with
    cardEffect := fun c => (vanillaEffectEnv.cardEffect c).filter (!·.isOpaque)
    potionEffect := fun id => (vanillaEffectEnv.potionEffect id).filter (!·.isOpaque) }

-- Wire cards identify the native instance. Obtain programs, tags, keywords and
-- upgrade ops from the checkout being tested, not from the observed results.
private def materialize (c : CardInstance) : Except String CardInstance := do
  let some base := instantiateCard c.modelId.entry c.ownerId c.instanceId |
    throw s!"unknown card: {c.modelId.entry}"
  let mut card := base
  for _ in [:c.upgradeLevel] do card ← vanillaUpgradeCard card
  return { card with deckVersionId := c.deckVersionId, enchantment := c.enchantment }

private def setup (j : Json) : Except String (CombatState × RunState × PlayerChoiceSynchronizer) := do
  let wire : WireCombatSnapshot ← fromJson? j
  unless wire.historyStartsAtCombatStart do throw "need a fresh combat_setup"
  let cs ← decodeCombatSnapshot wire
  let shuffle ← decodeRng (← getFieldReq j "shuffleRng")
  let ai ← decodeRng (← getFieldReq j "monsterAiRng")
  let room ← decodeRoomType (← getFieldReq j "roomType")
  let floor ← getFieldReq j "totalFloors"
  let gold : List (Nat × Nat) ← getFieldReq j "gold"
  let players ← cs.players.mapM fun p => do
    let some pcs := p.combatState | throw "missing player piles"
    let some balance := gold.lookup p.playerId | throw "missing player gold"
    for r in p.relics do
      if !r.isMelted && (lookupRelicBehavior r.modelId.entry).isNone then
        throw s!"unmodeled relic: {r.modelId.entry}"
    let draw ← pcs.piles.draw.mapM materialize
    let deck ← p.deck.mapM materialize
    return { p with
      deck, gold := balance, baseMaxEnergy := pcs.baseMaxEnergy
      combatState := some { pcs with piles.draw := draw } }
  for enemy in cs.enemies do
    let some bp := env.monsterBlueprint enemy.modelId | throw s!"unmodeled enemy: {enemy.modelId.entry}"
    let some m := enemy.monster | throw "missing monster state"
    if (bp.stateMachine.nodes m.currentMoveId).isNone then throw s!"unknown initial move: {m.currentMoveId}"
  let ready := { cs with
    players, shuffleRng := some shuffle, monsterAiRng := some ai
    roomType := room, totalFloors := floor }
  let run : RunState := {
    players, currentRoom := room, totalFloors := floor
    ascensionLevel := cs.ascensionLevel, currentActIndex := ← getFieldReq j "actIndex"
    runSeed := ← parseUInt64Str (← getFieldReq j "seed") }
  let ids ← getFieldReq j "nextChoiceIds"
  return (ready, run, { nextChoiceIds := ids })

private def answer (r : HeadlessCardResult) (seq : Nat) (choice : Json) : Except String HeadlessCardResult := do
  let some pending := r.pending | throw "choice without a pending selection"
  let pid ← getFieldReq choice "player"
  let id ← getFieldReq choice "choice"
  let result ← decodeChoiceResult (← getFieldReq choice "result")
  unless pending.accepts r.combat pid id result do throw s!"invalid choice {id} for player {pid}"
  resumeCardPlay env r.combat pending seq [(pid, id, result)] (r.sync.recordChoice pid id result)

private def action (cs : CombatState) (sync : PlayerChoiceSynchronizer) (seq : Nat) (step : Json) :
    Except String HeadlessCardResult := do
  unless cs.isInProgress && cs.currentSide == .player do throw "outside player turn"
  let pid ← getFieldReq step "player"
  let some p := cs.findPlayer pid | throw s!"unknown player {pid}"
  let some pcs := p.combatState | throw "missing combat player"
  let target ← getFieldOpt step "target"
  let kind : String ← getFieldReq step "kind"
  match kind with
  | "play_card" =>
    let id ← getFieldReq step "card"
    let some card := pcs.piles.hand.find? (·.instanceId == id) | throw s!"card {id} not in hand"
    let entry : String ← getFieldReq step "entry"
    unless card.modelId.entry == entry do throw s!"card {id}: expected {entry}, found {card.modelId.entry}"
    let tt := (env.behaviorReg cs card.modelId).cardTargetType cs card
    unless Sts2Model.Run.Expedition.legalTarget cs p tt target do throw s!"invalid target for {entry}"
    return execPlayCardHeadless env cs pid id (if tt == .self then some p.creatureId else target) seq [] sync
  | "use_potion" =>
    let slot ← getFieldReq step "slot"
    return execUsePotionResumable env cs pid slot target seq [] sync
  | "discard_potion" =>
    let slot ← getFieldReq step "slot"
    let (next, ok) := Sts2Model.Command.discardCombatPotion cs env.behaviorReg pid slot
    unless ok do throw "empty potion slot"
    return { combat := next, accepted := true, sync }
  | "end_turn" =>
    let ready := setReadyToEndTurn cs pid true
    if !allPlayersReadyToEndTurn ready then return { combat := ready, accepted := true, sync }
    for enemy in ready.enemies do
      if enemy.isAlive && (env.monsterBlueprint enemy.modelId).isNone then
        throw s!"unmodeled enemy: {enemy.modelId.entry}"
    let (next, _, _, _, outcome) ← execEnemyTurnHeadless env ready seq
    return { combat := next, accepted := true, sync, outcome }
  | "undo_end_turn" =>
    let (next, ok) := tryUndoReadyToEndTurn cs pid
    unless ok do throw "cannot undo end turn"
    return { combat := next, accepted := true, sync }
  | _ => throw s!"unsupported external input {kind}"

private def advance (cs : CombatState) (run : RunState) (sync : PlayerChoiceSynchronizer)
    (opening : Bool) (seq : Nat) (step : Json) : Except String HeadlessCardResult := do
  let kind : String ← getFieldReq step "kind"
  unless (kind == "begin") == opening do throw "expected exactly one opening"
  let mut r ← if opening then beginCombatResumable env cs run (runMonsterRoomEntry env) [] sync
              else action cs sync seq step
  if let some msg := r.error then throw msg
  unless r.accepted do throw s!"rejected {kind}"
  let choices : List Json ← getFieldReq step "choices"
  for choice in choices do
    r ← answer r seq choice
    if let some msg := r.error then throw msg
  if let some pending := r.pending then throw s!"missing choice {pending.choiceId} for {pending.chooser}"
  if r.outcome != .ongoing then return r
  let (next, outcome) := checkWinCondition (checkAllPlayersDead r.combat) (env.behaviorReg r.combat)
  return { r with combat := next, outcome }

private def pile (cards : List CardInstance) : Json :=
  toJson (cards.map fun c => (c.modelId.entry, c.upgradeLevel))

private def playerJson (p : Player) : Except String (String × Json) := do
  let some pcs := p.combatState | throw "missing player combat state"
  let ps := pcs.piles
  return (toString p.playerId, Json.mkObj [
    ("energy", toJson pcs.energy), ("stars", toJson pcs.stars), ("turn_number", toJson pcs.turnNumber),
    ("potions", toJson (p.potions.map (·.map fun pot => pot.modelId.entry))),
    ("piles", Json.mkObj [("Hand", pile ps.hand), ("Draw", pile ps.draw), ("Discard", pile ps.discard),
      ("Exhaust", pile ps.exhaust), ("Play", pile ps.play)])])

private def creatureJson (c : Creature) : String × Json :=
  (toString c.id, Json.mkObj [ ("model", toJson c.modelId.entry), ("current_hp", toJson c.currentHp),
    ("max_hp", toJson c.maxHp), ("block", toJson c.block),
    ("powers", Json.mkObj (c.powers.map fun p => (p.modelId.entry, toJson p.amount))) ])

private def project (r : HeadlessCardResult) : Except String Json := do
  let cs := r.combat
  let streams := [("Shuffle", cs.shuffleRng), ("MonsterAi", cs.monsterAiRng), ("CombatTargets", some cs.rng),
    ("CombatCardSelection", cs.combatCardSelectionRng), ("CombatEnergyCosts", cs.combatEnergyCostsRng),
    ("CombatPotionGeneration", cs.combatPotionGenerationRng), ("CombatCardGeneration", cs.combatCardGenerationRng),
    ("CombatOrbs", cs.combatOrbsRng), ("Niche", cs.nicheRng)]
  let rng ← streams.mapM fun (name, value) => do
    let some v := value | throw s!"missing RNG: {name}"
    return (name, toJson (encodeRng v))
  let outcome := match r.outcome with
    | .victory => "victory"
    | .defeat => "defeat"
    | .ongoing => "ongoing"
  return Json.mkObj [("outcome", toJson outcome), ("round_number", toJson cs.roundNumber),
    ("current_side", toJson (encodeCombatSide cs.currentSide).capitalize), ("rng", Json.mkObj rng),
    ("creatures", Json.mkObj (cs.allCreatures.map creatureJson)),
    ("players", Json.mkObj (← cs.players.mapM playerJson))]

private def replay (j : Json) : Except String Json := do
  let schema : String ← getFieldReq j "schema"
  unless schema == "sts2.replay-input.v1" do throw "unsupported replay input schema"
  let (initial, run, ids) ← setup (← j.getObjVal? "initial")
  let steps : List Json ← getFieldReq j "steps"
  let mut cs := initial
  let mut sync := ids
  let mut frames := #[]
  let mut last := 0
  for step in steps do
    let seq : Nat ← getFieldReq step "seq"
    unless seq > last do throw "non-monotone checkpoint sequence"
    match advance cs run sync frames.isEmpty seq step with
    | .error msg => return Json.mkObj [("frames", .arr frames), ("error", toJson s!"seq {seq}: {msg}")]
    | .ok result =>
      frames := frames.push (Json.mkObj [("seq", toJson seq), ("state", ← project result)])
      cs := result.combat
      sync := result.sync
      last := seq
  return Json.mkObj [("frames", .arr frames)]

def serve : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let response := match (Json.parse line).bind replay with
      | .error msg => Json.mkObj [("error", toJson msg), ("frames", .arr #[])]
      | .ok j => j
    output.putStrLn response.compress
    output.flush

end RecordedCombat

def main : IO Unit := RecordedCombat.serve
