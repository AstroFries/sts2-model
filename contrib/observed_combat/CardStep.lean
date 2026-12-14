import Sts2Model

open Lean Sts2Model.Core Sts2Model.Model Sts2Model.Content Sts2Model.Combat Sts2Model.Replay

-- One independent pre-action snapshot per line. The worker never receives expected results.
private structure StepInput where
  state : WireCombatSnapshot
  cardId : Nat
  targetId : Option Nat
  room : String
  totalFloors : Nat
  gold : Nat
  orbCapacity : Nat
  deriving FromJson

private def restoreCard (pid : PlayerId) (w : WireCard) : Except String CardInstance := do
  let some base := instantiateCard w.modelEntry pid w.instanceId | throw s!"unknown card {w.modelEntry}"
  let mut card := base
  for _ in [:w.upgradeLevel] do
    card ← vanillaUpgradeCard card
  unless card.energyCost.costsX == w.costsX do throw s!"unexpected X cost: {w.modelEntry}"
  return { card with energyCost.baseCost := w.baseCost, baseReplayCount := w.baseReplayCount,
                     extraReplayThisTurn := w.extraReplayThisTurn }

private def restore (input : StepInput) : Except String CombatState := do
  let [wire] := input.state.players | throw "expected one player"
  let some _ := lookupCharacterPoolData wire.characterEntry | throw s!"unknown character {wire.characterEntry}"
  for relic in wire.relics do
    if (Sts2Model.Catalog.lookupRelic relic.modelEntry).isNone then throw s!"unknown relic {relic.modelEntry}"
  for potion in wire.potions do
    if let some name := potion.modelEntry then
      if (lookupPotionProgram name).isNone then throw s!"unknown potion {name}"
  for c in input.state.allies ++ input.state.enemies do
    if c.modelCategory == "MONSTER" && (lookupMonsterBlueprintByEntry c.modelEntry).isNone then
      throw s!"unknown monster {c.modelEntry}"
    for p in c.powers do
      if (Sts2Model.Catalog.lookupPower p.modelEntry).isNone then throw s!"unknown power {p.modelEntry}"
  -- Sparse card observations use the vanilla factory, not the wire format's default stats.
  let empty := { wire with hand := [], draw := [], discard := [], exhaust := [], deck := [] }
  let cs ← decodeCombatSnapshot { input.state with players := [empty] }
  let [player] := cs.players | throw "missing player"
  let some pcs := player.combatState | throw "missing player combat state"
  let card := restoreCard player.playerId
  let piles : PlayerPiles := { hand := ← wire.hand.mapM card, draw := ← wire.draw.mapM card,
                               discard := ← wire.discard.mapM card, exhaust := ← wire.exhaust.mapM card }
  let player := { player with
    deck := ← wire.deck.mapM card
    gold := input.gold
    combatState := some { pcs with piles, phase := .play, orbQueue.capacity := input.orbCapacity } }
  return { cs with players := [player], totalFloors := input.totalFloors, roomType := ← decodeRoomType input.room }

private def showPile (cards : List CardInstance) : Json :=
  toJson (cards.map fun c => Json.arr #[toJson c.instanceId, toJson c.modelId.entry, toJson c.upgradeLevel])

private def showCreature (c : Creature) : String × Json :=
  (toString c.id, Json.mkObj [
    ("model", toJson (c.modelId.category ++ "." ++ c.modelId.entry)), ("hp", toJson c.currentHp),
    ("maxHp", toJson c.maxHp), ("block", toJson c.block),
    ("powers", toJson (c.powers.map fun p => (p.modelId.entry, p.amount)))])

private def showRng (rng : Option Rng) : Json :=
  match rng with
  | none => .null
  | some r => Json.mkObj [("counter", toJson r.counter), ("s0", toJson (toString r.state.s0)),
      ("s1", toJson (toString r.state.s1)), ("s2", toJson (toString r.state.s2)),
      ("s3", toJson (toString r.state.s3))]

private def predict (line : String) : Except String Json := do
  let input : StepInput ← (Json.parse line).bind fromJson?
  let before ← restore input
  let [p] := before.players | throw "missing actor"
  let result := execPlayCardHeadless vanillaEffectEnv before p.playerId input.cardId input.targetId
  if let some e := result.error then throw e
  unless result.accepted do
    return Json.mkObj [("status", .str "rejected"), ("error", .str "Lean rejected a completed play")]
  if result.pending.isSome then throw "play requires a choice"
  let cs := result.combat
  let some pcs := (cs.findPlayer p.playerId).bind (·.combatState) | throw "missing final player state"
  let rng := Json.mkObj [
    ("rng", showRng (some cs.rng)), ("shuffleRng", showRng cs.shuffleRng),
    ("monsterAiRng", showRng cs.monsterAiRng), ("combatCardSelectionRng", showRng cs.combatCardSelectionRng),
    ("combatCardGenerationRng", showRng cs.combatCardGenerationRng), ("nicheRng", showRng cs.nicheRng),
    ("combatEnergyCostsRng", showRng cs.combatEnergyCostsRng), ("combatOrbsRng", showRng cs.combatOrbsRng),
    ("combatPotionGenerationRng", showRng cs.combatPotionGenerationRng)]
  let prediction := Json.mkObj [
    ("energy", toJson pcs.energy), ("stars", toJson pcs.stars), ("rng", rng),
    ("creatures", Json.mkObj ((cs.allies ++ cs.enemies).map showCreature)),
    ("hand", showPile pcs.piles.hand), ("draw", showPile pcs.piles.draw),
    ("discard", showPile pcs.piles.discard), ("exhaust", showPile pcs.piles.exhaust),
    ("play", showPile pcs.piles.play)]
  return Json.mkObj [("prediction", prediction)]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let response := match predict line with
      | .ok prediction => prediction
      | .error err => Json.mkObj [("status", .str "unsupported"), ("error", .str err)]
    output.putStrLn response.compress
    output.flush
