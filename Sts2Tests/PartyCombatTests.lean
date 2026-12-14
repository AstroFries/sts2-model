import Sts2Model

namespace Sts2Tests.PartyCombatTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Combat
open Sts2Model.Hook Sts2Model.Command

private def env := vanillaEffectEnv

private def room (n : Nat) (mode : SeededProfile) : Except String PartyRun := do
  let r ← prepareSeededRun "FJCF0ZF4J1M1" mode (["SILENT","FOOL","IRONCLAD","DEFECT"].take n)
  let mut s ← r.begin
  for i in [:n] do
    s ← s.choose env i (.chooseAncientRelic (if i == 0 && n == 1 then 1 else 0))
    s ← s.choose env i .leaveRoom
  let c :: _ ← s.nav.travelable vanillaRunRelicRegistry | throw "missing fork"
  travelParty s (List.replicate n c)

private def first (n : Nat) (mode : SeededProfile) : Except String PartyBattle := do
  startPartyCombat (← room n mode)

private def hand (b : PartyBattle) (slot : Nat) : Except String (List CardInstance) := do
  let some pcs := b.combat.players[slot]?.bind (·.combatState) | throw "missing player"
  return pcs.piles.hand

private def scaling (n : Nat) (mode : SeededProfile) (hp : List Nat) (block : Nat) :
    Except String Bool := do
  let b ← first n mode
  let cs := b.combat
  let e :: _ := cs.enemies | throw "missing enemy"
  let reg := vanillaBehaviorRegistry cs
  let (after,_) := gainBlock cs reg e.id (Dec.ofNat 10) DamageProps.card
  let (flat,_) := gainBlock cs reg e.id (Dec.ofNat 10) DamageProps.cardUnpowered
  let clones := cs.players.flatMap fun p => p.combatState.toList.flatMap (·.piles.allCards)
  let originals := cs.players.flatMap (·.deck)
  let ids := (originals ++ clones).map (·.instanceId)
  return cs.players.length == n && (cs.allies.filter Creature.isPlayer).length == n &&
    ids.eraseDups == ids && cs.enemies.map (·.maxHp) == hp &&
    cs.nicheRng.map (·.counter) == some hp.length &&
    (after.findCreature e.id).any (·.block == e.block + block) &&
    (flat.findCreature e.id).any (·.block == e.block + 10) &&
    cs.runModels.contains multiplayerScalingId == decide (n > 1) &&
    cs.dominion == b.run.nav.runState.dominion &&
    clones.countP (·.modelId.entry == "BECKON") == (if mode == .dreadA10 && n == 1 then 1 else 0) &&
    (mode != .dreadA10 || n != 2 || cs.enemies.all (fun c => c.getPowerAmount (ModelId.mkPower "EXPLOSIVE_POWER") == 3))

private def endOrder : Except String Bool := do
  let b ← first 2 .standardA10
  let x ← b.act env 1 .endTurn
  let y ← x.act env 1 .undoEndTurn
  let z ← y.act env 0 .endTurn
  let t ← z.act env 1 .endTurn
  return (PartyBattle.act { b with combat.shuffleRng := none } env 0 .endTurn).toOption.isNone &&
    (x.act env 1 .endTurn).toOption.isNone && (y.act env 1 .undoEndTurn).toOption.isNone &&
    y.combat.allies == b.combat.allies && z.combat.roundNumber == b.combat.roundNumber &&
    t.combat.roundNumber == b.combat.roundNumber + 1 && t.queues.nextActionId == 4 &&
    t.combat.turnReady.isEmpty && t.queues.queues.all (·.actions.isEmpty) &&
    t.combat.allies.all (fun p => b.combat.allies.any fun a => a.id == p.id && a.currentHp > p.currentHp)

private def withDominion (entry : String) : Except String PartyBattle := do
  let r ← room 2 .dreadA10
  startPartyCombat { r with nav.runState.dominion := some (ModelId.mkDominion entry) }

private def opening : Except String Bool := do
  let s ← withDominion "KNOWLEDGE_DEMON_DOMINION"
  let [(_,a),(_,b)] := s.pending | throw "expected two independent opening choices"
  let x ← s.act env 1 (.answerCardChoice 2 0 (.index 1))
  let [(_,remaining)] := x.pending | throw "missing first choice"
  let y ← x.act env 0 (.answerCardChoice 1 0 (.index 0))
  return a.chooser == 1 && b.chooser == 2 && remaining.chooser == 1 &&
    (s.act env 1 (.answerCardChoice 1 0 (.index 0))).toOption.isNone &&
    (x.act env 1 (.answerCardChoice 2 0 (.index 1))).toOption.isNone && y.pending.isEmpty &&
    !(← hand x 1).isEmpty && (← hand x 0).isEmpty && y.queues.nextActionId == 4 &&
    y.sync.recordedChoices == [(2,0,.index 1),(1,0,.index 0)] &&
    y.combat.allies.any (fun c => c.playerId == some 1 && c.getPowerAmount (ModelId.mkPower "SLOTH_POWER") == 3) &&
    y.combat.allies.any (fun c => c.playerId == some 2 && c.hasPower (ModelId.mkPower "AMNESIA_POWER"))

private def sharedFight : Except String Bool := do
  let s ← (← prepareSeededRun "FJCF0ZF4J1M1" .dreadA10 ["SILENT","FOOL"]).begin
  let mut cur := s
  for i in [:2] do
    cur ← cur.choose env i (.chooseAncientRelic 0)
    cur ← cur.choose env i .leaveRoom
  let other ← prepareSeededRun "05MF1ERX5VEU" .standardA10 ["SILENT","FOOL"]
  let updated := { cur with
    nav.actMap := linearActMap [.unknown], rooms.events := ["BRAIN_LEECH","DENSE_VEGETATION"]
    nav.runState.rngSet.unknownMap := other.rngSet.unknownMap }
  let event ← travelParty updated [⟨3,1⟩,⟨3,1⟩]
  let rest ← event.sharedEvent env [(1,none),(1,none)]
  let fight ← rest.sharedEvent env [(0,none),(0,none)]
  let b ← startPartyCombat fight
  return fight.encounter == some "DENSE_VEGETATION_EVENT_ENCOUNTER" &&
    fight.nav.runState.rngSet.niche.counter == rest.nav.runState.rngSet.niche.counter + 4 &&
    b.combat.nicheRng == some fight.nav.runState.rngSet.niche && b.combat.enemies.length == 4 &&
    b.combat.enemies.all (fun e => e.maxHp ≥ 39 && e.maxHp ≤ 48) && b.run.allAt .combat

private def interleaved : Except String Bool := do
  let b ← first 2 .standardA10
  let some card := (← hand b 0).find? (·.modelId.entry == "SURVIVOR") | throw "missing Survivor"
  let some atk := (← hand b 1).find? (·.modelId.entry == "STRIKE_FOOL") | throw "missing strike"
  let paused ← b.act env 0 (.playCard card.instanceId)
  let [(id,c)] := paused.pending | throw "missing discard"
  let target :: _ := c.candidates | throw "no discard options"
  let hit ← paused.act env 1 (.playCard atk.instanceId (some 104))
  let next ← hit.act env 0 (.answerCardChoice 1 c.choiceId (.cards [target]))
  return id == 0 && c.choiceId == 0 && paused.sync.getChoiceId 1 == 1 && paused.sync.getChoiceId 2 == 0 &&
    (paused.act env 0 .endTurn).toOption.isNone &&
    (paused.act env 1 (.playCard atk.instanceId (some 101))).toOption.isNone &&
    (hit.act env 0 (.answerCardChoice 1 c.choiceId (.cards [atk.instanceId]))).toOption.isNone &&
    next.queues.nextActionId == 3 && next.queues.queues.all (·.actions.isEmpty) && next.pending.isEmpty &&
    (next.combat.findCreature 104).any (·.currentHp < 50) && (next.combat.findCreature 103).any (·.currentHp == 50) &&
    (next.combat.findCreature 101).any (·.block == 8) &&
    !(← hand next 0).any (·.instanceId == target) && (← hand next 1).length == 4

private def down : Except String Bool := do
  let mut b ← first 2 .dreadA10
  for _ in [:5] do
    b ← b.act env 0 .endTurn
    b ← b.act env 1 .endTurn
  let lost ← b.act env 1 .endTurn
  return b.outcome == .ongoing && b.combat.allies.map (·.currentHp) == [0,12] &&
    b.combat.turnReady.any (fun r => r.playerId == 1 && r.readyToEnd && !r.canBackOut) &&
    (b.act env 0 .undoEndTurn).toOption.isNone && (b.act env 0 .endTurn).toOption.isNone &&
    lost.outcome == .defeat && lost.combat.allies.all Creature.isDead && !lost.queues.isInCombat &&
    (lost.act env 1 .endTurn).toOption.isNone

private def revive : Except String Bool := do
  let b ← first 2 .standardA10
  let some atk := (← hand b 1).find? (·.modelId.entry == "STRIKE_FOOL") | throw "missing strike"
  let injured := b.combat.updateCreature 101 fun c => { c with currentHp := 0 }
  let last := { injured with enemies := injured.enemies.take 1 |>.map fun c => { c with currentHp := 1 } }
  let won ← PartyBattle.act { b with combat := last } env 1 (.playCard atk.instanceId (some 103))
  return won.outcome == .victory && !won.queues.isInCombat &&
    (won.combat.findCreature 101).any (·.currentHp == 1) && won.combat.players.all (·.isActiveForHooks)

private def powers : Except String Bool := do
  let b ← withDominion "KAISER_CRAB_DOMINION"
  let e :: _ := b.combat.enemies | throw "no enemies"
  let id := ModelId.mkPower "PLATING_POWER"
  let (stacked,_) := applyPower b.combat (env.behaviorReg b.combat)
    (mkGenPower "PLATING_POWER" .buff .counter .none false) e.id (Dec.ofNat 2) none
  let queen ← withDominion "QUEEN_DOMINION"
  let t ← (← queen.act env 0 .endTurn).act env 1 .endTurn
  return e.getPowerAmount id == 21 && (stacked.findCreature e.id).any (·.getPowerAmount id == 23) &&
    queen.combat.allies.all (fun p => p.getPowerAmount (ModelId.mkPower "YOU_ARE_MINE_POWER") == 3) &&
    t.combat.allies.all (fun p => !p.hasPower (ModelId.mkPower "YOU_ARE_MINE_POWER") &&
      p.getPowerAmount (ModelId.mkPower "WEAK_POWER") == 3)

private def finalBoss : Except String Bool := do
  let r ← room 3 .standardA10
  let r := { r with
             actId := "GLORY", nav.runState.currentActIndex := 2,
             nav.runState.currentRoom := .boss, encounter := some "QUEEN_BOSS" }
  let b ← startPartyCombat r
  let e :: _ := b.combat.enemies | throw "missing boss"
  let (cs,_) := gainBlock b.combat (env.behaviorReg b.combat) e.id (Dec.ofNat 10) DamageProps.card
  return (cs.findCreature e.id).any (·.block == e.block + 39) &&
    (startPartyCombat { r with encounter := some "TOADPOLES_WEAK" }).toOption.isNone &&
    (startPartyCombat { r with nav.runState.dominion := some (ModelId.mkDominion "UNKNOWN") }).toOption.isNone

def allPartyCombatTests : List (String × Bool) :=
  [ ("party_standard_solo", scaling 1 .standardA10 [27,28] 10)
  , ("party_dread_solo_beckon", scaling 1 .dreadA10 [27,28] 10)
  , ("party_two_enemy_hp_and_block", scaling 2 .standardA10 [50,50] 20)
  , ("party_explosive_dominion", scaling 2 .dreadA10 [50,50] 20)
  , ("party_three_enemy_hp_and_block", scaling 3 .standardA10 [75,75] 33)
  , ("party_four_dread_enemy_hp_and_block", scaling 4 .dreadA10 [118,123] 44)
  , ("party_end_undo_and_last_ready", endOrder)
  , ("party_dominion_reservations", opening)
  , ("party_shared_event_fight_once", sharedFight)
  , ("party_discard_while_peer_targets", interleaved)
  , ("party_downed_player_and_defeat", down)
  , ("party_victory_revives_downed", revive)
  , ("party_first_application_and_queen", powers)
  , ("party_final_act_boss", finalBoss) ]
    |>.map fun (name,result) => (name,result.toOption == some true)

end Sts2Tests.PartyCombatTests
