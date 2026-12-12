/- Glory Wave 3C-1 behavior through headless card play, intent, and enemy turns. -/
import Sts2Tests.Fixtures.GloryFixture

namespace Sts2Tests.GloryWave3C1Tests

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Combat
open Sts2Model.Content
open Sts2Model.Replay

open Sts2Tests.Fixtures.GloryFixture

private def fabricator := enemy 200 "FABRICATOR" 155 "" "fabricator"

private def assemblyLine : Bool := Id.run do
  let some first := turn (combat [fabricator] 9) | return false
  let some second := turn first | return false
  let some third := turn second | return false
  let [_, stab, guard, stab2] := second.enemies | return false
  return hp first 379 && intent first "FABRICATE_MOVE" && hp second 367 &&
    [stab, guard, stab2].map (·.modelId.entry) == ["STABBOT", "GUARDBOT", "STABBOT"] &&
    [stab, guard, stab2].map (·.maxHp) == [20, 21, 24] &&
    [stab, guard, stab2].map (fun c => c.monster.map (·.slotName)) == [some "bot1", some "bot2", some "bot3"] &&
    [stab, guard, stab2].all (fun c => (c.getPower (ModelId.mkPower "MINION_POWER")).any
      (fun p => p.amount == 1 && p.applierId == some 200)) &&
    intent second "DISINTEGRATE_MOVE" && hp third 330 && power third 101 "FRAIL_POWER" 2 &&
    (third.findCreature 200).any (·.block == 15) && (third.nicheRng.map (·.counter) == some 3) &&
    third.monsterAiRng.map (·.counter) == some 5 && third.monsterAiRng == second.monsterAiRng

private def exclusionAfterDeath : Bool := Id.run do
  let some first := turn (combat [fabricator] 9 1) | return false
  let [_, stab] := first.enemies | return false
  let dead := hit first 50 stab.id
  let .ok wire := Lean.fromJson? (Lean.toJson (encodeCombatSnapshot dead)) | return false
  let .ok restored := decodeCombatSnapshot wire | return false
  let some next := turn restored | return false
  let [_, zap] := next.enemies.filter Creature.isAlive | return false
  unless restored.shuffleRng == dead.shuffleRng && restored.monsterAiRng == dead.monsterAiRng do return false
  return stab.modelId.entry == "STABBOT" && zap.modelId.entry == "ZAPBOT" &&
    (restored.findCreature 200).any (fun c => c.monster.any (·.lastSpawned == some "STABBOT")) &&
    zap.monster.any (·.slotName == "bot1") && hp next 358 &&
    power next zap.id "HIGH_VOLTAGE_POWER" 2 && power next zap.id "STRENGTH_POWER" 2 &&
    next.monsterAiRng.map (·.counter) == some 5 && next.nicheRng.map (·.counter) == some 2

private def spawnFailures : Bool := Id.run do
  let cs := combat [fabricator]
  let some planned := (prepareEnemyIntents vanillaEffectEnv cs).toOption | return false
  let invalid := planned.updateCreature 200 fun c =>
    { c with monster := c.monster.map fun m => { m with lastSpawned := some "UNKNOWN" } }
  return (turn { cs with monsterAiRng := none }).isNone &&
    (turn { planned with monsterAiRng := none }).isNone &&
    (turn { planned with nicheRng := none }).isNone && (turn invalid).isNone

private def zapAndStab : Bool := Id.run do
  let some first := turn (combat [enemy 200 "ZAPBOT" 20, enemy 201 "STABBOT" 21]) | return false
  let some second := turn first | return false
  return hp first 375 && hp second 348 && power first 101 "FRAIL_POWER" 1 &&
    power first 200 "STRENGTH_POWER" 2 && power second 200 "STRENGTH_POWER" 4 &&
    power second 201 "STRENGTH_POWER" 0

private def noise : Bool := Id.run do
  let cs := combat [enemy 200 "NOISEBOT" 20] 0 0 true
  let some next := turn cs | return false
  let missing := { vanillaEffectEnv with cardFactory := fun _ _ _ => none }
  let isDazed := fun (c : CardInstance) => c.modelId.entry == "DAZED"
  return next.players.all (fun p => p.combatState.any fun pc =>
      pc.piles.discard.countP isDazed == 1 && (pc.piles.hand ++ pc.piles.draw).countP isDazed == 1) &&
    next.shuffleRng.map (·.counter) == some 2 && (turn { cs with shuffleRng := none }).isNone &&
    (execEnemyTurnHeadless missing cs).toOption.isNone

private def frogCharge : Bool := Id.run do
  let start := fun hp => combat [{ enemy 200 "FROG_KNIGHT" 199 with currentHp := hp }] 9
  let some boundary := ((turn (start 99)).bind turn).bind turn | return false
  let some lash := turn (start 98) | return false
  let some buff := (turn lash).bind turn | return false
  let some charged := turn buff | return false
  let some again := ((turn charged).bind turn).bind turn | return false
  return intent boundary "TONGUE_LASH" && hp lash 386 && power lash 101 "FRAIL_POWER" 2 &&
    power lash 200 "PLATING_POWER" 19 && intent buff "BEETLE_CHARGE" &&
    hp charged 318 && intent again "TONGUE_LASH" && power again 200 "STRENGTH_POWER" 10

private def rampart : Bool := Id.run do
  let some team := turn (combat [enemy 200 "LIVING_SHIELD" 65, enemy 201 "TURRET_OPERATOR" 50] 9 0 true)
    | return false
  let some alone := turn (hit team 150 201) | return false
  let some smash := turn alone | return false
  return power team 200 "RAMPART_POWER" 60 && (team.findCreature 201).any (·.block == 60) &&
    (team.findCreature 200).any (·.block == 0) && intent team "SHIELD_SLAM_MOVE" &&
    hp alone 368 && intent alone "SMASH_MOVE" && hp smash 350 && intent smash "SMASH_MOVE" &&
    power smash 200 "STRENGTH_POWER" 3

private def mechaCycle : Bool := Id.run do
  let some charge := turn (combat [enemy 200 "MECHA_KNIGHT" 300] 9) | return false
  let some flame := turn charge | return false
  let some hand := (piles flame).map (·.hand) | return false
  let some wind := turn flame | return false
  let some cleave := turn wind | return false
  let some loop := turn cleave | return false
  return hp charge 370 && power charge 200 "ARTIFACT_POWER" 3 && hp flame 358 &&
    hand.countP (·.modelId.entry == "BURN") == 4 && (wind.findCreature 200).any (·.block == 15) &&
    power wind 200 "STRENGTH_POWER" 5 && hp cleave 305 && hp loop 288 &&
    moveIs loop 200 "FLAMETHROWER_MOVE"

private def berserker : Bool := Id.run do
  let some start := turn (combat [enemy 200 "SLIMED_BERSERKER" 230] 9) | return false
  let some discard := (piles start).map (·.discard) | return false
  let some hits := turn start | return false
  let some hug := turn hits | return false
  let some smother := turn hug | return false
  let some weak := (hug.findCreature 101).bind (·.getPower (ModelId.mkPower "WEAK_POWER")) | return false
  return discard.countP (·.modelId.entry == "SLIMED") == 10 && hp hits 380 &&
    weak.amount == 3 && weak.applierId.isNone && power hug 200 "STRENGTH_POWER" 3 && hp smother 344

private def soulNexus : Bool := Id.run do
  let cs := combat [enemy 200 "SOUL_NEXUS" 254] 9
  let some first := turn cs | return false
  let some drain := turn first | return false
  let some whirl := turn drain | return false
  return hp first 369 && intent first "DRAIN_LIFE_MOVE" && hp drain 350 &&
    power drain 101 "WEAK_POWER" 2 && power drain 101 "VULNERABLE_POWER" 2 &&
    intent drain "MAELSTROM_MOVE" && hp whirl 310 && intent whirl "SOUL_BURN_MOVE" &&
    whirl.monsterAiRng.map (·.counter) == some 3 && (turn { cs with monsterAiRng := none }).isNone

private def lostAndForgotten : Bool := Id.run do
  let cs := combat [enemy 200 "THE_LOST" 110, enemy 201 "THE_FORGOTTEN" 111] 9
  let some theft := turn cs | return false
  let some attacks := turn theft | return false
  let some twice := turn attacks | return false
  let lost := hit twice 200
  let forgotten := hit twice 200 201
  return power theft 101 "STRENGTH_POWER" (-2) && power theft 101 "DEXTERITY_POWER" (-2) &&
    (theft.findCreature 201).any (·.block == 8) && hp attacks 369 &&
    (twice.findCreature 201).any (·.block == 10) &&
    power lost 101 "STRENGTH_POWER" 0 && power lost 101 "DEXTERITY_POWER" (-4) &&
    power forgotten 101 "DEXTERITY_POWER" 0 && power forgotten 101 "STRENGTH_POWER" (-4)

private def artifactAndRefund : Bool := Id.run do
  let cs := combat [enemy 200 "THE_LOST" 110, enemy 201 "GUARDBOT" 18] 0 0 true
  let (shielded, _) := applyPower cs (vanillaBehaviorRegistry cs) (mkArtifactPower 1) 101 Dec.one (some 101)
  let (ready, _) := applyPower shielded (vanillaBehaviorRegistry shielded) (mkStrengthPower 2)
    102 (Dec.ofNat 2) (some 102)
  let some theft := turn ready | return false
  let .ok wire := Lean.fromJson? (Lean.toJson (encodeCombatSnapshot theft)) | return false
  let .ok restored := decodeCombatSnapshot wire | return false
  let dead := hit restored 200
  return power theft 101 "ARTIFACT_POWER" 0 && power theft 101 "STRENGTH_POWER" 0 &&
    power theft 102 "STRENGTH_POWER" 0 && power theft 200 "STRENGTH_POWER" 2 &&
    power dead 101 "STRENGTH_POWER" 0 && power dead 102 "STRENGTH_POWER" 2

def allGloryWave3C1Tests : List (String × Bool) :=
  [ ("glory_fabricator_order_guard_and_capacity", assemblyLine)
  , ("glory_fabricator_reuses_slot_after_snapshot", exclusionAfterDeath)
  , ("glory_fabricator_requires_rng_and_known_spawn", spawnFailures)
  , ("glory_zap_and_stab_side_end", zapAndStab)
  , ("glory_noise_dazed_per_player", noise)
  , ("glory_frog_charge_strict_half_once", frogCharge)
  , ("glory_rampart_scaling_and_last_survivor", rampart)
  , ("glory_mecha_burn_and_cleave", mechaCycle)
  , ("glory_berserker_ichor_to_smother", berserker)
  , ("glory_soul_nexus_nonrepeating_intents", soulNexus)
  , ("glory_possess_cumulative_independent_refunds", lostAndForgotten)
  , ("glory_possess_artifact_and_zero_stack", artifactAndRefund) ]

end Sts2Tests.GloryWave3C1Tests
