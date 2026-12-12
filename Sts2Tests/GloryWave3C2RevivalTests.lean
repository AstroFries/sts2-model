/- The two Glory death mechanics differ in identity, RNG usage and phase timing. -/
import Sts2Tests.Fixtures.GloryFixture

namespace Sts2Tests.GloryWave3C2RevivalTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Command Sts2Model.Combat Sts2Model.Content
open Sts2Model.Replay Sts2Tests.Fixtures.GloryFixture

private def axebot := enemy 200 "AXEBOT" 80 "" "front"

private def stockCycle : Bool := Id.run do
  let some opening := turn (combat [axebot] 9) | return false
  let some combo := turn opening | return false
  let replaced := hit combo 80
  let [second] := replaced.hittableEnemies | return false
  let some boot := turn replaced | return false
  let some uppercut := turn boot | return false
  let last := hit uppercut 100 second.id
  let [third] := last.hittableEnemies | return false
  let some finalBoot := turn last | return false
  let dead := hit finalBoot 115 third.id
  return hp opening 382 && power opening 101 "FRAIL_POWER" 2 && power opening 101 "WEAK_POWER" 2 &&
    hp combo 360 && second.id != 200 && second.maxHp == 90 && second.monster.any (·.slotName == "front") &&
    power replaced second.id "STOCK_POWER" 1 && moveIs boot second.id "BOOT_UP_MOVE" &&
    (boot.findCreature second.id).any (·.block == 15) && power boot second.id "STRENGTH_POWER" 4 &&
    hp uppercut 338 && third.id != second.id && third.maxHp == 100 && third.monster.any (·.slotName == "front") &&
    power finalBoot third.id "STOCK_POWER" 0 && power finalBoot third.id "STRENGTH_POWER" 8 &&
    last.nicheRng.any (·.counter == 2) && (checkWinCondition dead (vanillaBehaviorRegistry dead)).2 == .victory

private def stockAllocation : Bool := Id.run do
  let cs := combat [axebot] 8 (multiplayer := true)
  let [replacement] := (hit cs 80).hittableEnemies | return false
  let failed := hit { cs with nicheRng := none } 80
  let .error reason := execEnemyTurnHeadless vanillaEffectEnv failed | return false
  return replacement.maxHp == 216 && failed.hittableEnemies.isEmpty && reason.contains "Niche"

private def subjectForms : Bool := Id.run do
  let cs := combat [enemy 200 "TEST_SUBJECT" 100]
  let some first := turn cs | return false
  let down := hit first 100
  let blocked := applyPower down (vanillaBehaviorRegistry down) (mkWeakPower 2) 200 (Dec.ofNat 2) (some 101)
  let some revived := turn blocked.1 | return false
  let some claw := turn revived | return false
  let some extra := turn claw | return false
  let some finalForm := turn (hit extra 200) | return false
  let protectedHit := hit finalForm 50
  let some lacerate := turn protectedHit | return false
  let some pounce := turn lacerate | return false
  let some growl := turn pounce | return false
  let dead := hit growl 300
  return hp first 380 && intent first "SKULL_BASH_MOVE" && intent down "RESPAWN_MOVE" &&
    blocked.2.isNone && (revived.findCreature 200).any (·.currentHp == 200) &&
    power revived 200 "ENRAGE_POWER" 0 && power revived 200 "PAINFUL_STABS_POWER" 1 &&
    hp claw 350 && hp extra 310 && (piles extra).any (fun p => p.discard.countP (·.modelId.entry == "WOUND") == 7) &&
    (finalForm.findCreature 200).any (fun c => c.currentHp == 300 && c.monster.any (·.shouldDisappearFromDoom)) &&
    power finalForm 200 "ADAPTABLE_POWER" 0 && power finalForm 200 "PAINFUL_STABS_POWER" 0 &&
    (protectedHit.findCreature 200).any (·.currentHp == 299) && hp lacerate 280 && hp pounce 235 &&
    power lacerate 200 "INTANGIBLE_POWER" 0 && power pounce 200 "INTANGIBLE_POWER" 1 &&
    power growl 200 "STRENGTH_POWER" 2 && intent growl "PHASE3_LACERATE_MOVE" &&
    (piles growl).any (fun p => p.discard.countP (·.modelId.entry == "BURN") == 3) &&
    (checkWinCondition dead (vanillaBehaviorRegistry dead)).2 == .victory

private def subjectReplay : Bool := Id.run do
  let cs := combat [enemy 200 "TEST_SUBJECT" 111] 9 (multiplayer := true) (dread := true)
  let some revived := turn (hit cs 111) | return false
  let some first := turn revived | return false
  let .ok wire := Lean.fromJson? (Lean.toJson (encodeCombatSnapshot first)) | return false
  let .ok restored := decodeCombatSnapshot wire | return false
  let some second := turn restored | return false
  let some finalForm := turn (hit second 551) | return false
  return power cs 200 "ENRAGE_POWER" 4 && hp first 356 && hp second 301 &&
    (second.findCreature 102).any (·.currentHp == 301) &&
    (restored.findCreature 200).any (fun c => c.maxHp == 551 && c.monster.any (!·.shouldDisappearFromDoom)) &&
    (finalForm.findCreature 200).any (·.currentHp == 813) && finalForm.nicheRng == cs.nicheRng

def allGloryRevivalTests : List (String × Bool) :=
  [ ("glory_axebot_stock_boot_and_last_kill", stockCycle)
  , ("glory_stock_multiplayer_and_missing_niche", stockAllocation)
  , ("glory_subject_revive_claw_and_nemesis", subjectForms)
  , ("glory_subject_dread_multiplayer_trace", subjectReplay) ]

end Sts2Tests.GloryWave3C2RevivalTests
