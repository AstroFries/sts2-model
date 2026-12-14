import Sts2Model

namespace Sts2Tests.SeededRunTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Replay

-- Native full_recorder.v1, FOOL A0. Compare generated data, not the later visit counters.
private def recorded := prepareSeededRun "05MF1ERX5VEU" "FOOL"

private def digest (ids : List String) := ids.foldl fnv1aString fnvOffsetBasis

private def roomDigest (a : SeededAct) :=
  (a.id, a.rooms.ancient, a.rooms.boss, digest a.rooms.normalEncounters,
   digest a.rooms.eliteEncounters, digest a.rooms.events)

private def recordedRooms : Except String Bool := do
  let r ← recorded
  return [r.first, r.second, r.third].map roomDigest ==
    [("OVERGROWTH", some "NEOW", some "VANTOM_BOSS", 119189963019736456, 8679499470445356243, 18304159116955503405),
     ("HIVE", some "PAEL", some "KAISER_CRAB_BOSS", 11211593657228811130, 1483432140724033342, 4447362527243921072),
     ("GLORY", some "VAKUU", some "QUEEN_BOSS", 10874692565187975872, 17037177284712521607, 64075065934301880)]

private def bagDigest (b : RelicGrabBag) :=
  digest ((b.common ++ b.uncommon ++ b.rare ++ b.shop ++ b.event ++ b.ancient).map (·.entry))

private def recordedBags : Except String Bool := do
  let r ← recorded
  return bagDigest r.sharedBag == 12094231766871870095 && bagDigest r.personalBag == 9440918754739787921

private def recordedStreams : Except String Bool := do
  let r ← recorded
  let initial := RunRngSet.fromNativeSeed 16609357154948683727
  let upfront : Rng := ⟨115, 18400131349330588309, 12192751158284898022, 10506238537935429960, 16098724826518544483⟩
  return r.rngSet == { initial with upfront }

private def normalization : Except String Bool := do
  let r ← prepareSeededRun "  oi\t" "silent"
  let canonical ← prepareSeededRun "01" "SILENT"
  return r == canonical && r.rngSet.seed == 7985175132151673077 &&
    r.first.rooms.normalEncounters.take 3 == ["NIBBITS_WEAK", "SLIMES_WEAK", "SHRINKER_BEETLE_WEAK"]

private def alternate : Except String Bool := do
  let r ← prepareSeededRun "test" "DEFECT"
  return r.first.id == "UNDERDOCKS" && r.first.rooms.ancient == some "NEOW" &&
    r.first.rooms.normalEncounters.take 3 == ["SLUDGE_SPINNER_WEAK", "TOADPOLES_WEAK", "SEAPUNK_WEAK"]

private def split : Bool :=
  -- 10 UpFront draws for the two bags. A shared ancient may also go unused.
  [("01", ["DARV"], []), ("0", [], ["DARV"]), ("TEST", [], [])].all fun (seed, hive, glory) =>
    let rng := (RunRngSet.fromNativeSeed (xxh64String seed)).upfront
    let start := (List.range 10).foldl (fun r _ => r.nextULong.2) rng
    let (a, b, out) := allocateSharedAncients ["DARV"] start
    a == hive && b == glory && out.counter == 13

private def starters : Except String Bool := do
  let r ← recorded
  let cases : List (String × Nat × String × String) :=
    [("IRONCLAD", 80, "BASH", "BURNING_BLOOD"), ("SILENT", 70, "SURVIVOR", "RING_OF_THE_SNAKE"),
     ("DEFECT", 75, "DUALCAST", "CRACKED_CORE"), ("REGENT", 75, "VENERATE", "DIVINE_RIGHT"),
     ("NECROBINDER", 66, "UNLEASH", "BOUND_PHYLACTERY"), ("FOOL", 77, "FOOLISH_SHOT", "SONG_BOW")]
  cases.allM fun (hero, hp, last, starter) => do
    let s ← prepareSeededRun r.stringSeed hero
    return s.startingHp == hp && s.player.gold == 99 && s.player.characterId.entry == hero &&
      s.player.deck.getLast?.any (·.modelId.entry == last) && s.nextInstanceId == (if hero == "SILENT" then 13 else 11) &&
      s.player.relics.map (·.modelId.entry) == [starter] && s.pools.characterId == s.player.characterId &&
      s.sharedBag == r.sharedBag && (s.personalBag == r.personalBag) == (hero == "FOOL") &&
      s.first == r.first && s.second == r.second && s.third == r.third && s.rngSet == r.rngSet

private def neow : Except String Bool := do
  let r ← recorded
  let s := r.toExpedition { points := [⟨⟨3,0⟩, .ancient, [⟨3,1⟩]⟩, ⟨⟨3,1⟩, .monster, []⟩] }
  let v ← s.enterNativeAncient r.first.rooms
  let .ancient (.choosing "NEOW" offers _ _) := v.phase | return false
  let some rewards := (v.nav.rngsFor r.player.playerId).rewards | return false
  return offers.map (·.entry) == ["LAVA_ROCK", "PHIAL_HOLSTER", "NEOWS_BONES"] && v.currentHp == 77 &&
    v.nav.runState.rngSet == r.rngSet && rewards.counter == 0 && rewards.state.s0 == 13294626903010998300

def allSeededRunTests : List (String × Bool) :=
  [ ("seeded_recorded_three_act_queues", recordedRooms.toOption == some true)
  , ("seeded_recorded_shared_personal_bags", recordedBags.toOption == some true)
  , ("seeded_recorded_upfront_and_isolation", recordedStreams.toOption == some true)
  , ("seeded_lobby_normalization", normalization.toOption == some true)
  , ("seeded_underdocks_weak_queue", alternate.toOption == some true)
  , ("seeded_shared_ancient_all_placements", split)
  , ("seeded_six_starters_same_world", starters.toOption == some true)
  , ("seeded_enter_neow_with_slot_zero", neow.toOption == some true)
  , ("seeded_invalid_input", !(prepareSeededRun " " "FOOL").isOk &&
      !(prepareSeededRun "测试" "FOOL").isOk && !(prepareSeededRun "TEST" "UNKNOWN").isOk) ]

end Sts2Tests.SeededRunTests
