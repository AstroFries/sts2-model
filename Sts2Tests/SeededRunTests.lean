import Sts2Model

namespace Sts2Tests.SeededRunTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Replay

-- Native full_recorder.v1, FOOL A0. Compare generated data, not the later visit counters.
private def sampleSeed := "05MF1ERX5VEU"
private def recorded := prepareSeededRun sampleSeed .soloA0 ["FOOL"]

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
  let [seat] := r.party | return false
  return bagDigest r.sharedBag == 12094231766871870095 && bagDigest seat.personalBag == 9440918754739787921

private def recordedStreams : Except String Bool := do
  let r ← recorded
  let initial := RunRngSet.fromNativeSeed 16609357154948683727
  let upfront : Rng := ⟨115, 18400131349330588309, 12192751158284898022, 10506238537935429960, 16098724826518544483⟩
  return r.rngSet == { initial with upfront }

private def normalization : Except String Bool := do
  let r ← prepareSeededRun "  oi\t" .soloA0 ["silent"]
  let canonical ← prepareSeededRun "01" .soloA0 ["SILENT"]
  return r == canonical && r.rngSet.seed == 7985175132151673077 &&
    r.first.rooms.normalEncounters.take 3 == ["NIBBITS_WEAK", "SLIMES_WEAK", "SHRINKER_BEETLE_WEAK"]

private def alternate : Except String Bool := do
  let r ← prepareSeededRun "test" .soloA0 ["DEFECT"]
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
    let s ← prepareSeededRun r.stringSeed .soloA0 [hero]
    let [seat] := s.party | return false
    let [refSeat] := r.party | return false
    let exp ← s.toExpedition {}
    let p := seat.player
    return seat.startingHp == hp && p.gold == 99 && p.characterId.entry == hero &&
      p.deck.getLast?.any (·.modelId.entry == last) && s.nextInstanceId == (if hero == "SILENT" then 13 else 11) &&
      p.relics.map (·.modelId.entry) == [starter] && exp.nativeCharacterPools.any (·.characterId == p.characterId) &&
      s.sharedBag == r.sharedBag && (seat.personalBag == refSeat.personalBag) == (hero == "FOOL") &&
      s.first == r.first && s.second == r.second && s.third == r.third && s.rngSet == r.rngSet

private def neow : Except String Bool := do
  let r ← recorded
  let [seat] := r.party | return false
  let s ← r.toExpedition { points := [⟨⟨3,0⟩, .ancient, [⟨3,1⟩]⟩, ⟨⟨3,1⟩, .monster, []⟩] }
  let v ← s.enterNativeAncient r.first.rooms
  let .ancient (.choosing "NEOW" offers _ _) := v.phase | return false
  let some rewards := (v.nav.rngsFor seat.player.playerId).rewards | return false
  return offers.map (·.entry) == ["LAVA_ROCK", "PHIAL_HOLSTER", "NEOWS_BONES"] && v.currentHp == 77 &&
    v.nav.runState.rngSet == r.rngSet && rewards.counter == 0 && rewards.state.s0 == 13294626903010998300

-- Independent Xoshiro draws in C# GenerateAllEncounters order; not A10 recordings.
private def partyMatrix : Except String Bool := do
  let heroes := ["FOOL", "SILENT", "REGENT", "DEFECT"]
  let vectors : List (Nat × Nat × String × String × String) :=
    [(1, 116, "SHRINKER_BEETLE_WEAK", "QUEEN_BOSS", "AEONGLASS_BOSS"),
     (2, 116, "FUZZY_WURM_CRAWLER_WEAK", "QUEEN_BOSS", "AEONGLASS_BOSS"),
     (3, 121, "SLIMES_WEAK", "TEST_SUBJECT_BOSS", "AEONGLASS_BOSS"),
     (4, 127, "NIBBITS_WEAK", "AEONGLASS_BOSS", "QUEEN_BOSS")]
  vectors.allM fun (n, count, opening, boss, extra) => do
    let standard ← prepareSeededRun sampleSeed .standardA10 (heroes.take n)
    let dread ← prepareSeededRun sampleSeed .dreadA10 (heroes.take n)
    let lengths := [standard.first, standard.second, standard.third].map (·.rooms.normalEncounters.length)
    return standard.profile == .standardA10 && dread.profile == .dreadA10 &&
      { dread with profile := .standardA10 } == standard && standard.rngSet.upfront.counter == count &&
      lengths == (if n == 1 then [15, 14, 13] else [14, 13, 12]) &&
      standard.first.rooms.normalEncounters.head? == some opening &&
      standard.first.rooms.secondBoss.isNone && standard.second.rooms.secondBoss.isNone &&
      standard.third.rooms.boss == some boss && standard.third.rooms.secondBoss == some extra

private def soloA10 : Except String Bool := do
  let base ← recorded
  let high ← prepareSeededRun sampleSeed .standardA10 ["FOOL"]
  let [p] := high.party | return false
  let [before] := base.party | return false
  return high.first == base.first && high.second == base.second &&
    { high.third.rooms with secondBoss := none } == base.third.rooms &&
    high.rngSet == { base.rngSet with upfront := base.rngSet.upfront.nextULong.2 } &&
    p.player.deck.dropLast == before.player.deck && p.player.potions == [none, none] &&
    p.player.deck.getLast?.any (fun c => c.modelId.entry == "ASCENDERS_BANE" && c.keywords.contains .eternal)

-- A5 three-player recording, floor zero. Only use fields common to A5 and A10:
-- the third account is partially unlocked, and A5 has no second boss.
private def recordedSlots : Except String Bool := do
  let r ← prepareSeededRun "FJCF0ZF4J1M1" .standardA10 ["SILENT", "FOOL", "IRONCLAD"]
  let [a, b, _] := r.party | return false
  return r.party.map (·.rngs.rewards.state.s0) ==
      [6904118246954050026, 14006048896321650447, 13786077438254755371] &&
    bagDigest a.personalBag == 17235398265992558339 && bagDigest b.personalBag == 16425327343552965267 &&
    r.party.map (·.player.deck.length) == [13, 11, 11] &&
    r.party.all (fun s => s.player.potions == [none, none] &&
      s.player.deck.getLast?.any (·.modelId.entry == "ASCENDERS_BANE")) &&
    r.first.id == "UNDERDOCKS" && r.first.rooms.boss == some "WATERFALL_GIANT_BOSS" &&
    r.second.rooms.boss == some "THE_INSATIABLE_BOSS" && r.third.rooms.boss == some "AEONGLASS_BOSS"

private def teamOwnership : Except String Bool := do
  let r ← prepareSeededRun "TEST" .dreadA10 ["SILENT", "IRONCLAD", "NECROBINDER", "REGENT"]
  let cards := r.party.flatMap (·.player.deck)
  let ids := cards.map (·.instanceId)
  return r.party.map (·.player.characterId.entry) == ["SILENT", "IRONCLAD", "NECROBINDER", "REGENT"] &&
    r.party.map (·.startingHp) == [70, 80, 66, 75] &&
    (r.party.map (·.player.creatureId)).eraseDups.length == 4 &&
    (r.party.map (·.player.playerId)).eraseDups.length == 4 &&
    ids.eraseDups.length == 46 && ids.all (· < r.nextInstanceId) &&
    r.party.all (fun s => s.player.deck.all (·.ownerId == s.player.playerId) &&
      (s.player.deck.filter (·.cardType == .curse)).length == 1 && s.player.potions == [none, none])

private def repeatedHero : Except String Bool := do
  let r ← prepareSeededRun sampleSeed .dreadA10 ["FOOL", "FOOL"]
  let [a, b] := r.party | return false
  return bagDigest r.sharedBag == 12094231766871870095 &&
    bagDigest a.personalBag == 9440918754739787921 && bagDigest b.personalBag == 9981638729055682921 &&
    a.player.playerId != b.player.playerId && a.player.characterId == b.player.characterId

private def swapSeats : Except String Bool := do
  let r ← prepareSeededRun "TEST" .standardA10 ["SILENT", "FOOL"]
  let t ← prepareSeededRun "TEST" .standardA10 ["FOOL", "SILENT"]
  let [a, b] := r.party | return false
  let [c, d] := t.party | return false
  return r.rngSet == t.rngSet && r.sharedBag == t.sharedBag && r.first == t.first && r.third == t.third &&
    a.rngs == c.rngs && b.rngs == d.rngs && a.rngs != b.rngs &&
    a.player.characterId == d.player.characterId && a.personalBag != d.personalBag &&
    r.first.rooms.normalEncounters.head? == some "TOADPOLES_WEAK" && r.rngSet.upfront.counter == 126

private def profileBoundary : Except String Bool := do
  let solo ← prepareSeededRun "TEST" .standardA10 ["DEFECT"]
  let team ← prepareSeededRun "TEST" .dreadA10 ["DEFECT", "REGENT"]
  return !(solo.toExpedition {}).isOk && !(team.toExpedition {}).isOk &&
    !(prepareSeededRun "TEST" .soloA0 ["DEFECT", "REGENT"]).isOk

private def invalidParty : Bool :=
  [SeededProfile.standardA10, .dreadA10].all fun profile =>
    [[], List.replicate 5 "FOOL", ["IRONCLAD", "UNKNOWN"]].all fun heroes =>
      !(prepareSeededRun sampleSeed profile heroes).isOk

def allSeededRunTests : List (String × Bool) :=
  [ ("seeded_recorded_three_act_queues", recordedRooms.toOption == some true)
  , ("seeded_recorded_shared_personal_bags", recordedBags.toOption == some true)
  , ("seeded_recorded_upfront_and_isolation", recordedStreams.toOption == some true)
  , ("seeded_lobby_normalization", normalization.toOption == some true)
  , ("seeded_underdocks_weak_queue", alternate.toOption == some true)
  , ("seeded_shared_ancient_all_placements", split)
  , ("seeded_six_starters_same_world", starters.toOption == some true)
  , ("seeded_enter_neow_with_slot_zero", neow.toOption == some true)
  , ("seeded_invalid_input", !(prepareSeededRun " " .soloA0 ["FOOL"]).isOk &&
      !(prepareSeededRun "测试" .soloA0 ["FOOL"]).isOk && !(prepareSeededRun "TEST" .soloA0 ["UNKNOWN"]).isOk)
  , ("seeded_a10_dread_all_party_sizes", partyMatrix.toOption == some true)
  , ("seeded_a10_solo_final_boss_draw", soloA10.toOption == some true)
  , ("seeded_three_native_slots", recordedSlots.toOption == some true)
  , ("seeded_dread_deck_ownership", teamOwnership.toOption == some true)
  , ("seeded_repeated_hero_distinct_bags", repeatedHero.toOption == some true)
  , ("seeded_swap_slots_preserves_world", swapSeats.toOption == some true)
  , ("seeded_no_silent_a0_downgrade", profileBoundary.toOption == some true)
  , ("seeded_invalid_party", invalidParty) ]

end Sts2Tests.SeededRunTests
