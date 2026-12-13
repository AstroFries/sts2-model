/-
  Act 1 (Overgrowth) full 22-encounter catalog, ActRosterSpec (events, ancients,
  discovery order, boss discovery), bit-exact encounter member generators, and
  kernel-verified catalog/monster consistency proofs.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Acts/Overgrowth.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Encounters/*.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models/ModelDb.cs`
-/
import Sts2Model.Run.Expedition
import Sts2Model.Content.Monsters.Verify
import Sts2Model.Content.Events.Quests
import Sts2Model.Content.Events.Overgrowth
import Sts2Model.Content.Events.SharedA
import Sts2Model.Content.Events.SharedB

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Run

/-- Shared events across all acts in exact `ModelDb.AllSharedEvents` order (`ModelDb.cs:159-180`). -/
def allSharedEvents : List String :=
  [ "BRAIN_LEECH"
  , "CRYSTAL_SPHERE"
  , "DOLL_ROOM"
  , "FAKE_MERCHANT"
  , "MUSEUM_OF_TORTURE"
  , "POTION_COURIER"
  , "RANWID_THE_ELDER"
  , "RELIC_TRADER"
  , "ROOM_FULL_OF_CHEESE"
  , "SELF_HELP_BOOK"
  , "SLIPPERY_BRIDGE"
  , "STONE_OF_ALL_TIME"
  , "SYMBIOTE"
  , "TEA_MASTER"
  , "THE_FUTURE_OF_POTIONS"
  , "THE_LEGENDS_WERE_TRUE"
  , "THIS_OR_THAT"
  , "WAR_HISTORIAN_REPY"
  , "WELCOME_TO_WONGOS" ]

/-- Epoch gates on shared events (`Event1Epoch`, `Event2Epoch`, `Event3Epoch`). -/
def sharedEventEpochGates : List (String × List String) :=
  [ ("EVENT1_EPOCH", ["TRASH_HEAP"])
  , ("EVENT2_EPOCH", ["REFLECTIONS"])
  , ("EVENT3_EPOCH", ["COLORFUL_PHILOSOPHERS"]) ]

/-- Overgrowth act events in exact `Overgrowth.AllEvents` order (`Overgrowth.cs:28-43`). -/
def overgrowthEvents : List String :=
  [ "AROMA_OF_CHAOS"
  , "BYRDONIS_NEST"
  , "DENSE_VEGETATION"
  , "JUNGLE_MAZE_ADVENTURE"
  , "LUMINOUS_CHOIR"
  , "MORPHIC_GROVE"
  , "SAPPHIRE_SEED"
  , "SUNKEN_STATUE"
  , "TABLET_OF_TRUTH"
  , "UNREST_SITE"
  , "WELLSPRING"
  , "WHISPERING_HOLLOW"
  , "WOOD_CARVINGS" ]

/-- All 22 Overgrowth encounters in exact `Overgrowth.GenerateAllEncounters()` order (`Overgrowth.cs:73-97`). -/
def overgrowthEncounters : List EncounterSpec :=
  [ { id := "BYGONE_EFFIGY_ELITE", roomType := .elite, possibleMonsters := ["BYGONE_EFFIGY"] }
  , { id := "BYRDONIS_ELITE", roomType := .elite, possibleMonsters := ["BYRDONIS"] }
  , { id := "CEREMONIAL_BEAST_BOSS", roomType := .boss, possibleMonsters := ["CEREMONIAL_BEAST"] }
  , { id := "CUBEX_CONSTRUCT_NORMAL", roomType := .monster, possibleMonsters := ["CUBEX_CONSTRUCT"] }
  , { id := "FLYCONID_NORMAL", roomType := .monster, tags := [.mushroom, .slimes],
      possibleMonsters := ["FLYCONID", "LEAF_SLIME_M", "TWIG_SLIME_M"] }
  , { id := "FOGMOG_NORMAL", roomType := .monster, possibleMonsters := ["FOGMOG", "EYE_WITH_TEETH"] }
  , { id := "FUZZY_WURM_CRAWLER_WEAK", roomType := .monster, isWeak := true, tags := [.crawler],
      possibleMonsters := ["FUZZY_WURM_CRAWLER"] }
  , { id := "INKLETS_NORMAL", roomType := .monster, possibleMonsters := ["INKLET"] }
  , { id := "MAWLER_NORMAL", roomType := .monster, possibleMonsters := ["MAWLER"] }
  , { id := "NIBBITS_NORMAL", roomType := .monster, possibleMonsters := ["NIBBIT"] }
  , { id := "NIBBITS_WEAK", roomType := .monster, isWeak := true, tags := [.nibbit],
      possibleMonsters := ["NIBBIT"] }
  , { id := "OVERGROWTH_CRAWLERS", roomType := .monster, tags := [.shrinker, .crawler],
      possibleMonsters := ["SHRINKER_BEETLE", "FUZZY_WURM_CRAWLER"] }
  , { id := "PHROG_PARASITE_ELITE", roomType := .elite, possibleMonsters := ["PHROG_PARASITE", "WRIGGLER"] }
  , { id := "RUBY_RAIDERS_NORMAL", roomType := .monster,
      possibleMonsters := ["AXE_RUBY_RAIDER", "ASSASSIN_RUBY_RAIDER", "BRUTE_RUBY_RAIDER",
                           "CROSSBOW_RUBY_RAIDER", "TRACKER_RUBY_RAIDER"] }
  , { id := "SHRINKER_BEETLE_WEAK", roomType := .monster, isWeak := true, tags := [.shrinker],
      possibleMonsters := ["SHRINKER_BEETLE"] }
  , { id := "SLIMES_NORMAL", roomType := .monster, tags := [.slimes],
      possibleMonsters := ["LEAF_SLIME_M", "TWIG_SLIME_M", "LEAF_SLIME_S", "TWIG_SLIME_S"] }
  , { id := "SLIMES_WEAK", roomType := .monster, isWeak := true, tags := [.slimes],
      possibleMonsters := ["LEAF_SLIME_S", "TWIG_SLIME_S", "LEAF_SLIME_M", "TWIG_SLIME_M"] }
  , { id := "SLITHERING_STRANGLER_NORMAL", roomType := .monster, tags := [.jaxfruit, .slimes],
      possibleMonsters := ["SLITHERING_STRANGLER", "SNAPPING_JAXFRUIT", "LEAF_SLIME_M",
                           "TWIG_SLIME_M", "LEAF_SLIME_S", "TWIG_SLIME_S"] }
  , { id := "SNAPPING_JAXFRUIT_NORMAL", roomType := .monster, tags := [.mushroom, .jaxfruit],
      possibleMonsters := ["SNAPPING_JAXFRUIT", "FLYCONID"] }
  , { id := "THE_KIN_BOSS", roomType := .boss, possibleMonsters := ["KIN_FOLLOWER", "KIN_PRIEST"] }
  , { id := "VANTOM_BOSS", roomType := .boss, possibleMonsters := ["VANTOM"] }
  , { id := "VINE_SHAMBLER_NORMAL", roomType := .monster, possibleMonsters := ["VINE_SHAMBLER"] } ]

/-- Complete Act 1 Overgrowth roster specification (`Overgrowth.cs`). -/
def overgrowthActSpec : ActRosterSpec :=
  { actId := "OVERGROWTH"
  , actIndex := 0
  , numberOfWeakEncounters := 3
  , baseNumberOfRooms := 15
  , encounters := overgrowthEncounters
  , bossDiscoveryOrder := ["VANTOM_BOSS", "CEREMONIAL_BEAST_BOSS", "THE_KIN_BOSS"]
  , actEvents := overgrowthEvents
  , sharedEvents := allSharedEvents
  , eventEpochGates := sharedEventEpochGates
  , ancients := [("NEOW", some "NEOW_EPOCH")]
  , firstRunOverrides :=
      { normalEncounters :=
          [ (0, "NIBBITS_WEAK")
          , (1, "SLIMES_WEAK")
          , (2, "SHRINKER_BEETLE_WEAK")
          , (3, "INKLETS_NORMAL")
          , (4, "MAWLER_NORMAL")
          , (5, "RUBY_RAIDERS_NORMAL")
          , (6, "NIBBITS_NORMAL") ]
      , events := [(0, "BYRDONIS_NEST"), (1, "SAPPHIRE_SEED")]
      , eliteEncounters := [(0, "BYRDONIS_ELITE"), (1, "PHROG_PARASITE_ELITE")] } }

def findOvergrowthEncounter (entry : String) : Option EncounterSpec :=
  overgrowthEncounters.find? (·.id == entry)

private def asc8 (asc a b : Nat) : Nat :=
  if asc ≥ 8 then a else b

/-- Exact `(MinInitialHp, MaxInitialHp)` for every Overgrowth encounter monster. -/
def overgrowthMonsterHpRange (entry : String) (asc : Nat) (isDread : Bool) : Option (Nat × Nat) :=
  match entry with
  | "ASSASSIN_RUBY_RAIDER" => some (asc8 asc 19 18, asc8 asc 24 23)
  | "AXE_RUBY_RAIDER"      => some (asc8 asc 21 20, asc8 asc 23 22)
  | "BRUTE_RUBY_RAIDER"    => some (asc8 asc 31 30, asc8 asc 34 33)
  | "BYGONE_EFFIGY"        => let h := asc8 asc 132 127; some (h, h)
  | "BYRDONIS"             => some (asc8 asc 90 81, asc8 asc 90 84)
  | "CEREMONIAL_BEAST"     => let h := asc8 asc 262 252 + (if isDread then 30 else 0); some (h, h)
  | "CROSSBOW_RUBY_RAIDER" => some (asc8 asc 19 18, asc8 asc 22 21)
  | "CUBEX_CONSTRUCT"      => let h := asc8 asc 70 65; some (h, h)
  | "EYE_WITH_TEETH"       => some (6, 6)
  | "FLYCONID"             => some (asc8 asc 51 47, asc8 asc 53 49)
  | "FOGMOG"               => let h := asc8 asc 78 74; some (h, h)
  | "FUZZY_WURM_CRAWLER"   => some (asc8 asc 58 55, asc8 asc 59 57)
  | "INKLET"               => some (asc8 asc 12 11, asc8 asc 18 17)
  | "KIN_FOLLOWER"         => some (asc8 asc 62 58, asc8 asc 63 59)
  | "KIN_PRIEST"           => let h := asc8 asc 199 190; some (h, h)
  | "LEAF_SLIME_M"         => some (asc8 asc 33 32, asc8 asc 36 35)
  | "LEAF_SLIME_S"         => some (asc8 asc 12 11, asc8 asc 16 15)
  | "MAWLER"               => let h := asc8 asc 76 72; some (h, h)
  | "NIBBIT"               => some (asc8 asc 44 42, asc8 asc 48 46)
  | "PHROG_PARASITE"       => some (asc8 asc 66 61, asc8 asc 68 64)
  | "SHRINKER_BEETLE"      => some (asc8 asc 40 38, asc8 asc 42 40)
  | "SLITHERING_STRANGLER" => some (asc8 asc 54 53, asc8 asc 56 55)
  | "SNAPPING_JAXFRUIT"    => some (asc8 asc 34 31, asc8 asc 36 33)
  | "TRACKER_RUBY_RAIDER"  => some (asc8 asc 22 21, asc8 asc 26 25)
  | "TWIG_SLIME_M"         => some (asc8 asc 27 26, asc8 asc 29 28)
  | "TWIG_SLIME_S"         => some (asc8 asc 8 7, asc8 asc 12 11)
  | "VANTOM"               => let h := asc8 asc 183 173; some (h, h)
  | "VINE_SHAMBLER"        => let h := asc8 asc 64 61; some (h, h)
  | _                      => none

private def mkEntry (entry : String) (asc : Nat) (isDread : Bool)
    (openingMove : Option String := none) (slotName : String := "") :
    Except String EncounterSpawnEntry := do
  let some (minHp, maxHp) := overgrowthMonsterHpRange entry asc isDread
    | throw s!"missing HP range for Overgrowth monster: {entry}"
  pure { entry, minHp, maxHp, openingMove, slotName }

private def singleEntry (entry : String) (rng : Rng) (asc : Nat) (isDread : Bool)
    (openingMove : Option String := none) (slotName : String := "") :
    Except String (List EncounterSpawnEntry × Rng) := do
  let e ← mkEntry entry asc isDread openingMove slotName
  pure ([e], rng)

/-- Bit-exact `GenerateMonsters()` implementation for all 22 Overgrowth encounters. -/
def generateOvergrowthEncounterMembers (encounterEntry : String) (rng : Rng)
    (asc : Nat := 0) (isDread : Bool := false) :
    Except String (List EncounterSpawnEntry × Rng) := do
  match encounterEntry with
  | "BYGONE_EFFIGY_ELITE"    => singleEntry "BYGONE_EFFIGY" rng asc isDread
  | "BYRDONIS_ELITE"         => singleEntry "BYRDONIS" rng asc isDread
  | "CEREMONIAL_BEAST_BOSS"  => singleEntry "CEREMONIAL_BEAST" rng asc isDread
  | "CUBEX_CONSTRUCT_NORMAL" => singleEntry "CUBEX_CONSTRUCT" rng asc isDread
  | "FOGMOG_NORMAL"          => singleEntry "FOGMOG" rng asc isDread none "fogmog"
  | "FUZZY_WURM_CRAWLER_WEAK" => singleEntry "FUZZY_WURM_CRAWLER" rng asc isDread
  | "MAWLER_NORMAL"          => singleEntry "MAWLER" rng asc isDread
  | "PHROG_PARASITE_ELITE"   => singleEntry "PHROG_PARASITE" rng asc isDread none "phrog"
  | "SHRINKER_BEETLE_WEAK"   => singleEntry "SHRINKER_BEETLE" rng asc isDread
  | "VANTOM_BOSS"            => singleEntry "VANTOM" rng asc isDread
  | "VINE_SHAMBLER_NORMAL"   => singleEntry "VINE_SHAMBLER" rng asc isDread
  | "NIBBITS_WEAK"           => singleEntry "NIBBIT" rng asc isDread (some "BUTT_MOVE")
  | "NIBBITS_NORMAL" =>
      let e1 ← mkEntry "NIBBIT" asc isDread (some "SLICE_MOVE") "front"
      let e2 ← mkEntry "NIBBIT" asc isDread (some "HISS_MOVE") "back"
      pure ([e1, e2], rng)
  | "INKLETS_NORMAL" =>
      let e1 ← mkEntry "INKLET" asc isDread (some "JAB_MOVE")
      let e2 ← mkEntry "INKLET" asc isDread (some "WHIRLWIND_MOVE")
      let e3 ← mkEntry "INKLET" asc isDread (some "JAB_MOVE")
      pure ([e1, e2, e3], rng)
  | "OVERGROWTH_CRAWLERS" =>
      let e1 ← mkEntry "SHRINKER_BEETLE" asc isDread
      let e2 ← mkEntry "FUZZY_WURM_CRAWLER" asc isDread
      pure ([e1, e2], rng)
  | "SNAPPING_JAXFRUIT_NORMAL" =>
      let e1 ← mkEntry "SNAPPING_JAXFRUIT" asc isDread
      let e2 ← mkEntry "FLYCONID" asc isDread
      pure ([e1, e2], rng)
  | "THE_KIN_BOSS" =>
      let f1 ← mkEntry "KIN_FOLLOWER" asc isDread none "slot1"
      let f2 ← mkEntry "KIN_FOLLOWER" asc isDread none "slot2"
      let p  ← mkEntry "KIN_PRIEST" asc isDread none "leaderSlot"
      if isDread then
        let f3 ← mkEntry "KIN_FOLLOWER" asc isDread none "slot3"
        pure ([f1, f2, f3, p], rng)
      else
        pure ([f1, f2, p], rng)
  | "FLYCONID_NORMAL" =>
      let (slime?, r1) := Rng.nextItem ["LEAF_SLIME_M", "TWIG_SLIME_M"] rng
      let some slime := slime? | throw "empty slime pool"
      let e1 ← mkEntry slime asc isDread
      let e2 ← mkEntry "FLYCONID" asc isDread
      pure ([e1, e2], r1)
  | "RUBY_RAIDERS_NORMAL" =>
      let pool :=
        [ "AXE_RUBY_RAIDER"
        , "ASSASSIN_RUBY_RAIDER"
        , "BRUTE_RUBY_RAIDER"
        , "CROSSBOW_RUBY_RAIDER"
        , "TRACKER_RUBY_RAIDER" ]
      let mut chosen : List String := []
      let mut stream := rng
      for _ in [:3] do
        let avail := pool.filter fun r => !chosen.contains r
        let (pick?, next) := Rng.nextItem avail stream
        let some pick := pick? | throw "empty ruby raider pool"
        chosen := chosen ++ [pick]
        stream := next
      let entries ← chosen.mapM (mkEntry · asc isDread)
      pure (entries, stream)
  | "SLIMES_NORMAL" =>
      let (flag, r1) := rng.nextBool
      let s1 := if flag then "LEAF_SLIME_S" else "TWIG_SLIME_S"
      let s2 := if flag then "TWIG_SLIME_S" else "LEAF_SLIME_S"
      let entries ← ["TWIG_SLIME_M", "LEAF_SLIME_M", s1, s2].mapM (mkEntry · asc isDread)
      pure (entries, r1)
  | "SLIMES_WEAK" =>
      let smalls := ["LEAF_SLIME_S", "TWIG_SLIME_S"]
      let mediums := ["LEAF_SLIME_M", "TWIG_SLIME_M"]
      let (s1?, r1) := Rng.nextItem smalls rng
      let some s1 := s1? | throw "empty small slime pool"
      let rem := smalls.filter (· != s1)
      let (s2?, r2) := Rng.nextItem rem r1
      let some s2 := s2? | throw "empty remaining small slime pool"
      let (m?, r3) := Rng.nextItem mediums r2
      let some m := m? | throw "empty medium slime pool"
      let entries ← [s1, m, s2].mapM (mkEntry · asc isDread)
      pure (entries, r3)
  | "SLITHERING_STRANGLER_NORMAL" =>
      let (kind?, r1) := Rng.nextItem ([0, 1, 2] : List Nat) rng
      let some kind := kind? | throw "empty strangler encounter option pool"
      match kind with
      | 0 =>
          let entries ← ["SNAPPING_JAXFRUIT", "SLITHERING_STRANGLER"].mapM (mkEntry · asc isDread)
          pure (entries, r1)
      | 1 =>
          let (m?, r2) := Rng.nextItem ["LEAF_SLIME_M", "TWIG_SLIME_M"] r1
          let some m := m? | throw "empty medium slime pool"
          let entries ← [m, "SLITHERING_STRANGLER"].mapM (mkEntry · asc isDread)
          pure (entries, r2)
      | _ =>
          let smalls := ["LEAF_SLIME_S", "TWIG_SLIME_S"]
          let (s1?, r2) := Rng.nextItem smalls r1
          let (s2?, r3) := Rng.nextItem smalls r2
          let some s1 := s1? | throw "empty small slime pool"
          let some s2 := s2? | throw "empty small slime pool"
          let entries ← [s1, s2, "SLITHERING_STRANGLER"].mapM (mkEntry · asc isDread)
          pure (entries, r3)
  | other => throw s!"unknown Overgrowth encounter: {other}"

-- ============================================================================
-- Kernel-Verified Overgrowth Encounter & Monster Catalog Invariants
-- ============================================================================

theorem overgrowthEncounters_length : overgrowthEncounters.length = 22 := by decide

theorem overgrowthEncounters_sorted :
    isStrictlySorted (overgrowthEncounters.map (·.id)) = true := by decide

theorem overgrowthEncounters_nodup : (overgrowthEncounters.map (·.id)).Nodup :=
  isStrictlySorted_implies_nodup _ overgrowthEncounters_sorted

theorem overgrowthEncounterCounts :
    overgrowthActSpec.weakEncounters.length = 4 ∧
    overgrowthActSpec.regularEncounters.length = 12 ∧
    overgrowthActSpec.eliteEncounters.length = 3 ∧
    overgrowthActSpec.bossEncounters.length = 3 := by decide

theorem allOvergrowthEncounterMonsters_modeled :
    (overgrowthEncounters.flatMap (·.possibleMonsters)).all
      (fun id => allMonsterDefs.any (·.id == id)) = true := by decide

theorem allOvergrowthEvents_modeled :
    overgrowthEvents.all (fun id => ((questEventEntries ++ overgrowthEventEntries).lookup id).isSome) = true := by
  decide

/-- All 19 `ModelDb.AllSharedEvents` (`ModelDb.cs:159–180`) are modeled in
    `questEventEntries ++ sharedAEventEntries ++ sharedBEventEntries`. -/
theorem allSharedEvents_modeled :
    allSharedEvents.all (fun id =>
      ((questEventEntries ++ sharedAEventEntries ++ sharedBEventEntries).lookup id).isSome) = true := by
  decide

end Sts2Model.Content

namespace Sts2Model.Run

open Sts2Model.Core Sts2Model.Model Sts2Model.Combat
open Sts2Model.Content

/-- Instantiate and enter any Overgrowth encounter inside an active `Expedition`. -/
def Expedition.startOvergrowthEncounter (s : Expedition) (env : EffectEnv)
    (encounterEntry : String) (rewards : List ExpeditionReward := [])
    (defaultBossRewards : List ExpeditionReward := []) : Except String Expedition := do
  let some spec := findOvergrowthEncounter encounterEntry
    | throw s!"unknown Overgrowth encounter: {encounterEntry}"
  let rs := s.nav.runState
  unless rs.currentActIndex == 0 && rs.dominion.isNone do
    throw s!"{encounterEntry} requires standard Overgrowth act 0"
  unless rs.currentRoom == spec.roomType do
    throw s!"{encounterEntry} requires matching room type"
  let [p] := rs.players | throw s!"{encounterEntry} requires one player"
  let encRng := Rng.forEncounter rs.rngSet.seed rs.totalFloors encounterEntry
  let (entries, _) ← generateOvergrowthEncounterMembers encounterEntry encRng rs.ascensionLevel rs.isDread
  let (enemies, niche) ← prepareSpawnEntries env entries rs.rngSet.niche (p.creatureId + 1)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter
    { id := ModelId.mkEncounter encounterEntry, enemies, rewards, defaultBossRewards })

end Sts2Model.Run