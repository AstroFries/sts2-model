/-
  Kernel-verified Monster catalog & blueprint well-formedness proofs (110 monsters).
-/
import Sts2Model.Core.SortedList
import Sts2Model.Content.Monsters.Act1
import Sts2Model.Content.Monsters.Act2
import Sts2Model.Content.Monsters.Act3
import Sts2Model.Content.Monsters.Generic
import Sts2Model.Content.Monsters.Underdocks

namespace Sts2Model.Content

open Sts2Model.Core

def monsterGroups : List (List MonsterDef) :=
  [act1MonsterDefs, act2MonsterDefs, act3MonsterDefs, genericMonsterDefs, underdocksMonsterDefs]

def allMonsterDefs : List MonsterDef :=
  monsterGroups.flatten

private theorem act1Monsters_sorted : isStrictlySorted (act1MonsterDefs.map (·.id)) = true := by decide
private theorem act2Monsters_sorted : isStrictlySorted (act2MonsterDefs.map (·.id)) = true := by decide
private theorem act3Monsters_sorted : isStrictlySorted (act3MonsterDefs.map (·.id)) = true := by decide
private theorem genericMonsters_sorted : isStrictlySorted (genericMonsterDefs.map (·.id)) = true := by decide

private theorem underdocksMonsters_sorted : isStrictlySorted (underdocksMonsterDefs.map (·.id)) = true := by decide

theorem allMonsterDefs_length : allMonsterDefs.length = 110 := by decide

theorem allMonsterDefs_nodup : (allMonsterDefs.map (·.id)).Nodup := by
  have h := nodup_flatten_of_sortedDisjoint (monsterGroups.map (fun g => g.map (·.id)))
    (by
      intro p hp
      simp only [monsterGroups, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact act1Monsters_sorted
      · exact act2Monsters_sorted
      · exact act3Monsters_sorted
      · exact genericMonsters_sorted
      · exact underdocksMonsters_sorted)
    (by decide)
  simpa [allMonsterDefs, List.map_flatten] using h

theorem allMonsterDefs_wellFormed : allMonsterDefs.all monsterDefWellFormed = true := by decide

def overgrowthRosterIds : List String :=
  [ "ASSASSIN_RUBY_RAIDER"
  , "AXE_RUBY_RAIDER"
  , "BRUTE_RUBY_RAIDER"
  , "BYGONE_EFFIGY"
  , "BYRDONIS"
  , "CEREMONIAL_BEAST"
  , "CROSSBOW_RUBY_RAIDER"
  , "CUBEX_CONSTRUCT"
  , "EYE_WITH_TEETH"
  , "FLYCONID"
  , "FOGMOG"
  , "FUZZY_WURM_CRAWLER"
  , "INKLET"
  , "KIN_FOLLOWER"
  , "KIN_PRIEST"
  , "LEAF_SLIME_M"
  , "LEAF_SLIME_S"
  , "MAWLER"
  , "NIBBIT"
  , "PHROG_PARASITE"
  , "SHRINKER_BEETLE"
  , "SLITHERING_STRANGLER"
  , "SNAPPING_JAXFRUIT"
  , "TRACKER_RUBY_RAIDER"
  , "TWIG_SLIME_M"
  , "TWIG_SLIME_S"
  , "VANTOM"
  , "VINE_SHAMBLER"
  , "WRIGGLER" ]

theorem overgrowthRosterIds_length : overgrowthRosterIds.length = 29 := by decide

theorem allOvergrowthMonsters_modeled :
    overgrowthRosterIds.all (fun id => allMonsterDefs.any (·.id == id)) = true := by decide

def hiveWave3B1RosterIds : List String :=
  [ "BOWLBUG_EGG"
  , "BOWLBUG_NECTAR"
  , "BOWLBUG_ROCK"
  , "BOWLBUG_SILK"
  , "CHOMPER"
  , "EXOSKELETON"
  , "HUNTER_KILLER"
  , "LOUSE_PROGENITOR"
  , "MYTE"
  , "OVICOPTER"
  , "PARAFRIGHT"
  , "SLUMBERING_BEETLE"
  , "SPINY_TOAD"
  , "THE_INSATIABLE"
  , "THE_OBSCURA"
  , "TOUGH_EGG"
  , "TUNNELER" ]

theorem hiveWave3B1RosterIds_length : hiveWave3B1RosterIds.length = 17 := by decide

theorem allHiveWave3B1Monsters_modeled :
    hiveWave3B1RosterIds.all (fun id => allMonsterDefs.any (·.id == id)) = true := by decide

theorem underdocksMonsterDefs_length : underdocksMonsterDefs.length = 18 := by decide

theorem underdocksWave3A1_wellFormed :
    underdocksMonsterDefs.all monsterDefWellFormed = true := by decide

def hiveRosterIds : List String :=
  [ "BOWLBUG_EGG"
  , "BOWLBUG_NECTAR"
  , "BOWLBUG_ROCK"
  , "BOWLBUG_SILK"
  , "CHOMPER"
  , "CRUSHER"
  , "DECIMILLIPEDE_SEGMENT_BACK"
  , "DECIMILLIPEDE_SEGMENT_FRONT"
  , "DECIMILLIPEDE_SEGMENT_MIDDLE"
  , "ENTOMANCER"
  , "EXOSKELETON"
  , "HUNTER_KILLER"
  , "INFESTED_PRISM"
  , "KNOWLEDGE_DEMON"
  , "LOUSE_PROGENITOR"
  , "MYTE"
  , "OVICOPTER"
  , "PARAFRIGHT"
  , "ROCKET"
  , "SLUMBERING_BEETLE"
  , "SPINY_TOAD"
  , "THE_INSATIABLE"
  , "THE_OBSCURA"
  , "THIEVING_HOPPER"
  , "TOUGH_EGG"
  , "TUNNELER" ]

theorem hiveRosterIds_length : hiveRosterIds.length = 26 := by decide

theorem allHiveMonsters_modeled :
    hiveRosterIds.all (fun id => allMonsterDefs.any (·.id == id)) = true := by decide

theorem hiveRoster_matches_act2 : act2MonsterDefs.map (·.id) = hiveRosterIds := by decide

/-- Underdocks.cs:68–94, including the summoned gremlins and gas bomb. -/
def underdocksRosterIds : List String :=
  [ "CALCIFIED_CULTIST", "CORPSE_SLUG", "DAMP_CULTIST", "FAT_GREMLIN", "FOSSIL_STALKER"
  , "GAS_BOMB", "GREMLIN_MERC", "HAUNTED_SHIP", "LAGAVULIN_MATRIARCH", "LIVING_FOG"
  , "PHANTASMAL_GARDENER", "PUNCH_CONSTRUCT", "SEAPUNK", "SEWER_CLAM", "SKULKING_COLONY"
  , "SLUDGE_SPINNER", "SNEAKY_GREMLIN", "SOUL_FYSH", "TERROR_EEL", "TOADPOLE"
  , "TWO_TAILED_RAT", "WATERFALL_GIANT" ]

theorem allUnderdocksMonsters_modeled :
    underdocksRosterIds.length = 22 ∧ isStrictlySorted underdocksRosterIds = true ∧
    underdocksRosterIds.all (fun id => allMonsterDefs.any (·.id == id)) = true := by decide

/-- Glory.cs:69–91 and FabricatorNormal.cs:19–43, including the two shared constructs. -/
def gloryRosterIds : List String :=
  [ "AEONGLASS", "AXEBOT", "CUBEX_CONSTRUCT", "DEVOTED_SCULPTOR", "FABRICATOR"
  , "FLAIL_KNIGHT", "FROG_KNIGHT", "GLOBE_HEAD", "GUARDBOT", "LIVING_SHIELD"
  , "MAGI_KNIGHT", "MECHA_KNIGHT", "NOISEBOT", "OWL_MAGISTRATE", "PUNCH_CONSTRUCT"
  , "QUEEN", "SCROLL_OF_BITING", "SLIMED_BERSERKER", "SOUL_NEXUS", "SPECTRAL_KNIGHT"
  , "STABBOT", "TEST_SUBJECT", "THE_FORGOTTEN", "THE_LOST", "TORCH_HEAD_AMALGAM"
  , "TURRET_OPERATOR", "ZAPBOT" ]

theorem allGloryMonsters_modeled :
    gloryRosterIds.length = 27 ∧ isStrictlySorted gloryRosterIds = true ∧
    gloryRosterIds.all (fun id => allMonsterDefs.any (·.id == id)) = true ∧
    act3MonsterDefs.map (·.id) =
      gloryRosterIds.filter (fun id => id != "CUBEX_CONSTRUCT" && id != "PUNCH_CONSTRUCT") := by decide

end Sts2Model.Content
