/- Act 2. Encounter order, tags, workers and slot names follow Hive.cs and Models.Encounters. -/
import Sts2Model.Content.Encounters.Overgrowth
import Sts2Model.Content.Events.Hive

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Run

def hiveEncounters : List EncounterSpec :=
  [ { id := "BOWLBUGS_NORMAL", roomType := .monster, tags := [.workers],
      possibleMonsters := ["BOWLBUG_EGG", "BOWLBUG_SILK", "BOWLBUG_NECTAR", "BOWLBUG_ROCK"] }
  , { id := "BOWLBUGS_WEAK", roomType := .monster, isWeak := true, tags := [.workers],
      possibleMonsters := ["BOWLBUG_EGG", "BOWLBUG_NECTAR", "BOWLBUG_ROCK"] }
  , { id := "CHOMPERS_NORMAL", roomType := .monster, tags := [.chomper], possibleMonsters := ["CHOMPER"] }
  , { id := "DECIMILLIPEDE_ELITE", roomType := .elite,
      possibleMonsters := ["DECIMILLIPEDE_SEGMENT_FRONT", "DECIMILLIPEDE_SEGMENT_MIDDLE", "DECIMILLIPEDE_SEGMENT_BACK"] }
  , { id := "ENTOMANCER_ELITE", roomType := .elite, possibleMonsters := ["ENTOMANCER"] }
  , { id := "EXOSKELETONS_NORMAL", roomType := .monster, tags := [.exoskeletons],
      possibleMonsters := ["EXOSKELETON"] }
  , { id := "EXOSKELETONS_WEAK", roomType := .monster, isWeak := true, tags := [.exoskeletons],
      possibleMonsters := ["EXOSKELETON"] }
  , { id := "HUNTER_KILLER_NORMAL", roomType := .monster, possibleMonsters := ["HUNTER_KILLER"] }
  , { id := "KAISER_CRAB_BOSS", roomType := .boss,
      possibleMonsters := ["CRUSHER", "ROCKET"] }
  , { id := "INFESTED_PRISMS_ELITE", roomType := .elite, possibleMonsters := ["INFESTED_PRISM"] }
  , { id := "KNOWLEDGE_DEMON_BOSS", roomType := .boss, possibleMonsters := ["KNOWLEDGE_DEMON"] }
  , { id := "LOUSE_PROGENITOR_NORMAL", roomType := .monster, possibleMonsters := ["LOUSE_PROGENITOR"] }
  , { id := "MYTES_NORMAL", roomType := .monster, possibleMonsters := ["MYTE"] }
  , { id := "OVICOPTER_NORMAL", roomType := .monster,
      possibleMonsters := ["OVICOPTER", "TOUGH_EGG"] }
  , { id := "SLUMBERING_BEETLE_NORMAL", roomType := .monster, tags := [.workers],
      possibleMonsters := ["BOWLBUG_ROCK", "SLUMBERING_BEETLE", "BOWLBUG_SILK"] }
  , { id := "SPINY_TOAD_NORMAL", roomType := .monster, possibleMonsters := ["SPINY_TOAD"] }
  , { id := "THE_INSATIABLE_BOSS", roomType := .boss, possibleMonsters := ["THE_INSATIABLE"] }
  , { id := "THE_OBSCURA_NORMAL", roomType := .monster,
      possibleMonsters := ["THE_OBSCURA", "PARAFRIGHT"] }
  , { id := "THIEVING_HOPPER_WEAK", roomType := .monster, isWeak := true, tags := [.thieves],
      possibleMonsters := ["THIEVING_HOPPER"] }
  , { id := "TUNNELER_WEAK", roomType := .monster, isWeak := true, tags := [.burrower],
      possibleMonsters := ["TUNNELER"] } ]

def hiveActSpec : ActRosterSpec :=
  { actId := "HIVE", actIndex := 1, numberOfWeakEncounters := 2, baseNumberOfRooms := 14
  , encounters := hiveEncounters
  , bossDiscoveryOrder := ["THE_INSATIABLE_BOSS", "KNOWLEDGE_DEMON_BOSS", "KAISER_CRAB_BOSS"]
  , actEvents :=
      ["AMALGAMATOR", "BUGSLAYER", "COLORFUL_PHILOSOPHERS", "COLOSSAL_FLOWER",
       "FIELD_OF_MAN_SIZED_HOLES", "INFESTED_AUTOMATON", "LOST_WISP", "SPIRIT_GRAFTER",
       "THE_LANTERN_KEY", "ZEN_WEAVER"]
  , sharedEvents := allSharedEvents, eventEpochGates := sharedEventEpochGates
  , ancients := [("OROBAS", some "OROBAS_EPOCH"), ("PAEL", none), ("TEZCATARA", none)] }

def findHiveEncounter (entry : String) : Option EncounterSpec :=
  hiveEncounters.find? (·.id == entry)

/-- Initial HP before AfterAddedToRoom, including The Insatiable's Dread bonus. -/
def hiveMonsterHpRange (entry : String) (asc : Nat) (isDread : Bool) : Option (Nat × Nat) :=
  let range := fun (lo hi toughLo toughHi : Nat) => some (if asc ≥ 8 then (toughLo, toughHi) else (lo, hi))
  let fixed := fun (base tough : Nat) => range base base tough tough
  match entry with
  | "BOWLBUG_EGG" => range 21 22 23 24
  | "BOWLBUG_NECTAR" => range 35 38 36 39
  | "BOWLBUG_ROCK" => range 45 48 46 49
  | "BOWLBUG_SILK" => range 40 43 41 44
  | "CHOMPER" => range 60 64 63 67
  | "CRUSHER" => fixed 209 219
  | "DECIMILLIPEDE_SEGMENT_BACK" | "DECIMILLIPEDE_SEGMENT_FRONT" | "DECIMILLIPEDE_SEGMENT_MIDDLE" => range 40 46 46 52
  | "ENTOMANCER" => fixed 145 165
  | "EXOSKELETON" => range 24 28 26 30
  | "HUNTER_KILLER" => fixed 121 126
  | "INFESTED_PRISM" => fixed 161 171
  | "KNOWLEDGE_DEMON" => fixed 379 399
  | "LOUSE_PROGENITOR" => range 134 136 138 141
  | "MYTE" => range 61 67 64 69
  | "OVICOPTER" => range 124 130 126 132
  | "PARAFRIGHT" => fixed 21 21
  | "ROCKET" => fixed 199 209
  | "SLUMBERING_BEETLE" => fixed 86 89
  | "SPINY_TOAD" => range 116 119 121 124
  | "THE_INSATIABLE" =>
      let bonus := if isDread then 20 else 0
      fixed (321 + bonus) (341 + bonus)
  | "THE_OBSCURA" => fixed 123 129
  | "THIEVING_HOPPER" => fixed 79 84
  | "TOUGH_EGG" => range 14 18 15 19
  | "TUNNELER" => fixed 87 92
  | _ => none

private def generateMembers (spec : EncounterSpec) (rng : Rng) (asc : Nat) (isDread : Bool) :
    Except String (List EncounterSpawnEntry × Rng) := do
  let member := fun (entry slotName : String) (openingMove : Option String) => do
    let some (minHp, maxHp) := hiveMonsterHpRange entry asc isDread
      | throw s!"missing Hive HP range: {entry}"
    pure ({ entry, minHp, maxHp, openingMove, slotName } : EncounterSpawnEntry)
  match spec.id with
  | "BOWLBUGS_NORMAL" =>
      let workers := ["BOWLBUG_EGG", "BOWLBUG_SILK", "BOWLBUG_NECTAR"]
      let (some first, next) := Rng.nextItem workers rng | throw "missing first worker"
      let (some last, next) := Rng.nextItem (workers.erase first) next | throw "missing second worker"
      return ([← member "BOWLBUG_ROCK" "first" none, ← member first "middle" none, ← member last "last" none], next)
  | "BOWLBUGS_WEAK" =>
      let (some bug, next) := Rng.nextItem ["BOWLBUG_EGG", "BOWLBUG_NECTAR"] rng | throw "missing weak worker"
      return ([← member "BOWLBUG_ROCK" "odd" none, ← member bug "even" none], next)
  | "CHOMPERS_NORMAL" =>
      return ([← member "CHOMPER" "" none, ← member "CHOMPER" "" (some "SCREECH_MOVE")], rng)
  | "DECIMILLIPEDE_ELITE" =>
      let (start, next) := rng.nextInt 3
      let parts ← spec.possibleMonsters.zipIdx.mapM fun (entry, i) =>
        let move := match (start + i) % 3 with
          | 0 => "WRITHE_MOVE"
          | 1 => "BULK_MOVE"
          | _ => "CONSTRICT_MOVE"
        member entry s!"segment{i+1}" (some move)
      return (parts, next)
  | "EXOSKELETONS_NORMAL" | "EXOSKELETONS_WEAK" =>
      let slots := if spec.isWeak then ["first", "second", "third"] else ["first", "second", "third", "fourth"]
      return (← slots.mapM (member "EXOSKELETON" · none), rng)
  | "KAISER_CRAB_BOSS" =>
      return ([← member "CRUSHER" "crusher" none, ← member "ROCKET" "rocket" none], rng)
  | "MYTES_NORMAL" => return ([← member "MYTE" "first" none, ← member "MYTE" "second" none], rng)
  | "OVICOPTER_NORMAL" => return ([← member "OVICOPTER" "ovicopter" none], rng)
  | "SLUMBERING_BEETLE_NORMAL" =>
      return ([← member "BOWLBUG_ROCK" "first" none, ← member "BOWLBUG_SILK" "second" none,
               ← member "SLUMBERING_BEETLE" "third" none], rng)
  | "THE_OBSCURA_NORMAL" => return ([← member "THE_OBSCURA" "obscura" none], rng)
  | _ =>
      let [entry] := spec.possibleMonsters | throw s!"unmodeled Hive formation: {spec.id}"
      return ([← member entry "" none], rng)

def generateHiveEncounterMembers (entry : String) (rng : Rng)
    (asc : Nat := 0) (isDread : Bool := false) : Except String (List EncounterSpawnEntry × Rng) := do
  let some spec := findHiveEncounter entry | throw s!"unknown Hive encounter: {entry}"
  generateMembers spec rng asc isDread

/-- Hive.cs lists Kaiser Crab before Infested Prisms. Sort only in the proof. -/
theorem hiveEncounters_nodup : (hiveEncounters.map (·.id)).Nodup :=
  nodup_of_sortStr _ (by decide)

theorem hiveEncounterCounts :
    hiveEncounters.length = 20 ∧ hiveActSpec.weakEncounters.length = 4 ∧
    hiveActSpec.regularEncounters.length = 10 ∧ hiveActSpec.eliteEncounters.length = 3 ∧
    hiveActSpec.bossEncounters.length = 3 := by decide

theorem allHiveEncounterMonsters_modeled :
    (hiveEncounters.flatMap (·.possibleMonsters)).all
      (fun id => allMonsterDefs.any (·.id == id)) = true := by decide

theorem hiveEncounterRoster_exact :
    let ids := hiveEncounters.flatMap (·.possibleMonsters)
    ids.all hiveRosterIds.contains = true ∧ hiveRosterIds.all ids.contains = true := by decide

/-- All 10 Act 2 Hive act events (`Hive.AllEvents`) are modeled in `questEventEntries ++ hiveEventEntries`. -/
theorem allHiveEvents_modeled :
    hiveActSpec.actEvents.all
      (fun id => ((questEventEntries ++ hiveEventEntries).lookup id).isSome) = true := by
  decide

end Sts2Model.Content

namespace Sts2Model.Run

open Sts2Model.Core Sts2Model.Combat Sts2Model.Content

def Expedition.startHiveEncounter (s : Expedition) (env : EffectEnv)
    (entry : String) (rewards : List ExpeditionReward := [])
    (defaultBossRewards : List ExpeditionReward := []) : Except String Expedition := do
  let some spec := findHiveEncounter entry | throw s!"unknown Hive encounter: {entry}"
  let rs := s.nav.runState
  unless rs.currentActIndex == hiveActSpec.actIndex && (rs.dominion.isNone ||
      rs.dominion == some (ModelId.mkDominion "KNOWLEDGE_DEMON_DOMINION")) do
    throw s!"{entry} requires Hive act 1 and a modeled Dominion"
  unless rs.currentRoom == spec.roomType do throw s!"{entry} requires matching room type"
  let [p] := rs.players | throw s!"{entry} requires one player"
  let rng := Rng.forEncounter rs.rngSet.seed rs.totalFloors entry
  let (members, _) ← generateMembers spec rng rs.ascensionLevel rs.isDread
  let (enemies, niche) ← prepareSpawnEntries env members rs.rngSet.niche (p.creatureId + 1)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ModelId.mkEncounter entry, enemies, rewards, defaultBossRewards })

end Sts2Model.Run
