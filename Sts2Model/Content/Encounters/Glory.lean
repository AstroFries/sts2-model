/- Act 3. Keep Glory.cs:16–49,69–98 order for the UpFront draws. The encounter
   roster includes summons and is not necessarily the initial formation. -/
import Sts2Model.Content.Encounters.Overgrowth
import Sts2Model.Content.Events.Glory

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Run

def gloryEncounters : List EncounterSpec :=
  [ { id := "AXEBOTS_NORMAL", roomType := .monster, possibleMonsters := ["AXEBOT"] }
  , { id := "CONSTRUCT_MENAGERIE_NORMAL", roomType := .monster,
      possibleMonsters := ["PUNCH_CONSTRUCT", "CUBEX_CONSTRUCT"] }
  , { id := "DEVOTED_SCULPTOR_WEAK", roomType := .monster, isWeak := true,
      possibleMonsters := ["DEVOTED_SCULPTOR"] }
  , { id := "AEONGLASS_BOSS", roomType := .boss, possibleMonsters := ["AEONGLASS"] }
  , { id := "FABRICATOR_NORMAL", roomType := .monster,
      possibleMonsters := ["FABRICATOR", "GUARDBOT", "NOISEBOT", "ZAPBOT", "STABBOT"] }
  , { id := "FROG_KNIGHT_NORMAL", roomType := .monster, possibleMonsters := ["FROG_KNIGHT"] }
  , { id := "GLOBE_HEAD_NORMAL", roomType := .monster, possibleMonsters := ["GLOBE_HEAD"] }
  , { id := "KNIGHTS_ELITE", roomType := .elite, tags := [.knights],
      possibleMonsters := ["FLAIL_KNIGHT", "SPECTRAL_KNIGHT", "MAGI_KNIGHT"] }
  , { id := "MECHA_KNIGHT_ELITE", roomType := .elite, possibleMonsters := ["MECHA_KNIGHT"] }
  , { id := "OWL_MAGISTRATE_NORMAL", roomType := .monster, possibleMonsters := ["OWL_MAGISTRATE"] }
  , { id := "QUEEN_BOSS", roomType := .boss, possibleMonsters := ["QUEEN", "TORCH_HEAD_AMALGAM"] }
  , { id := "SCROLLS_OF_BITING_NORMAL", roomType := .monster, tags := [.scrolls],
      possibleMonsters := ["SCROLL_OF_BITING"] }
  , { id := "SCROLLS_OF_BITING_WEAK", roomType := .monster, isWeak := true, tags := [.scrolls],
      possibleMonsters := ["SCROLL_OF_BITING"] }
  , { id := "SLIMED_BERSERKER_NORMAL", roomType := .monster, possibleMonsters := ["SLIMED_BERSERKER"] }
  , { id := "SOUL_NEXUS_ELITE", roomType := .elite, possibleMonsters := ["SOUL_NEXUS"] }
  , { id := "TEST_SUBJECT_BOSS", roomType := .boss, possibleMonsters := ["TEST_SUBJECT"] }
  , { id := "THE_LOST_AND_FORGOTTEN_NORMAL", roomType := .monster,
      possibleMonsters := ["THE_LOST", "THE_FORGOTTEN"] }
  , { id := "TURRET_OPERATOR_WEAK", roomType := .monster, isWeak := true,
      possibleMonsters := ["LIVING_SHIELD", "TURRET_OPERATOR"] } ]

def gloryActSpec : ActRosterSpec :=
  { actId := "GLORY", actIndex := 2, numberOfWeakEncounters := 2, baseNumberOfRooms := 13
  , encounters := gloryEncounters
  , bossDiscoveryOrder := ["QUEEN_BOSS", "TEST_SUBJECT_BOSS", "AEONGLASS_BOSS"]
  , actEvents :=
      ["BATTLEWORN_DUMMY", "GRAVE_OF_THE_FORGOTTEN", "HUNGRY_FOR_MUSHROOMS", "REFLECTIONS",
       "ROUND_TEA_PARTY", "SHRINE_OF_THE_WARLORD", "THERMAE_NONUPEIPE", "TINKER_TIME", "TRIAL"]
  , sharedEvents := allSharedEvents, eventEpochGates := sharedEventEpochGates
  , ancients := [("NONUPEIPE", none), ("TANX", none), ("VAKUU", none)] }

def findGloryEncounter (entry : String) : Option EncounterSpec :=
  gloryEncounters.find? (·.id == entry)

/-- Native initial HP before Stock replacements or Test Subject's later forms.
    Tough Enemies changes HP at A8. Dread affects actions, not these ranges. -/
def gloryMonsterHpRange (entry : String) (asc : Nat) : Option (Nat × Nat) :=
  let fixed := fun (base tough : Nat) =>
    let hp := if asc ≥ 8 then tough else base
    some (hp, hp)
  match entry with
  | "AEONGLASS" => fixed 512 535
  | "AXEBOT" => fixed 70 80
  | "CUBEX_CONSTRUCT" => fixed 65 70
  | "DEVOTED_SCULPTOR" => fixed 162 172
  | "FABRICATOR" => fixed 150 155
  | "FLAIL_KNIGHT" => fixed 101 108
  | "FROG_KNIGHT" => fixed 191 199
  | "GLOBE_HEAD" => fixed 148 158
  | "GUARDBOT" => some (if asc ≥ 8 then (17, 21) else (16, 20))
  | "LIVING_SHIELD" => fixed 55 65
  | "MAGI_KNIGHT" => fixed 82 89
  | "MECHA_KNIGHT" => fixed 300 320
  | "NOISEBOT" | "STABBOT" | "ZAPBOT" => some (if asc ≥ 8 then (19, 24) else (18, 23))
  | "OWL_MAGISTRATE" => fixed 231 247
  | "PUNCH_CONSTRUCT" => fixed 55 60
  | "QUEEN" => fixed 400 419
  | "SCROLL_OF_BITING" => some (if asc ≥ 8 then (33, 39) else (30, 37))
  | "SLIMED_BERSERKER" => fixed 261 281
  | "SOUL_NEXUS" => fixed 234 254
  | "SPECTRAL_KNIGHT" => fixed 93 97
  | "TEST_SUBJECT" => fixed 100 111
  | "THE_FORGOTTEN" => fixed 106 111
  | "THE_LOST" => fixed 93 99
  | "TORCH_HEAD_AMALGAM" => fixed 199 211
  | "TURRET_OPERATOR" => fixed 41 51
  | _ => none

private def generateMembers (spec : EncounterSpec) (rng : Rng) (asc : Nat) :
    Except String (List EncounterSpawnEntry × Rng) := do
  let member := fun (entry slotName : String) => do
    let some (minHp, maxHp) := gloryMonsterHpRange entry asc | throw s!"missing Glory HP range: {entry}"
    pure ({ entry, minHp, maxHp, slotName } : EncounterSpawnEntry)
  match spec.id with
  | "AXEBOTS_NORMAL" => return ([← member "AXEBOT" "front"], rng)
  | "CONSTRUCT_MENAGERIE_NORMAL" =>
      let cubex ← member "CUBEX_CONSTRUCT" ""
      return ([← member "PUNCH_CONSTRUCT" "", cubex, cubex], rng)
  | "FABRICATOR_NORMAL" => return ([← member "FABRICATOR" "fabricator"], rng)
  | "KNIGHTS_ELITE" =>
      return ([← member "FLAIL_KNIGHT" "first", ← member "SPECTRAL_KNIGHT" "second",
               ← member "MAGI_KNIGHT" "third"], rng)
  | "QUEEN_BOSS" => return ([← member "TORCH_HEAD_AMALGAM" "amalgam", ← member "QUEEN" "queen"], rng)
  | "SCROLLS_OF_BITING_NORMAL" | "SCROLLS_OF_BITING_WEAK" =>
      -- One encounter-local roll rotates the first three. The fourth always buffs.
      let (start, next) := rng.nextInt 3
      let scroll ← member "SCROLL_OF_BITING" ""
      let atIndex := fun (i : Nat) =>
        let move := match i % 3 with
          | 0 => "CHOMP"
          | 1 => "CHEW"
          | _ => "MORE_TEETH"
        { scroll with openingMove := some move }
      let tail := if spec.isWeak then [] else [atIndex 2]
      return (atIndex start :: atIndex (start + 1) :: atIndex (start + 2) :: tail, next)
  | _ => return (← spec.possibleMonsters.mapM (member · ""), rng)

def generateGloryEncounterMembers (entry : String) (rng : Rng) (asc : Nat := 0) :
    Except String (List EncounterSpawnEntry × Rng) := do
  let some spec := findGloryEncounter entry | throw s!"unknown Glory encounter: {entry}"
  generateMembers spec rng asc

theorem gloryEncounters_nodup : (gloryEncounters.map (·.id)).Nodup :=
  nodup_of_sortStr _ (by decide)

theorem gloryEncounterCounts :
    gloryEncounters.length = 18 ∧ gloryActSpec.weakEncounters.length = 3 ∧
    gloryActSpec.regularEncounters.length = 9 ∧ gloryActSpec.eliteEncounters.length = 3 ∧
    gloryActSpec.bossEncounters.length = 3 := by decide

theorem allGloryEncounterMonsters_modeled :
    (gloryEncounters.flatMap (·.possibleMonsters)).all
      (fun id => allMonsterDefs.any (·.id == id)) = true := by decide

theorem gloryEncounterRoster_exact :
    let ids := gloryEncounters.flatMap (·.possibleMonsters)
    ids.all gloryRosterIds.contains = true ∧ gloryRosterIds.all ids.contains = true := by decide

theorem gloryEncounterHp_complete :
    gloryRosterIds.all (fun id => (gloryMonsterHpRange id 0).isSome &&
      (gloryMonsterHpRange id 8).isSome) = true := by decide

/-- All 9 Act 3 Glory act events (`Glory.AllEvents`) are modeled in `gloryEventEntries`. -/
theorem allGloryEvents_modeled :
    gloryActSpec.actEvents.all (fun id => (gloryEventEntries.lookup id).isSome) = true := by
  decide

end Sts2Model.Content

namespace Sts2Model.Run

open Sts2Model.Core Sts2Model.Combat Sts2Model.Content

/-- Enter a resolved solo Glory room. Final-act bosses may receive explicit extras,
    but Expedition rejects default boss drops even for the first of two bosses. -/
def Expedition.startGloryEncounter (s : Expedition) (env : EffectEnv)
    (entry : String) (rewards : List ExpeditionReward := [])
    (defaultBossRewards : List ExpeditionReward := []) : Except String Expedition := do
  let some spec := findGloryEncounter entry | throw s!"unknown Glory encounter: {entry}"
  let rs := s.nav.runState
  unless s.actCount == 3 && rs.currentActIndex == gloryActSpec.actIndex && rs.dominion.isNone do
    throw s!"{entry} requires standard Glory act 2"
  unless rs.currentRoom == spec.roomType do throw s!"{entry} requires matching room type"
  let [p] := rs.players | throw s!"{entry} requires one player"
  let rng := Rng.forEncounter rs.rngSet.seed rs.totalFloors entry
  let (members, _) ← generateMembers spec rng rs.ascensionLevel
  let (enemies, niche) ← prepareSpawnEntries env members rs.rngSet.niche (p.creatureId + 1)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ModelId.mkEncounter entry, enemies, rewards, defaultBossRewards })

end Sts2Model.Run
