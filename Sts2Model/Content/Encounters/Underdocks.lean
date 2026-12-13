/- Underdocks.cs and Models.Encounters/*.cs. The shared events and epoch gates
   are the same ModelDb tables used by Overgrowth. -/
import Sts2Model.Content.Encounters.Overgrowth
import Sts2Model.Content.Events.Underdocks

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Run

/-- GenerateAllEncounters order. AllPossibleMonsters also includes later summons. -/
def underdocksEncounters : List EncounterSpec :=
  [ { id := "CORPSE_SLUGS_NORMAL", roomType := .monster, tags := [.slugs], possibleMonsters := ["CORPSE_SLUG"] }
  , { id := "CORPSE_SLUGS_WEAK", roomType := .monster, isWeak := true, tags := [.slugs],
      possibleMonsters := ["CORPSE_SLUG"] }
  , { id := "CULTISTS_NORMAL", roomType := .monster, possibleMonsters := ["CALCIFIED_CULTIST", "DAMP_CULTIST"] }
  , { id := "FOSSIL_STALKER_NORMAL", roomType := .monster, possibleMonsters := ["FOSSIL_STALKER"] }
  , { id := "GREMLIN_MERC_NORMAL", roomType := .monster,
      possibleMonsters := ["GREMLIN_MERC", "FAT_GREMLIN", "SNEAKY_GREMLIN"] }
  , { id := "HAUNTED_SHIP_NORMAL", roomType := .monster, possibleMonsters := ["HAUNTED_SHIP"] }
  , { id := "LAGAVULIN_MATRIARCH_BOSS", roomType := .boss, possibleMonsters := ["LAGAVULIN_MATRIARCH"] }
  , { id := "LIVING_FOG_NORMAL", roomType := .monster, possibleMonsters := ["LIVING_FOG", "GAS_BOMB"] }
  , { id := "PHANTASMAL_GARDENERS_ELITE", roomType := .elite, possibleMonsters := ["PHANTASMAL_GARDENER"] }
  , { id := "PUNCH_CONSTRUCT_NORMAL", roomType := .monster, possibleMonsters := ["PUNCH_CONSTRUCT"] }
  , { id := "SEAPUNK_NORMAL", roomType := .monster, tags := [.seapunk],
      possibleMonsters := ["SEAPUNK", "CALCIFIED_CULTIST"] }
  , { id := "SEAPUNK_WEAK", roomType := .monster, isWeak := true, tags := [.seapunk], possibleMonsters := ["SEAPUNK"] }
  , { id := "SEWER_CLAM_NORMAL", roomType := .monster, possibleMonsters := ["SEWER_CLAM"] }
  , { id := "SKULKING_COLONY_ELITE", roomType := .elite, possibleMonsters := ["SKULKING_COLONY"] }
  , { id := "SLUDGE_SPINNER_WEAK", roomType := .monster, isWeak := true, possibleMonsters := ["SLUDGE_SPINNER"] }
  , { id := "SOUL_FYSH_BOSS", roomType := .boss, possibleMonsters := ["SOUL_FYSH"] }
  , { id := "TERROR_EEL_ELITE", roomType := .elite, possibleMonsters := ["TERROR_EEL"] }
  , { id := "TOADPOLES_WEAK", roomType := .monster, isWeak := true, possibleMonsters := ["TOADPOLE"] }
  , { id := "TWO_TAILED_RATS_NORMAL", roomType := .monster, possibleMonsters := ["TWO_TAILED_RAT"] }
  , { id := "WATERFALL_GIANT_BOSS", roomType := .boss, possibleMonsters := ["WATERFALL_GIANT"] } ]

def underdocksActSpec : ActRosterSpec :=
  { actId := "UNDERDOCKS", actIndex := 0, numberOfWeakEncounters := 3, baseNumberOfRooms := 15
  , encounters := underdocksEncounters
  , bossDiscoveryOrder := ["WATERFALL_GIANT_BOSS", "SOUL_FYSH_BOSS", "LAGAVULIN_MATRIARCH_BOSS"]
  , actEvents :=
      ["ABYSSAL_BATHS", "DROWNING_BEACON", "ENDLESS_CONVEYOR", "PUNCH_OFF",
       "SPIRALING_WHIRLPOOL", "SUNKEN_STATUE", "SUNKEN_TREASURY", "DOORS_OF_LIGHT_AND_DARK",
       "TRASH_HEAP", "WATERFALL_OF_OBVIOUS_SECRETS", "WATERLOGGED_SCRIPTORIUM", "WUPPY_IN_TROUBLE"]
  , sharedEvents := allSharedEvents, eventEpochGates := sharedEventEpochGates
  , ancients := [("NEOW", some "NEOW_EPOCH")] }

/-- Act selection checks this gate. Generating rooms for an already selected act does not. -/
def isUnderdocksUnlocked (unlock : ActUnlockContext) : Bool :=
  unlock.revealedEpochs.contains "UNDERDOCKS_EPOCH"

/-- The index-zero iteration of ActModel.GetRandomList (ModelDb.ActsByIndex order).
    A solo first discovery forces Underdocks without sampling. A locked alternate
    still leaves a singleton pool, which consumes one draw. -/
def selectFirstAct (unlock : ActUnlockContext) (discoveredActs : List String) (rng : Rng)
    (isMultiplayer : Bool := false) (testMode : Bool := false) : ActRosterSpec × Rng :=
  let unlocked := isUnderdocksUnlocked unlock
  if unlocked && !isMultiplayer && !testMode && !discoveredActs.contains underdocksActSpec.actId then
    (underdocksActSpec, rng)
  else
    let (idx, next) := rng.nextInt (if unlocked then 2 else 1)
    (if idx == 0 then overgrowthActSpec else underdocksActSpec, next)

def findUnderdocksEncounter (entry : String) : Option EncounterSpec :=
  underdocksEncounters.find? (·.id == entry)

/-- MonsterModel.MinInitialHp and MaxInitialHp, including summoned creatures. -/
def underdocksMonsterHpRange (entry : String) (asc : Nat) (isDread : Bool) : Option (Nat × Nat) :=
  let range := fun (lo hi toughLo toughHi : Nat) => some (if asc ≥ 8 then (toughLo, toughHi) else (lo, hi))
  let fixed := fun (base tough : Nat) => range base base tough tough
  match entry with
  | "CALCIFIED_CULTIST" => range 38 41 39 42
  | "CORPSE_SLUG" => range 25 27 27 29
  | "DAMP_CULTIST" => range 51 53 52 54
  | "FAT_GREMLIN" => range 13 17 14 18
  | "FOSSIL_STALKER" => range 51 53 54 56
  | "GAS_BOMB" => fixed 7 8
  | "GREMLIN_MERC" => range 47 49 51 53
  | "HAUNTED_SHIP" => fixed 63 67
  | "LAGAVULIN_MATRIARCH" =>
      let bonus := if isDread then 22 else 0
      fixed (222 + bonus) (233 + bonus)
  | "LIVING_FOG" => fixed 80 82
  | "PHANTASMAL_GARDENER" => range 26 31 27 32
  | "PUNCH_CONSTRUCT" => fixed 55 60
  | "SEAPUNK" => range 44 46 47 49
  | "SEWER_CLAM" => fixed 56 58
  | "SKULKING_COLONY" => fixed 75 80
  | "SLUDGE_SPINNER" => range 37 39 41 42
  | "SNEAKY_GREMLIN" => range 10 14 11 15
  | "SOUL_FYSH" => fixed 211 221
  | "TERROR_EEL" => fixed 140 150
  | "TOADPOLE" => range 21 25 22 26
  | "TWO_TAILED_RAT" => range 17 21 18 22
  | "WATERFALL_GIANT" => fixed 240 250
  | _ => none

/-- Each group rolls its starting offset once. HP draws use Niche later. -/
private def generateMembers (spec : EncounterSpec) (rng : Rng) (asc : Nat) (isDread : Bool) :
    Except String (List EncounterSpawnEntry × Rng) := do
  let member := fun (entry slotName : String) (openingMove : Option String) => do
    let some (minHp, maxHp) := underdocksMonsterHpRange entry asc isDread
      | throw s!"missing Underdocks HP range: {entry}"
    pure ({ entry, minHp, maxHp, openingMove, slotName } : EncounterSpawnEntry)
  match spec.id with
  | "CORPSE_SLUGS_NORMAL" | "CORPSE_SLUGS_WEAK" =>
      let (start, next) := rng.nextInt 3
      let slugs ← (List.range (if spec.isWeak then 2 else 3)).mapM fun i =>
        let move := match (start + i) % 3 with
          | 0 => "WHIP_SLAP_MOVE"
          | 1 => "GLOMP_MOVE"
          | _ => "GOOP_MOVE"
        member "CORPSE_SLUG" "" (some move)
      return (slugs, next)
  | "TWO_TAILED_RATS_NORMAL" =>
      let (start, next) := rng.nextInt 3
      let rats ← ["third", "fourth", "fifth"].zipIdx.mapM fun (slot, i) =>
        let move := match (start + i) % 3 with
          | 0 => "SCRATCH_MOVE"
          | 1 => "DISEASE_BITE_MOVE"
          | _ => "SCREECH_MOVE"
        member "TWO_TAILED_RAT" slot (some move)
      return (rats, next)
  | "TOADPOLES_WEAK" =>
      return ([← member "TOADPOLE" "" (some "SPIKEN_MOVE"), ← member "TOADPOLE" "" (some "WHIRL_MOVE")], rng)
  | "GREMLIN_MERC_NORMAL" => return ([← member "GREMLIN_MERC" "merc" none], rng)
  | "LIVING_FOG_NORMAL" => return ([← member "LIVING_FOG" "livingFog" none], rng)
  | "PHANTASMAL_GARDENERS_ELITE" =>
      let team ← ["first", "second", "third", "fourth"].mapM (member "PHANTASMAL_GARDENER" · none)
      return (team, rng)
  | "SEAPUNK_NORMAL" => return ([← member "CALCIFIED_CULTIST" "" none, ← member "SEAPUNK" "" none], rng)
  | "CULTISTS_NORMAL" => return ([← member "CALCIFIED_CULTIST" "" none, ← member "DAMP_CULTIST" "" none], rng)
  | _ =>
      let [entry] := spec.possibleMonsters | throw s!"unmodeled Underdocks formation: {spec.id}"
      return ([← member entry "" none], rng)

def generateUnderdocksEncounterMembers (entry : String) (rng : Rng)
    (asc : Nat := 0) (isDread : Bool := false) : Except String (List EncounterSpawnEntry × Rng) := do
  let some spec := findUnderdocksEncounter entry | throw s!"unknown Underdocks encounter: {entry}"
  generateMembers spec rng asc isDread

theorem underdocksEncounters_sorted :
    isStrictlySorted (underdocksEncounters.map (·.id)) = true := by decide

theorem underdocksEncounters_nodup : (underdocksEncounters.map (·.id)).Nodup :=
  isStrictlySorted_implies_nodup _ underdocksEncounters_sorted

theorem underdocksEncounterCounts :
    underdocksEncounters.length = 20 ∧ underdocksActSpec.weakEncounters.length = 4 ∧
    underdocksActSpec.regularEncounters.length = 10 ∧ underdocksActSpec.eliteEncounters.length = 3 ∧
    underdocksActSpec.bossEncounters.length = 3 := by decide

theorem allUnderdocksEncounterMonsters_modeled :
    (underdocksEncounters.flatMap (·.possibleMonsters)).all
      (fun id => allMonsterDefs.any (·.id == id)) = true := by decide

theorem underdocksEncounterRoster_exact :
    let ids := underdocksEncounters.flatMap (·.possibleMonsters)
    ids.all underdocksRosterIds.contains = true ∧ underdocksRosterIds.all ids.contains = true := by decide

theorem allUnderdocksEvents_modeled :
    underdocksActSpec.actEvents.all
      (fun id => ((questEventEntries ++ overgrowthEventEntries ++ underdocksEventEntries).lookup id).isSome) = true := by
  decide

end Sts2Model.Content

namespace Sts2Model.Run

open Sts2Model.Core Sts2Model.Combat Sts2Model.Content

def Expedition.startUnderdocksEncounter (s : Expedition) (env : EffectEnv)
    (entry : String) (rewards : List ExpeditionReward := [])
    (defaultBossRewards : List ExpeditionReward := []) : Except String Expedition := do
  let some spec := findUnderdocksEncounter entry | throw s!"unknown Underdocks encounter: {entry}"
  let rs := s.nav.runState
  unless rs.currentActIndex == underdocksActSpec.actIndex && rs.dominion.isNone do
    throw s!"{entry} requires standard Underdocks act 0"
  unless rs.currentRoom == spec.roomType do throw s!"{entry} requires matching room type"
  let [p] := rs.players | throw s!"{entry} requires one player"
  let rng := Rng.forEncounter rs.rngSet.seed rs.totalFloors entry
  let (members, _) ← generateMembers spec rng rs.ascensionLevel rs.isDread
  let (enemies, niche) ← prepareSpawnEntries env members rs.rngSet.niche (p.creatureId + 1)
  let escapeGoldRule := if entry == "GREMLIN_MERC_NORMAL" then
      some ({ carrier := ModelId.mkMonster "FAT_GREMLIN", transferPower := ModelId.mkPower "HEIST_POWER" } : EscapeGoldRule)
    else none
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ModelId.mkEncounter entry, enemies, rewards, defaultBossRewards, escapeGoldRule })

end Sts2Model.Run
