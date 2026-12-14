import Sts2Model.Content.Encounters.SeededRun
import Sts2Model.Run.PartyCombat

namespace Sts2Model.Content

open Core Model Run

theorem allActDominions_haveCombatHooks :
    [overgrowthActSpec,underdocksActSpec,hiveActSpec,gloryActSpec].all (fun act =>
      act.bossEncounters.all fun e => (bossDominion e.id).toOption.any fun mid =>
        (dominionBehavior mid.entry).isSome) = true := by decide

/-- Map encounters use the floor-local generator for composition and Niche for HP.
    Shared event encounters were already rolled on the winning event branch. -/
def startPartyCombat (run : PartyRun) : Except String PartyBattle := do
  let some id := run.encounter | throw "no pending encounter"
  let rs := run.nav.runState
  if let some d := rs.dominion then
    unless rs.isDread && d.category == ModelCategory.dominion.slug && (dominionBehavior d.entry).isSome do
      throw s!"invalid combat dominion: {d.entry}"
  if let some enemies := run.eventEnemies then
    return ← PartyBattle.beginBattle run vanillaEffectEnv enemies false none multiplayerScalingId
  let some act := [overgrowthActSpec,underdocksActSpec,hiveActSpec,gloryActSpec].find? (·.actId == run.actId)
    | throw s!"unknown act: {run.actId}"
  let some spec := act.encounters.find? (·.id == id) | throw s!"unknown encounter: {id}"
  unless act.actIndex == rs.currentActIndex && spec.roomType == rs.currentRoom do
    throw "encounter does not match act or room"
  let rng := Rng.forEncounter rs.rngSet.seed rs.totalFloors id
  let (members,_) ← match run.actId with
    | "OVERGROWTH" => generateOvergrowthEncounterMembers id rng rs.ascensionLevel rs.isDread
    | "UNDERDOCKS" => generateUnderdocksEncounterMembers id rng rs.ascensionLevel rs.isDread
    | "HIVE" => generateHiveEncounterMembers id rng rs.ascensionLevel rs.isDread
    | "GLORY" => generateGloryEncounterMembers id rng rs.ascensionLevel
    | _ => throw s!"unknown act: {run.actId}"
  let index ← if h : rs.currentActIndex < 3 then pure (⟨rs.currentActIndex,h⟩ : Fin 3)
    else throw "invalid combat act"
  let scale := CombatState.enemyScale rs.players.length index rs.currentRoom
  let next := rs.players.foldl (fun n p => max n (p.creatureId + 1)) 0
  let (enemies,niche) ← prepareSpawnEntries vanillaEffectEnv members rs.rngSet.niche next scale
  let escape := if id == "GREMLIN_MERC_NORMAL" then
      some ({ carrier := ModelId.mkMonster "FAT_GREMLIN", transferPower := ModelId.mkPower "HEIST_POWER" } : EscapeGoldRule)
    else none
  PartyBattle.beginBattle { run with nav.runState.rngSet.niche := niche } vanillaEffectEnv enemies spec.isWeak escape multiplayerScalingId

end Sts2Model.Content
