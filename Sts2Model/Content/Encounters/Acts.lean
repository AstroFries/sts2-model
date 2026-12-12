/-
  Concrete Act 1–3 resolved encounter setups moved out of `Sts2Model/Run/`.
-/
import Sts2Model.Content.Encounters.Glory

namespace Sts2Model.Content

inductive NibbitsFormation where
  | weak | normal
  deriving Repr, DecidableEq

end Sts2Model.Content

namespace Sts2Model.Run

open Core Model Combat
open Sts2Model.Content (NibbitsFormation)

/-- A resolved Overgrowth weak encounter, outside Dread. The encounter ID selects the
    Overgrowth roster; this does not roll which first act or room the run gets. -/
def Expedition.startFuzzyWurmCrawlerWeak (s : Expedition) (env : EffectEnv) (rewards : List ExpeditionReward) :
    Except String Expedition := do
  let rs := s.nav.runState
  unless rs.currentRoom == .monster && rs.currentActIndex == 0 && rs.dominion.isNone do
    throw "Fuzzy Wurm Crawler Weak requires a standard Overgrowth monster room"
  let [p] := rs.players | throw "Fuzzy Wurm Crawler Weak requires one player"
  let (lo, hi) := if rs.ascensionLevel >= 8 then (58, 59) else (55, 57)
  let (enemies, niche) ← prepareEncounterEnemies env [⟨"FUZZY_WURM_CRAWLER", lo, hi⟩]
    rs.rngSet.niche (p.creatureId + 1)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ⟨"ENCOUNTER", "FUZZY_WURM_CRAWLER_WEAK"⟩, enemies, rewards })

/-- The encounter constructor cannot consume Niche or open a combat in a different act. -/
theorem Expedition.fuzzyWurmWrongAct_rejected (s : Expedition) (env : EffectEnv)
    (rewards : List ExpeditionReward) (h : s.nav.runState.currentActIndex ≠ 0) :
    s.startFuzzyWurmCrawlerWeak env rewards = .error
      "Fuzzy Wurm Crawler Weak requires a standard Overgrowth monster room" := by
  simp [startFuzzyWurmCrawlerWeak, h] <;> rfl

/-- A resolved Overgrowth weak encounter with one Shrinker Beetle. -/
def Expedition.startShrinkerBeetleWeak (s : Expedition) (env : EffectEnv) (rewards : List ExpeditionReward) :
    Except String Expedition := do
  let rs := s.nav.runState
  unless rs.currentRoom == .monster && rs.currentActIndex == 0 && rs.dominion.isNone do
    throw "Shrinker Beetle requires a standard Overgrowth monster room"
  let [p] := rs.players | throw "Shrinker Beetle requires one player"
  let low := if rs.ascensionLevel >= 8 then 40 else 38
  let (enemies, niche) ← prepareEncounterEnemies env [⟨"SHRINKER_BEETLE", low, low + 2⟩]
    rs.rngSet.niche (p.creatureId + 1)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ⟨"ENCOUNTER", "SHRINKER_BEETLE_WEAK"⟩, enemies, rewards })

/-- The encounter fixes the initial branch before combat. The selected moves then
    drive the same cycle for all Nibbits, regardless of who survives. -/
def Expedition.startNibbits (s : Expedition) (env : EffectEnv) (formation : NibbitsFormation)
    (rewards : List ExpeditionReward) : Except String Expedition := do
  let rs := s.nav.runState
  unless rs.currentRoom == .monster && rs.currentActIndex == 0 && rs.dominion.isNone do
    throw "Nibbits require a standard Overgrowth monster room"
  let [p] := rs.players | throw "Nibbits require one player"
  let (entry, moves) := match formation with
    | .weak => ("NIBBITS_WEAK", ["BUTT_MOVE"])
    | .normal => ("NIBBITS_NORMAL", ["SLICE_MOVE", "HISS_MOVE"])
  let low := if rs.ascensionLevel >= 8 then 44 else 42
  let members := moves.map fun _ => (⟨"NIBBIT", low, low + 4⟩ : EncounterMember)
  let (enemies, niche) ← prepareEncounterEnemies env members rs.rngSet.niche (p.creatureId + 1) (moves[·]?)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ⟨"ENCOUNTER", entry⟩, enemies, rewards })

/-- A standard A0 first-act Vantom room. The caller supplies resolved default boss rewards;
    members, HP and initial movement come from `VantomBoss.cs:35–38` and `Vantom.cs:60–64`.
    Map selection and battle remain in `Expedition.step`. -/
def Expedition.startVantomBoss (s : Expedition) (env : EffectEnv) (rewards : List ExpeditionReward) :
    Except String Expedition := do
  let rs := s.nav.runState
  unless rs.currentRoom == .boss && rs.currentActIndex == 0 && rs.ascensionLevel == 0 && rs.dominion.isNone do
    throw "Vantom encounter requires the standard A0 first-act boss room"
  let [p] := rs.players | throw "Vantom encounter requires one player"
  let (enemies, niche) ← prepareEncounterEnemies env [⟨"VANTOM", 173, 173⟩] rs.rngSet.niche (p.creatureId + 1)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ⟨"ENCOUNTER", "VANTOM_BOSS"⟩, enemies, defaultBossRewards := rewards })

/-- A resolved standard second-act weak encounter, outside Dread. HP and member order
    come from `TunnelerWeak.cs:12–20` and `Tunneler.cs:40–42`. -/
def Expedition.startTunnelerWeak (s : Expedition) (env : EffectEnv) (rewards : List ExpeditionReward) :
    Except String Expedition := do
  let rs := s.nav.runState
  unless rs.currentRoom == .monster && rs.currentActIndex == 1 && rs.dominion.isNone do
    throw "Tunneler Weak requires a standard second-act monster room"
  let [p] := rs.players | throw "Tunneler Weak requires one player"
  let hp := if rs.ascensionLevel >= 8 then 92 else 87
  let (enemies, niche) ← prepareEncounterEnemies env [⟨"TUNNELER", hp, hp⟩] rs.rngSet.niche (p.creatureId + 1)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ⟨"ENCOUNTER", "TUNNELER_WEAK"⟩, enemies, rewards })

/-- A resolved standard second-act boss, outside Dread. The caller supplies resolved default boss rewards. -/
def Expedition.startInsatiableBoss (s : Expedition) (env : EffectEnv) (rewards : List ExpeditionReward) :
    Except String Expedition := do
  let rs := s.nav.runState
  unless rs.currentRoom == .boss && rs.currentActIndex == 1 && rs.dominion.isNone do
    throw "The Insatiable requires a standard second-act boss room"
  let [p] := rs.players | throw "The Insatiable requires one player"
  let hp := if rs.ascensionLevel >= 8 then 341 else 321
  let (enemies, niche) ← prepareEncounterEnemies env [⟨"THE_INSATIABLE", hp, hp⟩] rs.rngSet.niche (p.creatureId + 1)
  let run := { s with nav.runState.rngSet.niche := niche }
  run.step env (.startEncounter { id := ⟨"ENCOUNTER", "THE_INSATIABLE_BOSS"⟩, enemies, defaultBossRewards := rewards })

/-- Standard Glory Aeonglass with no default drops: the last act still has its ordinary
    post-combat Proceed, followed by Architect. Scenarios with explicit extras use `startEncounter`. -/
def Expedition.startAeonglassBoss (s : Expedition) (env : EffectEnv) : Except String Expedition := do
  let rs := s.nav.runState
  unless s.actCount == 3 && rs.currentRoom == .boss && rs.currentActIndex == 2 && rs.dominion.isNone do
    throw "Aeonglass requires a standard third-act boss room"
  let [p] := rs.players | throw "Aeonglass requires one player"
  unless rs.runModels.isEmpty && rs.modifiers.isEmpty && rs.badges.isEmpty do
    throw "unmodeled Aeonglass run modifier"
  if p.relics.any (fun r => !r.isMelted && r.modelId == ModelId.mkRelic "WONGOS_MYSTERY_TICKET") then
    throw "unmodeled Aeonglass reward hook: WONGOS_MYSTERY_TICKET"
  s.startGloryEncounter env "AEONGLASS_BOSS"

end Sts2Model.Run
