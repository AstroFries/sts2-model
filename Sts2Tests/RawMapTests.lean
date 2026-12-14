import Sts2Model

namespace Sts2Tests.RawMapTests

open Sts2Model.Core Sts2Model.Run Sts2Model.Content

/-- Compare the entire C# graph, including insertion order within each child set.
    External points bracket the column-major grid. -/
def graphHash (m : ActMap) : UInt64 :=
  let coord := fun (c : MapCoord) => s!"{c.col},{c.row}"
  xxh64String (String.intercalate ";" (m.points.map fun p =>
    s!"{coord p.coord}:{MapPointType.ctorIdx p.pointType}>" ++ String.intercalate "/" (p.children.map coord)))

private def check (seed : String) (profile : SeededProfile) (party : List String) (idx : Nat)
    (rests unknowns draws : Nat) (hash : UInt64) : Except String Bool := do
  let r ← prepareSeededRun seed profile party
  let some act := [r.first,r.second,r.third][idx]? | throw "no act"
  let some spec := [(⟨15,.gaussian 7,false⟩ : StandardMapSpec),⟨14,.gaussian 6,true⟩,⟨13,.uniform,true⟩][idx]?
    | throw "no layout"
  let multi := decide (party.length > 1)
  let raw ← StandardMap.generateRaw r.rngSet.seed idx spec multi (profile.ascension == 10) act.rooms.secondBoss.isSome
  let m := raw.graph
  let some start := m.getPoint m.startPoint | throw "no entrance"
  let some boss := m.getPoint m.bossPoint | throw "no boss"
  return graphHash m == hash && raw.rng.counter == draws && raw.quotas ==
    ⟨rests,3,if profile == .soloA0 then 5 else 8,unknowns⟩ &&
    m.mapLength == spec.baseRooms + (if multi then 0 else 1) && start.children.length ≥ 2 &&
    boss.children == m.secondBossPoint.toList && m.secondBossPoint.isSome == act.rooms.secondBoss.isSome &&
    (m.points.map (·.coord)).eraseDups.length == m.points.length &&
    m.points.all fun p => p.pointType == .unassigned && p.coord.col < 7 &&
      p.children.eraseDups == p.children && (p.children.isEmpty == (p.coord.row == m.maxRow)) &&
      p.children.all fun c => (m.getPoint c).isSome && c.row == p.coord.row + 1 &&
        (p.coord == m.startPoint || c == m.bossPoint || !StandardMap.crosses m.points p.coord c.col)

private def seed := "05MF1ERX5VEU"
private def other := "FJCF0ZF4J1M1"
private def team := ["SILENT","FOOL","IRONCLAD"]

def allRawMapTests : List (String × Bool) :=
  [ ("raw_map_overgrowth_entrances_and_forks", check seed .standardA10 ["FOOL"] 0 7 12 109 17016115693541905212)
  , ("raw_map_underdocks_party_grid", check other .dreadA10 team 0 6 13 102 12612201969636929939)
  , ("raw_map_hive_rejected_gaussian_samples", check "TEST" .dreadA10 ["REGENT"] 1 6 13 104 10425459168754183525)
  , ("raw_map_hive_shortened_once_for_four", check seed .standardA10 (team ++ ["DEFECT"]) 1 6 12 95 16280815345087639064)
  , ("raw_map_glory_solo_double_boss", check seed .dreadA10 ["NECROBINDER"] 2 6 12 94 17885589300121184618)
  , ("raw_map_glory_two_seats_reroll", check seed .standardA10 ["SILENT","FOOL"] 2 6 12 88 3360433107957507799)
  , ("raw_map_glory_a0_single_boss", check seed .soloA0 ["FOOL"] 2 6 12 94 6748640103914138978)
  , ("raw_map_second_entrance_must_differ", check "TEST" .standardA10 ["IRONCLAD"] 0 6 12 110 437659441422272704) ]
    |>.map fun (name, result) => (name, result.toOption == some true)

end Sts2Tests.RawMapTests
