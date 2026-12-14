import Sts2Tests.RawMapTests

namespace Sts2Tests.MapFinalizationTests

open Sts2Model.Core Sts2Model.Run Sts2Model.Content Sts2Tests.RawMapTests

/-- C# snapshots taken immediately after assignment, after PruneAndRepair
    and after StraightenPaths. All digests include the ordered child lists. -/
private def check (seed : String) (profile : SeededProfile) (party : List String) (index : Nat)
    (id : String) (assignedDraws : Nat) (typedHash : UInt64) (draws : Nat)
    (prunedHash finalHash : UInt64) : Except String Bool := do
  let run ← prepareSeededRun seed profile party
  let some act := [run.first,run.second,run.third][index]? | throw "missing act"
  let spec ← standardMapSpec act.id index
  let raw ← StandardMap.generateRaw run.rngSet.seed index spec (party.length > 1)
    (profile.ascension == 10) act.rooms.secondBoss.isSome
  let (typed,r) := StandardMap.assignTypes raw false
  let (pruned,rng) ← StandardMap.pruneAndRepair typed raw.quotas r
  let m := StandardMap.postProcess pruned
  return act.id == id && r.counter == assignedDraws && rng.counter == draws &&
    graphHash typed == typedHash && graphHash pruned == prunedHash && graphHash m == finalHash &&
    (m.points.map (·.coord)).eraseDups.length == m.points.length &&
    m.points.all fun p => p.pointType != .unassigned && p.coord.col < 7 &&
      (p.coord == m.startPoint || m.points.any (·.children.contains p.coord)) &&
      p.children.isEmpty == (p.coord.row == m.maxRow) &&
      p.children.all (fun c => (m.getPoint c).isSome && c.row == p.coord.row + 1)

private def a := "05MF1ERX5VEU"
private def b := "FJCF0ZF4J1M1"
private def team := ["SILENT","FOOL","IRONCLAD"]

def allMapFinalizationTests : List (String × Bool) :=
  [ ("map_overgrowth_a10_prunes_then_repairs", check a .standardA10 ["FOOL"] 0 "OVERGROWTH"
        110 16603835471964317572 120 12785227936339318 5195063398791839267)
  , ("map_overgrowth_a0_elite_quota", check a .soloA0 ["FOOL"] 0 "OVERGROWTH"
        110 2162721004946244234 121 5544864081037580225 16704425710091909532)
  , ("map_underdocks_solo_geometry", check b .dreadA10 ["SILENT"] 0 "UNDERDOCKS"
        110 13531338790932300686 115 4668973638125242573 5197365833348572313)
  , ("map_underdocks_party_geometry", check b .standardA10 team 0 "UNDERDOCKS"
        103 5771982097707002900 108 15022654220218034820 1463981363064585529)
  , ("map_hive_no_duplicate_segments_no_repair", check "TEST" .dreadA10 ["FOOL","SILENT"] 1 "HIVE"
        98 4456907768644728834 98 4456907768644728834 15251520895384154393)
  , ("map_hive_solo_rest_constraints", check a .standardA10 ["REGENT"] 1 "HIVE"
        103 15340488076131200453 109 73927988212824670 3982280875497494729)
  , ("map_glory_party_three_assignment_passes", check "10" .standardA10 (team ++ ["DEFECT"]) 2 "GLORY"
        95 2963071453468653556 106 3708059110171082571 1417197345653070744)
  , ("map_glory_party_repeated_pruning", check a .dreadA10 team 2 "GLORY"
        89 14376172250285049630 109 8466225543680210990 16758821707047057947) ]
    |>.map fun (name, result) => (name, result.toOption == some true)

end Sts2Tests.MapFinalizationTests
