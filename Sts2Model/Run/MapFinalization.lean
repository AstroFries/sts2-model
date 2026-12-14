import Sts2Model.Run.MapGeneration
import Std.Data.TreeMap

namespace Sts2Model.Run.StandardMap

open Sts2Model.Core

private def gridPoint (m : ActMap) (p : MapPoint) : Bool :=
  0 < p.coord.row && p.coord.row < m.mapLength

private def modifiable (m : ActMap) (p : MapPoint) : Bool :=
  gridPoint m p && p.coord.row != 1 && p.coord.row != m.mapLength - 7 && p.coord.row != m.mapLength - 1

private def parents (m : ActMap) (c : MapCoord) : List MapPoint :=
  m.points.filter (·.children.contains c)

private def setType (m : ActMap) (c : MapCoord) (k : MapPointType) : ActMap :=
  { m with points := m.points.map fun p => if p.coord == c then { p with pointType := k } else p }

/-- StandardActMap.cs:409–500. Siblings are the other children of any parent. -/
def canPlace (m : ActMap) (c : MapCoord) (kind : MapPointType) : Bool := Id.run do
  if kind == .restSite && c.row ≥ m.mapLength - 3 then return false
  if !ActMap.respectsLowestRow ⟨c,kind,[]⟩ then return false
  let ps := parents m c
  let same := fun d => (m.getPoint d).any (·.pointType == kind)
  if ActMap.cannotRepeatAdjacent kind &&
      (ps.any (·.pointType == kind) || (m.getPoint c).any (·.children.any same)) then return false
  if [MapPointType.restSite,.monster,.unknown,.elite,.shop].contains kind then
    return !ps.any (fun p => p.children.any fun d => d != c && same d)
  return true

private def shufflePoints (points : List MapPoint) (rng : Rng) : List MapCoord × Rng :=
  Rng.unstableShuffle ((points.map (·.coord)).mergeSort coordLE) rng

/-- Assign the fixed rows, then take the first valid type without rotating
    skipped entries. External nodes remain unassigned until all three passes end. -/
def assignTypes (raw : RawActMap) (replaceTreasure : Bool) : ActMap × Rng := Id.run do
  let n := raw.graph.mapLength
  let mut m := { raw.graph with points := raw.graph.points.map fun p =>
    let k := if p.coord.row == n-1 then MapPointType.restSite
      else if p.coord.row == n-7 then (if replaceTreasure then .elite else .treasure)
      else if p.coord.row == 1 then .monster else .unassigned
    { p with pointType := k } }
  let q := raw.quotas
  let mut queue := List.replicate q.rests MapPointType.restSite ++ List.replicate q.shops .shop ++
    List.replicate q.elites .elite ++ List.replicate q.unknowns .unknown
  let mut rng := raw.rng
  for _ in [:3] do
    if queue.isEmpty then break
    let (order, next) := shufflePoints (m.points.filter fun p =>
      gridPoint m p && p.pointType == .unassigned) rng
    rng := next
    for c in order do
      if queue.isEmpty then break
      if let some kind := queue.find? (canPlace m c) then
        m := setType m c kind
        queue := queue.erase kind
  let points := m.points.map fun p =>
    if p.coord == m.startPoint then { p with pointType := .ancient }
    else if p.coord.row ≥ n then { p with pointType := .boss }
    else if p.pointType == .unassigned then { p with pointType := .monster } else p
  return ({ m with points }, rng)

/-- Repair only mutable quotas. Shuffle each candidate pool independently,
    even an empty one. A successful repair triggers another pruning pass. -/
private def repair (m : ActMap) (q : MapQuotas) (rng : Rng) : ActMap × Rng × Bool := Id.run do
  let mut m := m
  let mut rng := rng
  let mut changed := false
  for (kind,target) in [(MapPointType.shop,q.shops),(.elite,q.elites),(.restSite,q.rests),(.unknown,q.unknowns)] do
    let pool := fun k => m.points.filter (fun p => modifiable m p && p.pointType == k)
    let mut missing := target - (pool kind).length
    if missing == 0 then continue
    let (monsters, next) := shufflePoints (pool .monster) rng
    let (unknowns, next) := if kind == .unknown then ([],next) else shufflePoints (pool .unknown) next
    rng := next
    for c in monsters ++ unknowns do
      if missing == 0 then break
      if canPlace m c kind then
        m := setType m c kind
        missing := missing - 1
        changed := true
  return (m,rng,changed)

private abbrev Segment := List MapCoord

/-- Every path from the ancient to the first boss has the same length.
    Expand in child insertion order, preserving FindAllPaths' depth-first order. -/
private def paths (m : ActMap) : Except String (List (List MapPoint)) := do
  let some start := m.getPoint m.startPoint | throw "missing map start"
  let mut paths := [[start]]
  for _ in [:m.mapLength] do
    let mut next := #[]
    for path in paths do
      let p :: _ := path | throw "empty path"
      for child in p.children do
        let some q := m.getPoint child | throw "dangling map edge"
        next := next.push (q :: path)
    paths := next.toList
  return paths.map List.reverse

private def overlaps (a b : Segment) : Bool :=
  (a.tail.dropLast.zip b.tail.dropLast).any (fun (u,v) => u == v)

/-- MapPathPruning.cs:107–232 compares keys as ordinal strings, not numeric tuples.
    Only segments of at least two edges and disjoint interiors are retained. -/
private def matchesByType (m : ActMap) : Except String (List (List Segment)) := do
  let joins := m.points.filterMap fun p =>
    if (parents m p.coord).length ≥ 2 then some p.coord else none
  let mut groups : Std.TreeMap String (List Segment) := {}
  for path in ← paths m do
    for (p,i) in path.zipIdx do
      if p.coord.row != 0 && p.children.length ≤ 1 then continue
      let start := if p.coord.row == 0 then "0" else s!"{p.coord.col},{p.coord.row}"
      for (q,j) in path.zipIdx do
        if j < i+2 || !joins.contains q.coord then continue
        let seg := (path.drop i).take (j-i+1)
        let types := String.intercalate "," (seg.map (toString ∘ MapPointType.ctorIdx ∘ MapPoint.pointType))
        let key := s!"{start}-{q.coord.col},{q.coord.row}-{types}"
        let coords := seg.map (·.coord)
        match groups.get? key with
        | none => groups := groups.insert key [coords]
        | some prev =>
          unless prev.any (overlaps coords) do groups := groups.insert key (prev ++ [coords])
  return groups.toList.filterMap fun (_,xs) => if xs.length > 1 then some xs else none

def removePoint (m : ActMap) (c : MapCoord) : ActMap :=
  { m with points := m.points.filterMap fun p =>
      if p.coord == c then none else some { p with children := p.children.filter (· != c) } }

/-- The ancient has no grid cell. IsRemoved therefore ignores it in the
    sole-parent check, while IsInMap still considers it present. -/
private def pruneSegment (m : ActMap) (seg : Segment) : Except String (ActMap × Bool) := do
  let some last := seg.getLast? | throw "empty duplicate segment"
  let mut m := m
  let mut removed := false
  for (c,i) in seg.dropLast.zipIdx do
    let some p := m.getPoint c | return (m,true)
    let ps := parents m c
    if p.children.length > 1 || ps.length > 1 ||
        ps.any (fun parent => parent.children.length == 1 && gridPoint m parent) then continue
    if (seg.drop i).any (fun d => (m.getPoint d).any fun v =>
        v.children.length > 1 && (parents m d).length == 1) then continue
    if (parents m last).length == 1 then return (m,false)
    if p.children.any (fun d => !seg.contains d && (parents m d).length == 1) then continue
    m := removePoint m c
    removed := true
  return (m,removed)

private def breakEdges (m : ActMap) (group : List Segment) : ActMap × Bool := Id.run do
  let mut m := m
  for seg in group do
    let mut changed := false
    for (c,d) in seg.zip seg.tail do
      if (m.getPoint c).any (·.children.length ≥ 2) && (parents m d).length != 1 then
        m := { m with points := m.points.map fun p =>
          if p.coord == c then { p with children := p.children.erase d } else p }
        changed := true
    if changed then return (m,true)
  return (m,false)

private def pruneOnce (m : ActMap) (rng : Rng) : Except String (ActMap × Rng × Bool) := do
  let mut rng := rng
  let mut m := m
  for group in ← matchesByType m do
    let (shuffled, next) := Rng.unstableShuffle group rng
    rng := next
    let mut n := 0
    for seg in shuffled do
      if n == group.length - 1 then break
      let (pruned, removed) ← pruneSegment m seg
      m := pruned
      if removed then n := n + 1
    if n > 0 then return (m,rng,true)
    let (cut, changed) := breakEdges m shuffled
    m := cut
    if changed then return (m,rng,true)
  return (m,rng,false)

def pruneAndRepair (graph : ActMap) (q : MapQuotas) (rng : Rng) : Except String (ActMap × Rng) := do
  let mut m := graph
  let mut rng := rng
  for _ in [:3] do
    for n in [:51] do
      let (pruned,next,changed) ← pruneOnce m rng
      m := pruned
      rng := next
      if !changed then break
      if n == 50 then throw "unable to prune matching segments in 51 iterations"
    let (fixed,next,changed) := repair m q rng
    m := fixed
    rng := next
    if !changed then break
  return (m,rng)

/-- C# moves the same object in the grid. Rename both endpoints simultaneously
    in the value representation; the external points keep their coordinates. -/
def relocate (m : ActMap) (f : MapCoord → Nat) : ActMap :=
  let move := fun c : MapCoord =>
    if c.row == 0 || c.row ≥ m.mapLength then c else { c with col := f c }
  { m with points := m.points.map fun p => { p with coord := move p.coord, children := p.children.map move } }

private def center (m : ActMap) : ActMap :=
  let grid := m.points.filter (gridPoint m)
  let left := grid.all (·.coord.col ≥ 2)
  let right := grid.all (·.coord.col ≤ 4)
  if left == right then m
  else relocate m (fun c => if left then c.col - 1 else c.col + 1)

private def moveOne (m : ActMap) (c : MapCoord) (col : Nat) : ActMap :=
  relocate m (fun d => if d == c then col else d.col)

private def gap (col : Nat) (others : List Nat) : Nat :=
  others.foldl (fun n d => min n (col - d + (d - col))) 2147483647

/-- MapPostProcessing.cs:176–271. Visit each row in its original order on
    every pass. Only a strict improvement moves a point; ties keep the first. -/
private def spread (m : ActMap) : ActMap := Id.run do
  let mut m := m
  for row in [1:m.mapLength] do
    let mut changed := true
    while changed do
      changed := false
      -- Relocation preserves list positions, so this is the original row order.
      let rowPoints := m.points.filter (·.coord.row == row)
      for p in rowPoints do
        let c := p.coord
        let adjacent := (parents m c).map (·.coord) ++ p.children
        let others := m.points.filterMap fun q =>
          if q.coord.row == row && q.coord != c then some q.coord.col else none
        let mut best := c.col
        for col in [:7] do
          if !others.contains col && adjacent.all (fun d => d.col ≤ col + 1 && col ≤ d.col + 1) &&
              gap col others > gap best others then best := col
        if best != c.col then
          m := moveOne m c best
          changed := true
  return m

private def straighten (m : ActMap) : ActMap := Id.run do
  let mut m := m
  for row in [1:m.mapLength] do
    for col in [:7] do
      let c : MapCoord := ⟨col,row⟩
      let some p := m.getPoint c | continue
      let [parent] := parents m c | continue
      let [child] := p.children | continue
      if col < child.col && col < parent.coord.col && (m.getPoint ⟨col+1,row⟩).isNone then
        m := moveOne m c (col+1)
      else if col > child.col && col > parent.coord.col && (m.getPoint ⟨col-1,row⟩).isNone then
        m := moveOne m c (col-1)
  return m

/-- Regain the column-major traversal of GetAllMapPoints after all moves. -/
def postProcess (graph : ActMap) : ActMap :=
  let m := straighten (spread (center graph))
  let grid := (m.points.filter (gridPoint m)).mergeSort fun a b => coordLE a.coord b.coord
  { m with points := m.points.filter (·.coord.row == 0) ++ grid ++ m.points.filter (·.coord.row ≥ m.mapLength) }

/-- StandardActMap.cs:105–112. The only RNG advanced here is the one that
    was left by path generation. Geometry changes are deterministic. -/
def finish (raw : RawActMap) (replaceTreasure : Bool) : Except String (ActMap × Rng) := do
  let (assigned,rng) := assignTypes raw replaceTreasure
  let (pruned,rng) ← pruneAndRepair assigned raw.quotas rng
  return (postProcess pruned, rng)

end Sts2Model.Run.StandardMap
