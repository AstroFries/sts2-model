import Sts2Model.Run.Map
import Sts2Model.Core.Rng

namespace Sts2Model.Run

open Sts2Model.Core

/-- StandardActMap takes its interior row count and rest distribution from the act.
    The uniform draw has an exclusive upper endpoint. -/
inductive RestQuota where
  | gaussian (mean : Nat)
  | uniform
  deriving Repr, DecidableEq

structure StandardMapSpec where
  baseRooms : Nat
  rests : RestQuota
  fewerUnknowns : Bool
  deriving Repr, DecidableEq

structure MapQuotas where
  rests : Nat
  shops : Nat
  elites : Nat
  unknowns : Nat
  deriving Repr, DecidableEq

/-- Result of GenerateMap, before AssignPointTypes. Even the external nodes are
    still unassigned. Keep the advanced local stream for the following passes. -/
structure RawActMap where
  graph : ActMap
  quotas : MapQuotas
  rng : Rng
  deriving Repr, DecidableEq

namespace StandardMap

private def link (points : List MapPoint) (src dst : MapCoord) : List MapPoint :=
  match points with
  | [] => [⟨src,.unassigned,[dst]⟩]
  | p :: ps =>
    if p.coord != src then p :: link ps src dst
    else if p.children.contains dst then points
    else { p with children := p.children ++ [dst] } :: ps


/-- Rng.cs:271–293. Box–Muller uses sine for integers. Round to nearest even
    before testing the inclusive bounds. Every rejected draw consumes two samples. -/
private def gaussian (rng : Rng) (mean lo hi : Nat) : Nat × Rng := Id.run do
  let _ : Inhabited Rng := ⟨rng⟩
  let mut rng := rng
  repeat
    let (u, next) := rng.nextDouble
    let (v, next) := next.nextDouble
    rng := next
    let x := Float.ofNat mean + Float.sqrt (-2.0 * Float.log (1.0 - u)) *
      Float.sin (3.141592653589793 * 2.0 * (1.0 - v))
    let n := x.floor.toUInt64.toNat
    let d := x - x.floor
    let rounded := if d > 0.5 || (d == 0.5 && n % 2 == 1) then n + 1 else n
    if lo ≤ rounded && rounded ≤ hi then return (rounded, rng)

/-- MapPointTypeCounts.cs:12–38. Draw rests before unknowns, prior to any path. -/
private def drawQuotas (spec : StandardMapSpec) (moreElites : Bool) (rng : Rng) : MapQuotas × Rng :=
  let (rests, rng) := match spec.rests with
    | .gaussian mean => gaussian rng mean 6 7
    | .uniform => let (n, next) := rng.nextInt 2; (5 + n, next)
  let (unknowns, rng) := gaussian rng 12 10 14
  (⟨rests, 3, if moreElites then 8 else 5, unknowns - (if spec.fewerUnknowns then 1 else 0)⟩, rng)

/-- MapCoord.CompareTo orders columns before rows. -/
def coordLE (a b : MapCoord) : Bool :=
  a.col < b.col || (a.col == b.col && a.row ≤ b.row)

def crosses (points : List MapPoint) (src : MapCoord) (col : Nat) : Bool :=
  col != src.col && points.any fun p =>
    p.coord == ⟨col,src.row⟩ && p.children.any (·.col == src.col)

def selectCoord (points : List MapPoint) (src : MapCoord) (draw : List Nat × Rng) :
    Except String (MapCoord × Rng) :=
  match draw.1.find? (fun col => !crosses points src col) with
  | none => .error "cannot find next map node"
  | some col => .ok (⟨col,src.row + 1⟩, draw.2)

/-- StableShuffle sorts the offsets -1,0,1 before shuffling. Clamp *after*
    shuffling so the boundary column keeps both of its chances. -/
def nextCoord (points : List MapPoint) (src : MapCoord) (rng : Rng) :
    Except String (MapCoord × Rng) :=
  selectCoord points src (Rng.unstableShuffle [src.col - 1, src.col, min (src.col + 1) 6] rng)

/-- Only the second path must use a previously unused entrance. -/
private def startColumn (rng : Rng) (avoid : Option Nat) : Nat × Rng := Id.run do
  let _ : Inhabited Rng := ⟨rng⟩
  let mut rng := rng
  repeat
    let (col, next) := rng.nextInt 7
    rng := next
    if some col != avoid then return (col, rng)

/-- SpoilsActMap.cs:168–300. Converge deterministically for the last three
    steps toward the treasure. The other steps use the independent shuffle. -/
private def hourglassStep (rows : Nat) (points : List MapPoint) (src : MapCoord) (rng : Rng) :
    Except String (MapCoord × Rng) := do
  let row := src.row + 1
  let treasure := rows + 1 - 7
  let radius := min 3 (min (treasure - row + (row - treasure)) (rows - row + 1))
  let clamp := fun c => min (3 + radius) (max (3 - radius) c)
  let left := src.col - 1
  let right := min 6 (src.col + 1)
  let (order, rng) :=
    if src.row < treasure && treasure - src.row ≤ 3 then
      (if src.col < 3 then [right,src.col,left]
       else if src.col > 3 then [left,src.col,right] else [src.col,left,right], rng)
    else Rng.unstableShuffle [left,src.col,right] rng
  -- Adjacent edges and deduplication bound each interior degree by three.
  if let some col := order.find? (fun col => clamp col == col && !crosses points src col) then
    return (⟨col,row⟩,rng)
  let toward := clamp (max left (min right 3))
  let col := if crosses points src toward then clamp src.col else toward
  unless left ≤ col && col ≤ right do throw "hourglass step exceeds adjacency"
  return (⟨col,row⟩,rng)

private def generatePaths (rng : Rng) (spec : StandardMapSpec) (rows : Nat)
    (moreElites doubleBoss : Bool)
    (step : List MapPoint → MapCoord → Rng → Except String (MapCoord × Rng)) :
    Except String RawActMap := do
  if let .gaussian mean := spec.rests then
    unless 6 ≤ mean && mean ≤ 7 do throw "rest mean outside [6,7]"
  let (quotas, initial) := drawQuotas spec moreElites rng
  let mut rng := initial
  let mut points : List MapPoint := []
  let mut first := none
  for i in [:7] do
    let (col, next) := startColumn rng (if i == 1 then first else none)
    if i == 0 then first := some col
    rng := next
    let mut current : MapCoord := ⟨col,1⟩
    for _ in [1:rows] do
      let (dst, next) ← step points current rng
      points := link points current dst
      current := dst
      rng := next
    if !points.any (·.coord == current) then points := ⟨current,.unassigned,[]⟩ :: points
  let boss : MapCoord := ⟨3,rows+1⟩
  let second := if doubleBoss then some (MapCoord.mk 3 (rows+2)) else none
  let grid := points.mergeSort (fun a b => coordLE a.coord b.coord)
  let start : MapPoint := ⟨⟨3,0⟩,.unassigned, (grid.filter (·.coord.row == 1)).map (·.coord)⟩
  let grid := grid.map fun p => if p.coord.row == rows then { p with children := [boss] } else p
  let bosses := ⟨boss,.unassigned,second.toList⟩ :: second.toList.map (fun c => MapPoint.mk c .unassigned [])
  return ⟨{ mapLength := rows+1, bossPoint := boss, secondBossPoint := second,
            points := start :: grid ++ bosses }, quotas, rng⟩

/-- StandardActMap.cs:91–105,115–239. The ancient and bosses are outside
    the grid. Their edges use a left-to-right scan, not path insertion order. -/
def generateRaw (seed : UInt64) (actIndex : Nat) (spec : StandardMapSpec)
    (multiplayer moreElites doubleBoss : Bool) : Except String RawActMap := do
  let rng := Rng.ofSeed (seed + xxh64String s!"act_{actIndex + 1}_map")
  generatePaths rng spec (spec.baseRooms - (if multiplayer then 1 else 0)) moreElites doubleBoss nextCoord

/-- At the treasure row the allowed radius is zero, so no stray node can
    require redirection (SpoilsActMap.cs:123–155). -/
def generateHourglass (seed : UInt64) (spec : StandardMapSpec)
    (multiplayer moreElites : Bool) : Except String RawActMap := do
  let rows := spec.baseRooms - (if multiplayer then 1 else 0)
  unless rows ≥ 7 do throw "hourglass treasure row out of bounds"
  generatePaths (Rng.ofSeed (seed + xxh64String "spoils_map")) spec rows moreElites false (hourglassStep rows)

end StandardMap
end Sts2Model.Run
