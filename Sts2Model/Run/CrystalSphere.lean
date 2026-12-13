/-
  Pure deterministic model of the Crystal Sphere 11×11 divination minigame.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Events.Custom.CrystalSphereEvent/CrystalSphereMinigame.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Events.Custom.CrystalSphereEvent/CrystalSphereItem.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Events.Custom.CrystalSphereEvent.CrystalSphereItems/*.cs`
-/
import Sts2Model.Core.Enums
import Sts2Model.Core.Rng

namespace Sts2Model.Run

open Sts2Model.Core

inductive CrystalSphereTool where
  | small
  | big
  deriving Repr, DecidableEq, Inhabited

inductive CrystalSphereItemKind where
  | relic
  | potion (rarity : PotionRarity)
  | cardReward (rarity : CardRarity)
  | curse
  | gold (isBig : Bool)
  deriving Repr, DecidableEq

namespace CrystalSphereItemKind

def size : CrystalSphereItemKind → Nat × Nat
  | .relic => (4, 4)
  | .potion .rare => (2, 2)
  | .potion _ => (1, 3)
  | .cardReward _ => (2, 2)
  | .curse => (2, 2)
  | .gold false => (1, 1)
  | .gold true => (2, 1)

def goldAmount : Bool → Nat
  | false => 10
  | true => 30

end CrystalSphereItemKind

structure CrystalSpherePlacedItem where
  id       : Nat
  kind     : CrystalSphereItemKind
  posX     : Nat
  posY     : Nat
  revealed : Bool := false
  deriving Repr, DecidableEq

structure CrystalSphereState where
  width           : Nat := 11
  height          : Nat := 11
  /-- Coordinates currently visible (fog cleared). -/
  cleared         : List (Nat × Nat) := []
  items           : List CrystalSpherePlacedItem := []
  /-- Item kinds revealed in exact reveal order. -/
  revealedOrder   : List CrystalSphereItemKind := []
  divinationCount : Nat := 0
  tool            : CrystalSphereTool := .big
  placedAllItems  : Bool := false
  rng             : Rng := Rng.ofSeed 0
  deriving Repr, DecidableEq

namespace CrystalSphereState

def isInBounds (g : CrystalSphereState) (x y : Nat) : Bool :=
  x < g.width && y < g.height

def isHidden (g : CrystalSphereState) (x y : Nat) : Bool :=
  !g.cleared.contains (x, y)

def itemOccupies (item : CrystalSpherePlacedItem) (x y : Nat) : Bool :=
  let (sx, sy) := item.kind.size
  item.posX ≤ x && x < item.posX + sx && item.posY ≤ y && y < item.posY + sy

def itemAt (g : CrystalSphereState) (x y : Nat) : Option CrystalSpherePlacedItem :=
  g.items.find? fun item => itemOccupies item x y

def canPlaceHere (g : CrystalSphereState) (kind : CrystalSphereItemKind) (x y : Nat) : Bool :=
  let (sx, sy) := kind.size
  (List.range sx).all fun dx =>
    (List.range sy).all fun dy =>
      let nx := x + dx
      let ny := y + dy
      g.isInBounds nx ny && g.isHidden nx ny && (g.itemAt nx ny).isNone

private def allCoords (w h : Nat) : List (Nat × Nat) :=
  (List.range w).flatMap fun x => (List.range h).map fun y => (x, y)

/-- Initial corner clearing: 4 corners expanded twice via orthogonal neighbors
    (`CrystalSphereMinigame.cs:106-127`), i.e., Manhattan distance ≤ 2 from any corner. -/
def initialClearedCoords (w h : Nat) : List (Nat × Nat) :=
  (allCoords w h).filter fun (x, y) =>
    let dx := min x (w - 1 - x)
    let dy := min y (h - 1 - y)
    dx + dy ≤ 2

private def placeOneItem (g : CrystalSphereState) (kind : CrystalSphereItemKind) :
    CrystalSphereState × Bool :=
  let candidates := (allCoords g.width g.height).filter fun (x, y) => g.canPlaceHere kind x y
  match g.rng.nextItem candidates with
  | (none, rng') => ({ g with rng := rng' }, false)
  | (some (px, py), rng') =>
      let item : CrystalSpherePlacedItem := { id := g.items.length, kind, posX := px, posY := py }
      ({ g with items := g.items ++ [item], rng := rng' }, true)

private def standardItemRoster : List CrystalSphereItemKind :=
  [ .relic
  , .potion .common, .potion .common
  , .potion .rare
  , .cardReward .common, .cardReward .uncommon, .cardReward .rare
  , .curse
  , .gold false, .gold false, .gold false, .gold false, .gold false
  , .gold true, .gold true ]

private def populateOnce (g : CrystalSphereState) : CrystalSphereState × Bool :=
  standardItemRoster.foldl (fun (cur, ok) kind =>
    let (next, placed) := placeOneItem cur kind
    (next, ok && placed)) (g, true)

/-- Construct a new 11×11 Crystal Sphere board with `divinationCount` (`3` or `6`) using Event `Rng`.
    Ref: `CrystalSphereMinigame.cs:94-137`. -/
def init (rng : Rng) (divinationCount : Nat) : CrystalSphereState := Id.run do
  let mut g : CrystalSphereState :=
    { width := 11, height := 11, cleared := initialClearedCoords 11 11
    , divinationCount, tool := .big, rng }
  let mut attempts := 0
  let mut placedAll := false
  while !placedAll && attempts < 10 do
    let (next, ok) := populateOnce g
    g := next
    placedAll := ok
    attempts := attempts + 1
  return { g with placedAllItems := placedAll }

private def areAllOccupiedCellsClear (g : CrystalSphereState) (item : CrystalSpherePlacedItem) : Bool :=
  let (sx, sy) := item.kind.size
  (List.range sx).all fun dx =>
    (List.range sy).all fun dy => !g.isHidden (item.posX + dx) (item.posY + dy)

/-- Clear one cell; returns `(updatedState, newlyRevealedCurseCount)`.
    Ref: `CrystalSphereMinigame.ClearCell` (`CrystalSphereMinigame.cs:287-310`). -/
def clearCell (g : CrystalSphereState) (x y : Nat) : CrystalSphereState × Nat :=
  if !g.isInBounds x y || !g.isHidden x y then (g, 0)
  else
    let g1 := { g with cleared := g.cleared ++ [(x, y)] }
    match g1.itemAt x y with
    | none => (g1, 0)
    | some item =>
        if !item.revealed && g1.areAllOccupiedCellsClear item then
          let items' := g1.items.map fun it => if it.id == item.id then { it with revealed := true } else it
          let g2 := { g1 with items := items', revealedOrder := g1.revealedOrder ++ [item.kind] }
          (g2, if item.kind == .curse then 1 else 0)
        else (g1, 0)

/-- Exact `GetAdjacentCells` order (`CrystalSphereMinigame.cs:341-391`):
    horizontal, vertical, diagonal, then center. -/
def bigToolTargets (w h x y : Nat) : List (Nat × Nat) :=
  let horiz := (if x > 0 then [(x - 1, y)] else []) ++ (if x + 1 < w then [(x + 1, y)] else [])
  let vert := (if y > 0 then [(x, y - 1)] else []) ++ (if y + 1 < h then [(x, y + 1)] else [])
  let diag :=
    (if x > 0 && y > 0 then [(x - 1, y - 1)] else []) ++
    (if x > 0 && y + 1 < h then [(x - 1, y + 1)] else []) ++
    (if x + 1 < w && y > 0 then [(x + 1, y - 1)] else []) ++
    (if x + 1 < w && y + 1 < h then [(x + 1, y + 1)] else [])
  horiz ++ vert ++ diag ++ [(x, y)]

/-- Execute one player divination click on `(x, y)`.
    Returns `(updatedState, newlyRevealedDoubtCurses)`.
    Ref: `CrystalSphereMinigame.CellClicked` (`CrystalSphereMinigame.cs:261-280`). -/
def clickCell (g : CrystalSphereState) (x y : Nat) : Except String (CrystalSphereState × Nat) := do
  unless g.divinationCount > 0 do throw "crystal sphere minigame already finished"
  unless g.isInBounds x y do throw s!"crystal sphere cell out of bounds: ({x}, {y})"
  let g0 := { g with divinationCount := g.divinationCount - 1 }
  let targets := match g0.tool with
    | .small => [(x, y)]
    | .big => bigToolTargets g0.width g0.height x y
  let (gFinal, curses) := targets.foldl (fun (cur, cAcc) (cx, cy) =>
    let (next, c) := cur.clearCell cx cy
    (next, cAcc + c)) (g0, 0)
  return (gFinal, curses)

def isFinished (g : CrystalSphereState) : Bool :=
  g.divinationCount == 0

end CrystalSphereState

end Sts2Model.Run
