/-
  Formal proofs of ActMap topology & Run/Odds invariants:
  - StrictlyRowIncreasing ActMap is a strict DAG (acyclic)
  - Valid path length bounded by `maxRow + 1` (guaranteed termination)
  - CardRarityOddsDec preserves `-0.05 ≤ offset ≤ 0.40`, resets on Rare, Boss always Rare
  - UnknownMapPointOdds never rolls a room type whose current odds < 0
  - RelicGrabBag pullFromFront / pullFromBack strictly decreases total remaining count
  All theorems proved in Lean 4 kernel with zero `sorry`.
-/
import Sts2Model.Run.Expedition
import Sts2Model.Run.MapGeneration
import Sts2Model.Run.MapFinalization

namespace Sts2Proofs

open Sts2Model.Core
open Sts2Model.Run

-- ============================================================================
-- ActMap DAG & Path Termination
-- ============================================================================

private theorem lastCoord_nonempty (d1 d2 z : MapCoord) :
    ∀ zs : List MapCoord, ActMap.lastCoord d1 (z :: zs) = ActMap.lastCoord d2 (z :: zs)
  | []      => rfl
  | w :: ws => by simpa [ActMap.lastCoord] using lastCoord_nonempty d1 d2 w ws

theorem validPath_row_strictly_increasing (m : ActMap) (hInc : m.StrictlyRowIncreasing) :
    ∀ u x xs, ActMap.ValidPath m (u :: x :: xs) →
      u.row < (ActMap.lastCoord u (u :: x :: xs)).row := by
  intro u x xs hPath
  induction xs generalizing u x with
  | nil =>
      cases hPath with
      | step _ _ _ hEdge _ =>
          simpa [ActMap.lastCoord] using hInc u x hEdge
  | cons y ys ih =>
      cases hPath with
      | step _ _ _ hEdge hTail =>
          have hStep := hInc u x hEdge
          have hRec := ih x y hTail
          simp only [ActMap.lastCoord] at hRec ⊢
          rw [lastCoord_nonempty u x y ys]
          omega

theorem validMap_acyclic (m : ActMap) (hInc : m.StrictlyRowIncreasing)
    (u x : MapCoord) (xs : List MapCoord) (hPath : ActMap.ValidPath m (u :: x :: xs)) :
    ActMap.lastCoord u (u :: x :: xs) ≠ u := by
  have hLt := validPath_row_strictly_increasing m hInc u x xs hPath
  intro hEq
  rw [hEq] at hLt
  exact Nat.lt_irrefl _ hLt

theorem validPath_length_bounded (m : ActMap) (hInc : m.StrictlyRowIncreasing) (bound : Nat) :
    ∀ path, ActMap.ValidPath m path →
      (∀ c ∈ path, c.row ≤ bound) →
      ∀ u xs, path = u :: xs →
      xs.length ≤ bound - u.row := by
  intro path hPath
  induction hPath with
  | single u0 =>
      intro _ u xs hEq
      cases hEq
      simp
  | step a b rest hEdge hTail ih =>
      intro hBound u xs hEq
      cases hEq
      have hEdgeLt := hInc a b hEdge
      have hTailBound : ∀ c ∈ b :: rest, c.row ≤ bound :=
        fun c hc => hBound c (List.mem_cons_of_mem a hc)
      have hSub := ih hTailBound b rest rfl
      have hBLe : b.row ≤ bound := hBound b (by simp)
      simp only [List.length_cons]
      omega

theorem validPath_from_zero_le_bound (m : ActMap) (hInc : m.StrictlyRowIncreasing) (bound : Nat)
    (u : MapCoord) (xs : List MapCoord)
    (hStart : u.row = 0)
    (hPath : ActMap.ValidPath m (u :: xs))
    (hBound : ∀ c ∈ (u :: xs), c.row ≤ bound) :
    (u :: xs).length ≤ bound + 1 := by
  have hSub := validPath_length_bounded m hInc bound (u :: xs) hPath hBound u xs rfl
  rw [hStart] at hSub
  simp only [List.length_cons]
  omega

-- ============================================================================
-- CardRarityOdds Invariants
-- ============================================================================

private theorem dec_add_bounds_of_nonneg (off g lo hi : Dec)
    (hLo : lo ≤ off) (hG : Dec.zero ≤ g) (hLoHi : lo ≤ hi) :
    lo ≤ Dec.min (Dec.add off g) hi ∧ Dec.min (Dec.add off g) hi ≤ hi := by
  have hAddNonneg : off ≤ Dec.add off g := by
    change off.mantissa * Dec.pow10 (Nat.max off.scale g.scale) ≤
      (off.mantissa * Dec.pow10 (Nat.max off.scale g.scale - off.scale) +
       g.mantissa * Dec.pow10 (Nat.max off.scale g.scale - g.scale)) * Dec.pow10 off.scale
    have hGe := hG
    change (0 : Int) * Dec.pow10 g.scale ≤ g.mantissa * Dec.pow10 0 at hGe
    have hpG : 0 < Dec.pow10 g.scale := Dec.pow10_pos g.scale
    have hp0 : Dec.pow10 0 = 1 := rfl
    have hgNonneg : 0 ≤ g.mantissa := by
      rw [Int.zero_mul, hp0, Int.mul_one] at hGe; exact hGe
    have hpow := Dec.pow10_pos (Nat.max off.scale g.scale - g.scale)
    have hScaled : 0 ≤ g.mantissa * Dec.pow10 (Nat.max off.scale g.scale - g.scale) :=
      Int.mul_nonneg hgNonneg (Int.le_of_lt hpow)
    have hPowSplit : Dec.pow10 (Nat.max off.scale g.scale) =
        Dec.pow10 (Nat.max off.scale g.scale - off.scale) * Dec.pow10 off.scale := by
      have hLe : off.scale ≤ Nat.max off.scale g.scale := Nat.le_max_left _ _
      rw [← Dec.pow10_add, Nat.sub_add_cancel hLe]
    rw [hPowSplit, ← Int.mul_assoc, Int.add_mul]
    have hpOff : 0 ≤ Dec.pow10 off.scale := Dec.pow10_nonneg off.scale
    have hTerm : 0 ≤ g.mantissa * Dec.pow10 (Nat.max off.scale g.scale - g.scale) * Dec.pow10 off.scale :=
      Int.mul_nonneg hScaled hpOff
    omega
  have hLoAdd : lo ≤ Dec.add off g := Dec.le_trans hLo hAddNonneg
  unfold Dec.min
  split
  · rename_i hle
    exact ⟨hLoAdd, hle⟩
  · rename_i _
    exact ⟨hLoHi, Dec.le_refl hi⟩

theorem cardRarityOdds_offset_invariant (odds : CardRarityOddsDec)
    (t : CardRarityOddsType) (sample : Dec)
    (hLo : CardRarityOddsDec.baseOffset ≤ odds.offset)
    (_hHi : odds.offset ≤ CardRarityOddsDec.maxOffset) :
    let (_, odds') := odds.rollFromSample t sample
    CardRarityOddsDec.baseOffset ≤ odds'.offset ∧
    odds'.offset ≤ CardRarityOddsDec.maxOffset := by
  unfold CardRarityOddsDec.rollFromSample
  dsimp only
  by_cases hRare : (CardRarityOddsDec.rollWithoutChangingFutureOdds odds t
      (if t == .bossEncounter then Dec.zero else odds.offset) sample == .rare) = true
  · simp only [hRare, ↓reduceIte]
    exact ⟨Dec.le_refl _, by decide⟩
  · simp only [hRare, Bool.false_eq_true, ↓reduceIte]
    have hG : Dec.zero ≤ odds.rarityGrowth := by
      unfold CardRarityOddsDec.rarityGrowth
      split <;> decide
    exact dec_add_bounds_of_nonneg odds.offset odds.rarityGrowth
      CardRarityOddsDec.baseOffset CardRarityOddsDec.maxOffset hLo hG (by decide)

theorem cardRarityOdds_rare_resets (odds : CardRarityOddsDec)
    (t : CardRarityOddsType) (sample : Dec)
    (hRare : (odds.rollFromSample t sample).1 = .rare) :
    (odds.rollFromSample t sample).2.offset = CardRarityOddsDec.baseOffset := by
  unfold CardRarityOddsDec.rollFromSample at hRare ⊢
  dsimp only at hRare ⊢
  rw [hRare]
  rfl

theorem cardRarityOdds_boss_always_rare (odds : CardRarityOddsDec) (sample : Dec)
    (hSample : sample < Dec.one) :
    (odds.rollFromSample .bossEncounter sample).1 = .rare := by
  unfold CardRarityOddsDec.rollFromSample CardRarityOddsDec.rollWithoutChangingFutureOdds
    CardRarityOddsDec.baseRareOdds
  simp only [beq_self_eq_true, ↓reduceIte]
  have hAddOneZero : Dec.add Dec.one Dec.zero = Dec.one := rfl
  rw [hAddOneZero]
  simp [hSample]

-- ============================================================================
-- UnknownMapPointOdds & RelicGrabBag Invariants
-- ============================================================================

private theorem foldl_negative_never_picked (u : UnknownMapPointOdds)
    (blacklist : List RoomType) (sample : Dec)
    (rtNeg : RoomType) (hNeg : u.getOdds rtNeg < Dec.zero) :
    ∀ (ts : List RoomType) (acc : Dec) (picked : Option RoomType), picked ≠ some rtNeg →
      (ts.foldl (fun (a, p) rt =>
        if p.isSome then (a, p)
        else
          let v := u.getOdds rt
          if (!blacklist.contains rt) && !(v < Dec.zero) then
            let a' := Dec.add a v
            if sample ≤ a' then (a', some rt) else (a', none)
          else (a, none)) (acc, picked)).2 ≠ some rtNeg := by
  intro ts
  induction ts with
  | nil => intro acc picked h; exact h
  | cons hd tl ih =>
      intro acc picked hNe
      simp only [List.foldl_cons]
      by_cases hp : picked.isSome = true
      · simp only [hp, ↓reduceIte]
        exact ih acc picked hNe
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        by_cases hAllow : (!blacklist.contains hd && !(u.getOdds hd < Dec.zero)) = true
        · simp only [hAllow, ↓reduceIte]
          by_cases hCmp : sample ≤ Dec.add acc (u.getOdds hd)
          · simp only [hCmp, ↓reduceIte]
            apply ih
            intro hEq
            cases hEq
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAllow
            have hNotNeg := hAllow.2
            rw [decide_eq_false_iff_not] at hNotNeg
            exact hNotNeg hNeg
          · simp only [hCmp, ↓reduceIte]
            exact ih _ none (by intro h; cases h)
        · simp only [hAllow, Bool.false_eq_true, ↓reduceIte]
          exact ih _ none (by intro h; cases h)

theorem unknownMapPointOdds_never_rolls_negative (u : UnknownMapPointOdds)
    (blacklist : List RoomType) (sample : Dec)
    (hEvent : blacklist.contains .event = false)
    (rt : RoomType) (hTracked : rt ∈ UnknownMapPointOdds.trackedTypes)
    (hNeg : u.getOdds rt < Dec.zero) :
    (u.rollFromSample blacklist sample).1 ≠ rt := by
  unfold UnknownMapPointOdds.rollFromSample
  dsimp only
  have hNePicked :
      (UnknownMapPointOdds.trackedTypes.foldl (fun (a, p) x =>
        if p.isSome then (a, p)
        else
          let v := u.getOdds x
          if (!blacklist.contains x) && !(v < Dec.zero) then
            let a' := Dec.add a v
            if sample ≤ a' then (a', some x) else (a', none)
          else (a, none)) (Dec.zero, none)).2 ≠ some rt :=
    foldl_negative_never_picked u blacklist sample rt hNeg UnknownMapPointOdds.trackedTypes Dec.zero none (by intro h; cases h)
  cases hRes :
      (UnknownMapPointOdds.trackedTypes.foldl (fun (a, p) x =>
        if p.isSome then (a, p)
        else
          let v := u.getOdds x
          if (!blacklist.contains x) && !(v < Dec.zero) then
            let a' := Dec.add a v
            if sample ≤ a' then (a', some x) else (a', none)
          else (a, none)) (Dec.zero, none)).2 with
  | some pickedRt =>
      simp only [Option.getD_some]
      intro hEq; rw [hRes, hEq] at hNePicked; exact hNePicked rfl
  | none =>
      simp only [Option.getD_none, hEvent, Bool.not_false, ↓reduceIte]
      simp only [UnknownMapPointOdds.trackedTypes, List.mem_cons, List.not_mem_nil, or_false] at hTracked
      rcases hTracked with rfl | rfl | rfl | rfl <;> intro h <;> cases h

theorem relicGrabBag_pullFromFront_decreases_count (b : RelicGrabBag) (r : RelicRarity)
    (mid : ModelId) (hPull : (b.pullFromFront r).2 = some mid) :
    (b.pullFromFront r).1.totalCount + 1 = b.totalCount := by
  unfold RelicGrabBag.pullFromFront at hPull ⊢
  cases hFind : RelicGrabBag.findNonEmptyRarity b r with
  | some rr =>
      rw [hFind] at hPull
      dsimp only at hPull ⊢
      cases hLst : b.getDeque rr with
      | nil => rw [hLst] at hPull; cases hPull
      | cons hd tl =>
          rw [hLst] at hPull
          dsimp only at hPull ⊢
          cases rr <;> simp_all [RelicGrabBag.getDeque, RelicGrabBag.setDeque, RelicGrabBag.totalCount] <;> omega
  | none =>
      rw [hFind] at hPull
      dsimp only at hPull ⊢
      cases hFb : b.fallback with
      | nil => rw [hFb] at hPull; cases hPull
      | cons hd tl =>
          rw [hFb] at hPull
          simp [RelicGrabBag.totalCount, hFb]
          omega

/-- When a caller retains its previous state on a rejected movement, no navigation,
    resources, or RNG state can be consumed. -/
theorem expedition_missing_point_leaves_state (env : Sts2Model.Combat.EffectEnv)
    (s : Expedition) (dest : MapCoord) (room : RoomType)
    (hMap : s.phase = .map) (hMissing : s.nav.actMap.getPoint dest = none) :
    (match s.step env (.enterPoint dest room) with
      | .ok next => next
      | .error _ => s) = s := by
  rw [Expedition.missing_point_rejected env s dest room hMap hMissing]

/-- Every edge of the replacement path advances exactly one row, regardless
    of the types or number of intermediate rooms. -/
theorem linearActMap_step (route : List MapPointType) (u v : MapCoord)
    (h : (linearActMap route).hasEdge u v = true) :
    v.col = 3 ∧ v.row = u.row + 1 := by
  unfold ActMap.hasEdge ActMap.getPoint at h
  split at h
  · contradiction
  next p hp =>
    have pos := List.find?_some hp
    replace pos : p.coord = u := eq_of_beq pos
    have mem := List.mem_of_find?_eq_some hp
    simp only [linearActMap, List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨⟨kind,i⟩, _, rfl⟩ | rfl
    · simp at h
      subst u
      subst v
      exact ⟨rfl, rfl⟩
    · simp at h

/-- A fixed event path cannot advance the pity counters for other rooms,
    even if a caller supplied an initial ban on events. -/
theorem eventOnlyAct_roll (nav : RunNavigationState) (reg : Sts2Model.Hook.RunRelicRegistry)
    (base : List RoomType) (sample : Dec)
    (active : nav.eventOnlyAct = some nav.runState.currentActIndex) :
    nav.unknownOdds.rollFromSample (nav.unknownExclusions reg base) sample = (.event, nav.unknownOdds) := by
  simp [RunNavigationState.unknownExclusions, active, UnknownMapPointOdds.rollFromSample,
    UnknownMapPointOdds.trackedTypes]

/-- The vertical candidate is always legal, including when both diagonals cross. -/
theorem rawStep_exists (ps : List MapPoint) (src : MapCoord) (draw : List Nat × Rng)
    (perm : draw.1.Perm [src.col-1, src.col, min (src.col+1) 6]) :
    ∃ dst next, StandardMap.selectCoord ps src draw = .ok (dst, next) := by
  unfold StandardMap.selectCoord
  split
  next h =>
    have hm := perm.mem_iff.mpr
      (show src.col ∈ [src.col-1, src.col, min (src.col+1) 6] by simp)
    have := List.find?_eq_none.mp h src.col hm
    simp [StandardMap.crosses] at this
  next col h => exact ⟨_, _, rfl⟩

/-- Each interior edge is local, ascends by one, avoids reverse diagonals,
    and preserves the advanced stream regardless of how many directions were tried. -/
theorem rawStep_local (ps : List MapPoint) (src dst : MapCoord) (draw : List Nat × Rng) (next : Rng)
    (perm : draw.1.Perm [src.col-1, src.col, min (src.col+1) 6])
    (inside : src.col < 7) (ok : StandardMap.selectCoord ps src draw = .ok (dst,next)) :
    dst.col < 7 ∧ dst.row = src.row + 1 ∧ src.col ≤ dst.col + 1 ∧ dst.col ≤ src.col + 1 ∧
    StandardMap.crosses ps src dst.col = false ∧ next = draw.2 := by
  unfold StandardMap.selectCoord at ok
  split at ok
  · contradiction
  next col h =>
    have hm := perm.mem_iff.mp
      (List.mem_of_find?_eq_some h)
    have safe := List.find?_some h
    simp at safe hm
    cases ok
    exact ⟨by dsimp; omega, rfl, by dsimp; omega, by dsimp; omega, safe, rfl⟩

theorem nextCoord_succeeds (ps : List MapPoint) (src : MapCoord) (r : Rng) :
    ∃ dst next, StandardMap.nextCoord ps src r = .ok (dst, next) := by
  exact rawStep_exists ps src _ (Rng.unstableShuffle_perm _ r)

/-- Removing a pruned node removes every incident edge, leaving the other
    children in their original order. -/
theorem prunePoint_incidence (m : ActMap) (c : MapCoord) (p : MapPoint)
    (mem : p ∈ (StandardMap.removePoint m c).points) :
    p.coord ≠ c ∧ c ∉ p.children ∧ ∃ old ∈ m.points, old.coord = p.coord ∧
      old.pointType = p.pointType ∧ p.children = old.children.filter (· != c) := by
  simp only [StandardMap.removePoint, List.mem_filterMap] at mem
  obtain ⟨old,h,eq⟩ := mem
  split at eq
  · contradiction
  next ne =>
    cases eq
    exact ⟨by simpa using ne, by simp, old,h,rfl,rfl,rfl⟩

/-- Moving a point horizontally cannot alter the sequence of room types,
    floor numbers, or destination rows of any outgoing edges. -/
theorem relocate_preserves_layers (m : ActMap) (f : MapCoord → Nat) :
    let project := fun p : MapPoint => (p.coord.row, p.pointType, p.children.map MapCoord.row)
    (StandardMap.relocate m f).points.map project = m.points.map project := by
  simp only [StandardMap.relocate, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  have stable (c : MapCoord) :
      (if c.row == 0 || c.row ≥ m.mapLength then c else { c with col := f c }).row = c.row := by
    split <;> rfl
  simp only [stable, List.map_map]
  congr 2
  apply List.map_congr_left
  exact fun c _ => stable c

/-- The cursor accepts exactly the advertised choices, including free travel. -/
theorem previewStep_iff (nav : RunNavigationState) (reg : Sts2Model.Hook.RunRelicRegistry)
    (dest : MapCoord) (choices : List MapCoord) (h : nav.travelable reg = .ok choices) :
    (∃ next, nav.previewStep reg dest = .ok next) ↔ dest ∈ choices := by
  by_cases hm : dest ∈ choices <;>
    simp [RunNavigationState.previewStep, h, hm, bind, Except.bind, pure, Except.pure,
      throw, MonadExcept.throw]

/-- Successful preview steps extend the trace once and leave the generated
    graph, all random streams and the shared bag unchanged. -/
theorem previewStep_preserves_draws (nav next : RunNavigationState)
    (reg : Sts2Model.Hook.RunRelicRegistry) (dest : MapCoord)
    (h : nav.previewStep reg dest = .ok next) :
    next.visited = nav.visited ++ [dest] ∧ next.currentCoord = dest ∧
    next.actMap = nav.actMap ∧ next.runState.rngSet = nav.runState.rngSet ∧
    next.playerRngs = nav.playerRngs ∧ next.grabBag = nav.grabBag := by
  cases hc : nav.travelable reg with
  | error => simp [RunNavigationState.previewStep, hc, bind, Except.bind] at h
  | ok choices =>
    have hm := (previewStep_iff nav reg dest choices hc).mp ⟨next,h⟩
    simp [RunNavigationState.previewStep, hc, hm, bind, Except.bind, pure, Except.pure] at h
    subst next
    simp

end Sts2Proofs
