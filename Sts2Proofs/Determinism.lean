/-
  Formal proofs of PRNG bit-level determinism, Fisher-Yates shuffle determinism & invariants,
  and 100% multiplayer ActionQueue determinism (identical initial state + identical RNG seed +
  identical GameAction sequence => identical final CombatState and history).
  All theorems proved in Lean 4 kernel with zero `sorry`.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Random/MegaRandom.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Random/Rng.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.GameActions/ActionExecutor.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Combat/CombatManager.cs`
-/
import Sts2Model.Combat.TurnLoop

namespace Sts2Proofs

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Combat

theorem splitmix64_deterministic (x₁ x₂ : UInt64) (h : x₁ = x₂) :
    splitmix64 x₁ = splitmix64 x₂ :=
  congrArg splitmix64 h

theorem xoshiro_ofSeed_deterministic (s₁ s₂ : UInt64) (h : s₁ = s₂) :
    MegaRandom.ofSeed s₁ = MegaRandom.ofSeed s₂ :=
  congrArg MegaRandom.ofSeed h

theorem xoshiro_nextULong_deterministic (m₁ m₂ : MegaRandom) (h : m₁ = m₂) :
    m₁.nextULong = m₂.nextULong :=
  congrArg MegaRandom.nextULong h

def repeatStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => repeatStep f n (f x)

theorem rng_nextULong_stream_deterministic (seed₁ seed₂ : UInt64) (n : Nat) (h : seed₁ = seed₂) :
    let step : UInt64 × Rng → UInt64 × Rng := fun (_, r) => r.nextULong
    repeatStep step n (0, Rng.ofSeed seed₁) = repeatStep step n (0, Rng.ofSeed seed₂) := by
  subst h; rfl

theorem unstableShuffle_deterministic {α : Type} (xs₁ xs₂ : List α) (r₁ r₂ : Rng)
    (hx : xs₁ = xs₂) (hr : r₁ = r₂) :
    Rng.unstableShuffle xs₁ r₁ = Rng.unstableShuffle xs₂ r₂ := by
  subst hx; subst hr; rfl

theorem unstableShuffle_preserves_length {α : Type} (xs : List α) (r : Rng) :
    (Rng.unstableShuffle xs r).1.length = xs.length :=
  Rng.unstableShuffle_length xs r

theorem unstableShuffle_preserves_elements {α : Type} (xs : List α) (r : Rng) :
    (Rng.unstableShuffle xs r).1.Perm xs :=
  Rng.unstableShuffle_perm xs r

/-- Multiplayer ActionQueue determinism: two peers starting from identical `CombatState`,
    `ActionExecutorState`, `BehaviorRegistry`, and `ActionQueue` reach bit-for-bit identical
    final `CombatState`, `history`, `rng`, and `ActionExecutorState`. -/
theorem actionQueue_multiplayer_deterministic
    (cs₁ cs₂ : CombatState) (exec₁ exec₂ : ActionExecutorState)
    (reg₁ reg₂ : BehaviorRegistry) (q₁ q₂ : ActionQueue)
    (eff₁ eff₂ : CombatState → CardPlay → CombatState)
    (mods₁ mods₂ : List (ModId × ModelId))
    (hCs : cs₁ = cs₂) (hExec : exec₁ = exec₂) (hReg : reg₁ = reg₂)
    (hQ : q₁ = q₂) (hEff : eff₁ = eff₂) (hMods : mods₁ = mods₂) :
    executeActionQueue cs₁ exec₁ reg₁ q₁ eff₁ mods₁ =
    executeActionQueue cs₂ exec₂ reg₂ q₂ eff₂ mods₂ := by
  subst hCs; subst hExec; subst hReg; subst hQ; subst hEff; subst hMods; rfl

/-- Executing an ActionQueue from identical seeds produces identical RNG states and combat history. -/
theorem actionQueue_preserves_sync_invariants
    (seed : UInt64) (cs₁ cs₂ : CombatState) (exec : ActionExecutorState)
    (reg : BehaviorRegistry) (q : ActionQueue)
    (eff : CombatState → CardPlay → CombatState) (mods : List (ModId × ModelId))
    (hSync : { cs₁ with rng := Rng.ofSeed seed } = { cs₂ with rng := Rng.ofSeed seed }) :
    let out₁ := executeActionQueue { cs₁ with rng := Rng.ofSeed seed } exec reg q eff mods
    let out₂ := executeActionQueue { cs₂ with rng := Rng.ofSeed seed } exec reg q eff mods
    out₁.1.rng = out₂.1.rng ∧ out₁.1.history = out₂.1.history ∧ out₁ = out₂ := by
  rw [hSync]
  exact ⟨rfl, rfl, rfl⟩

/-- An empty `ActionQueue` leaves `CombatState` and `ActionExecutorState` unchanged. -/
theorem actionQueue_nil (cs : CombatState) (exec : ActionExecutorState)
    (reg : BehaviorRegistry) (eff : CombatState → CardPlay → CombatState)
    (mods : List (ModId × ModelId)) :
    executeActionQueue cs exec reg [] eff mods = (cs, exec) := rfl

/-- Executing `q₁ ++ q₂` equals executing `q₁` followed by `q₂` (associativity of multiplayer replay). -/
theorem actionQueue_append (cs : CombatState) (exec : ActionExecutorState)
    (reg : BehaviorRegistry) (q₁ q₂ : ActionQueue)
    (eff : CombatState → CardPlay → CombatState) (mods : List (ModId × ModelId)) :
    executeActionQueue cs exec reg (q₁ ++ q₂) eff mods =
      let (cs', exec') := executeActionQueue cs exec reg q₁ eff mods
      executeActionQueue cs' exec' reg q₂ eff mods := by
  unfold executeActionQueue
  simp [List.foldl_append]

/-- Kernel-verified bit-exact XXH64 (`seed = 0`) across all 16 native `RunRngSet` /
    `PlayerRngSet` stream offsets (`RunRngSet.cs`, `PlayerRngSet.cs`). -/
theorem xxh64String_matches_native_rng_streams :
    xxh64String "up_front" = 0x1a8a7b60da243e80 ∧
    xxh64String "shuffle" = 0x2ad1d778c87c9714 ∧
    xxh64String "unknown_map_point" = 0x9800ef3164594356 ∧
    xxh64String "combat_card_generation" = 0xa2a21eef44216b8e ∧
    xxh64String "combat_potion_generation" = 0x9ea3163cfeb05ac2 ∧
    xxh64String "combat_card_selection" = 0x54a326ec000e7a0a ∧
    xxh64String "combat_energy_costs" = 0xb2aee0c22bb1887f ∧
    xxh64String "combat_targets" = 0x5ff62452ac6b3ac2 ∧
    xxh64String "monster_ai" = 0x5aceec82dac3a1a7 ∧
    xxh64String "niche" = 0x1713d477d45afac5 ∧
    xxh64String "combat_orbs" = 0x917d243addb36d52 ∧
    xxh64String "treasure_room_relics" = 0x5e4180a0a992aed6 ∧
    xxh64String "rewards" = 0x20f3bf5504146bb3 ∧
    xxh64String "shops" = 0xda13890c3383cb6b ∧
    xxh64String "transformations" = 0xb8623d6522d877f5 ∧
    xxh64String "non_combat_generation" = 0xb19cddd49c062d88 := by decide

theorem forEncounter_deterministic (s₁ s₂ : UInt64) (f₁ f₂ : Nat) (e₁ e₂ : String)
    (hs : s₁ = s₂) (hf : f₁ = f₂) (he : e₁ = e₂) :
    Rng.forEncounter s₁ f₁ e₁ = Rng.forEncounter s₂ f₂ e₂ := by
  subst hs; subst hf; subst he; rfl

theorem nextItem_nil {α : Type} (r : Rng) : Rng.nextItem ([] : List α) r = (none, r) := rfl

theorem nextItem_nonempty {α : Type} (x : α) (xs : List α) (r : Rng) :
    (Rng.nextItem (x :: xs) r).1.isSome = true ∧
    (Rng.nextItem (x :: xs) r).2.counter = r.counter + 1 := by
  unfold Rng.nextItem
  dsimp only
  have hlt : (r.nextInt (x :: xs).length).1 < (x :: xs).length :=
    Rng.nextInt_lt r (by simp)
  rw [List.getElem?_eq_getElem hlt]
  exact ⟨rfl, rfl⟩

/-- A weighted slot can repeat candidates in its pool, but cannot introduce a new one. -/
theorem nextItem_mem {α : Type} {pool : List α} {r : Rng} {a : α}
    (h : (r.nextItem pool).1 = some a) : a ∈ pool := by
  cases pool with
  | nil => simp [Rng.nextItem] at h
  | cons x xs =>
    simp only [Rng.nextItem] at h
    exact List.mem_of_getElem? h

/-- Shuffled displays (Neow's positives, Tanx, Nonupeipe) take exactly the
    requested number of distinct eligible options when there are enough. -/
theorem takeRandom_distinct_eligible {α : Type} (pool : List α) (n : Nat) (r : Rng)
    (unique : pool.Nodup) (enough : n ≤ pool.length) :
    let shown := (Rng.takeRandom pool n r).1
    shown.length = n ∧ shown.Nodup ∧ shown ⊆ pool := by
  have perm := Rng.unstableShuffle_perm pool r
  change ((Rng.unstableShuffle pool r).1.take n).length = n ∧
    ((Rng.unstableShuffle pool r).1.take n).Nodup ∧ (Rng.unstableShuffle pool r).1.take n ⊆ pool
  exact ⟨by rw [List.length_take, perm.length_eq, Nat.min_eq_left enough],
    (perm.nodup_iff.mpr unique).take, fun _ hm => perm.mem_iff.mp (List.mem_of_mem_take hm)⟩

theorem rollSpawnHp_consumes_one (cs : CombatState) (spec rolled : SpawnMonsterSpec)
    (factor : Dec) (rng next : Rng)
    (h : Sts2Model.Command.rollSpawnHp cs spec factor rng = .ok (rolled, next)) :
    next.counter = rng.counter + 1 := by
  unfold Sts2Model.Command.rollSpawnHp at h
  dsimp only at h
  split at h
  · rename_i hp r heq
    have draw (pool : List Nat) (hr : Rng.nextItem pool rng = (some hp, r)) : r.counter = rng.counter + 1 := by
      cases pool with
      | nil => simp [Rng.nextItem] at hr
      | cons x xs =>
          have ht := (nextItem_nonempty x xs rng).2
          rw [hr] at ht
          exact ht
    simp only [Except.pure, pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ draw _ heq
  · contradiction

end Sts2Proofs
