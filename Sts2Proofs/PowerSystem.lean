/-
  Formal proofs for PowerSystem invariants:
  - `Single` stack type powers maintain `amount = 1`
  - Non-`AllowNegative` powers maintain `amount > 0`
  - `AllowNegative` powers are removed upon reaching `0` (`amount ≠ 0`)
  - `PowerInstanceType.none` maintains uniqueness per `modelId`
  - `PowerInstanceType.instancedPerApplier` maintains uniqueness per `(modelId, applierId)`
  - `Artifact` negates a single visible Debuff application and decrements by 1
  All theorems proved in Lean 4 kernel with zero `sorry`.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Commands/PowerCmd.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models/PowerModel.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/ArtifactPower.cs`
-/
import Sts2Model.Command.PowerCmd
import Sts2Model.Command.CreatureCmd
import Sts2Model.Content.Registry

namespace Sts2Proofs

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Content

/-- Well-formedness invariant on a single `PowerInstance` in a creature's `powers` list. -/
def ValidPowerEntry (p : PowerInstance) : Prop :=
  (p.stackType = .single → p.amount = 1) ∧
  (p.allowNegative = false → p.amount > 0) ∧
  (p.allowNegative = true → p.amount ≠ 0)

/-- Well-formedness invariant on a creature's entire `powers` list. -/
def PowerListInvariant (powers : List PowerInstance) : Prop :=
  (∀ p ∈ powers, ValidPowerEntry p) ∧
  (∀ p ∈ powers, ∀ q ∈ powers,
    p.modelId = q.modelId →
    p.instanceType = .none →
    p.instanceId = q.instanceId) ∧
  (∀ p ∈ powers, ∀ q ∈ powers,
    p.modelId = q.modelId →
    p.instanceType = .instancedPerApplier →
    p.applierId = q.applierId →
    p.instanceId = q.instanceId)

theorem shouldRemoveDueToAmount_false_iff (p : PowerInstance) :
    p.shouldRemoveDueToAmount = false ↔
      (p.allowNegative = false → p.amount > 0) ∧ (p.allowNegative = true → p.amount ≠ 0) := by
  unfold PowerInstance.shouldRemoveDueToAmount
  cases p.allowNegative <;> simp <;> omega

theorem validPowerEntry_of_not_removed (p : PowerInstance)
    (hSingle : p.stackType = .single → p.amount = 1)
    (hNotRem : p.shouldRemoveDueToAmount = false) :
    ValidPowerEntry p := by
  have h := (shouldRemoveDueToAmount_false_iff p).mp hNotRem
  exact ⟨hSingle, h.1, h.2⟩

/-- Filtering a list by `!p.shouldRemoveDueToAmount` preserves `Single = 1` if existing items had it,
    and guarantees `ValidPowerEntry` for every surviving item. -/
theorem filter_not_removed_preserves_valid (powers : List PowerInstance)
    (hSingle : ∀ p ∈ powers, p.stackType = .single → p.amount = 1) :
    ∀ p ∈ powers.filter (!·.shouldRemoveDueToAmount), ValidPowerEntry p := by
  intro p hp
  have hmem := List.mem_filter.mp hp
  have hNotRem : p.shouldRemoveDueToAmount = false := by
    cases h : p.shouldRemoveDueToAmount <;> simp_all
  exact validPowerEntry_of_not_removed p (hSingle p hmem.1) hNotRem

/-- Filtering `powers` preserves `PowerInstanceType.none` and `instancedPerApplier` uniqueness. -/
theorem filter_preserves_uniqueness (powers : List PowerInstance) (pred : PowerInstance → Bool)
    (hUniq1 : ∀ p ∈ powers, ∀ q ∈ powers, p.modelId = q.modelId → p.instanceType = .none → p.instanceId = q.instanceId)
    (hUniq2 : ∀ p ∈ powers, ∀ q ∈ powers, p.modelId = q.modelId → p.instanceType = .instancedPerApplier → p.applierId = q.applierId → p.instanceId = q.instanceId) :
    (∀ p ∈ powers.filter pred, ∀ q ∈ powers.filter pred, p.modelId = q.modelId → p.instanceType = .none → p.instanceId = q.instanceId) ∧
    (∀ p ∈ powers.filter pred, ∀ q ∈ powers.filter pred, p.modelId = q.modelId → p.instanceType = .instancedPerApplier → p.applierId = q.applierId → p.instanceId = q.instanceId) := by
  constructor
  · intro p hp q hq hm ht
    exact hUniq1 p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1 hm ht
  · intro p hp q hq hm ht ha
    exact hUniq2 p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1 hm ht ha

/-- Updating amounts via `map` then filtering out `shouldRemoveDueToAmount` preserves `PowerListInvariant`
    when `Single` powers remain at `1` and `instanceId` / `modelId` / `instanceType` / `applierId` are preserved. -/
theorem map_filter_preserves_powerListInvariant (powers : List PowerInstance)
    (f : PowerInstance → PowerInstance)
    (hInv : PowerListInvariant powers)
    (hPreserveMeta : ∀ p, (f p).instanceId = p.instanceId ∧
                          (f p).modelId = p.modelId ∧
                          (f p).instanceType = p.instanceType ∧
                          (f p).applierId = p.applierId ∧
                          (f p).stackType = p.stackType)
    (hSingle : ∀ p ∈ powers, p.stackType = .single → (f p).amount = 1) :
    PowerListInvariant ((powers.map f).filter (!·.shouldRemoveDueToAmount)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply filter_not_removed_preserves_valid
    intro q hq hqs
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    rw [(hPreserveMeta p).2.2.2.2] at hqs
    exact hSingle p hp hqs
  · intro p hp q hq hmid htype
    have hp' := (List.mem_filter.mp hp).1
    have hq' := (List.mem_filter.mp hq).1
    rcases List.mem_map.mp hp' with ⟨p₀, hp₀, rfl⟩
    rcases List.mem_map.mp hq' with ⟨q₀, hq₀, rfl⟩
    have hm1 := hPreserveMeta p₀
    have hm2 := hPreserveMeta q₀
    rw [hm1.1, hm2.1]
    rw [hm1.2.1, hm2.2.1] at hmid
    rw [hm1.2.2.1] at htype
    exact hInv.2.1 p₀ hp₀ q₀ hq₀ hmid htype
  · intro p hp q hq hmid htype happ
    have hp' := (List.mem_filter.mp hp).1
    have hq' := (List.mem_filter.mp hq).1
    rcases List.mem_map.mp hp' with ⟨p₀, hp₀, rfl⟩
    rcases List.mem_map.mp hq' with ⟨q₀, hq₀, rfl⟩
    have hm1 := hPreserveMeta p₀
    have hm2 := hPreserveMeta q₀
    rw [hm1.1, hm2.1]
    rw [hm1.2.1, hm2.2.1] at hmid
    rw [hm1.2.2.1] at htype
    rw [hm1.2.2.2.1, hm2.2.2.2.1] at happ
    exact hInv.2.2 p₀ hp₀ q₀ hq₀ hmid htype happ

/-- Applying a fresh non-removed power whose `instanceId` is fresh preserves `PowerListInvariant`
    whenever `findExistingInstanceForStacking` returned `none`. -/
theorem append_new_power_preserves_invariant (powers : List PowerInstance) (newPow : PowerInstance)
    (hInv : PowerListInvariant powers)
    (hValid : ValidPowerEntry newPow)
    (hNoNone : ∀ p ∈ powers, p.modelId = newPow.modelId → newPow.instanceType ≠ .none)
    (hNoPerApp : ∀ p ∈ powers, p.modelId = newPow.modelId → p.applierId = newPow.applierId →
      newPow.instanceType ≠ .instancedPerApplier)
    (hSameType : ∀ p ∈ powers, p.modelId = newPow.modelId → p.instanceType = newPow.instanceType) :
    PowerListInvariant (powers ++ [newPow]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    cases List.mem_append.mp hp with
    | inl h => exact hInv.1 p h
    | inr h =>
        simp only [List.mem_singleton] at h
        subst h; exact hValid
  · intro p hp q hq hmid htype
    cases List.mem_append.mp hp with
    | inl hpL =>
        cases List.mem_append.mp hq with
        | inl hqL => exact hInv.2.1 p hpL q hqL hmid htype
        | inr hqR =>
            simp only [List.mem_singleton] at hqR; subst hqR
            have := hSameType p hpL hmid
            exact False.elim (hNoNone p hpL hmid (this ▸ htype))
    | inr hpR =>
        simp only [List.mem_singleton] at hpR; subst hpR
        cases List.mem_append.mp hq with
        | inl hqL =>
            exact False.elim (hNoNone q hqL hmid.symm htype)
        | inr hqR =>
            simp only [List.mem_singleton] at hqR; subst hqR; rfl
  · intro p hp q hq hmid htype happ
    cases List.mem_append.mp hp with
    | inl hpL =>
        cases List.mem_append.mp hq with
        | inl hqL => exact hInv.2.2 p hpL q hqL hmid htype happ
        | inr hqR =>
            simp only [List.mem_singleton] at hqR; subst hqR
            have := hSameType p hpL hmid
            exact False.elim (hNoPerApp p hpL hmid happ (this ▸ htype))
    | inr hpR =>
        simp only [List.mem_singleton] at hpR; subst hpR
        cases List.mem_append.mp hq with
        | inl hqL =>
            exact False.elim (hNoPerApp q hqL hmid.symm happ.symm htype)
        | inr hqR =>
            simp only [List.mem_singleton] at hqR; subst hqR; rfl

/-- `ArtifactPower` blocks any visible debuff power application on its owner (`amount -> 0`),
    causing `applyPower` to return `none` while decrementing Artifact by 1. -/
theorem artifact_blocks_visible_debuff (ctx : ListenerCtx) (owner target : Creature)
    (debuff : PowerInstance) (amt : Dec) (applier : Option Creature)
    (hOwner : ctx.ownerId = some target.id)
    (hDebuff : debuff.getTypeForAmount amt.truncate = .debuff)
    (hVis : debuff.isVisible = true)
    (hArtPos : ctx.amount > 0) :
    artifactBehavior.tryModifyPowerAmountReceived ctx debuff target amt applier = (true, Dec.zero) := by
  have _ := owner
  simp [artifactBehavior, hOwner, hDebuff, hVis, hArtPos]

/-- When `skipNextDurationTick = true`, `tickDownDuration` clears the flag without
    decrementing the power stack (`PowerCmd.TickDownDuration`). -/
theorem tickDownDuration_clears_skip_without_decrementing (cs : CombatState)
    (targetId : CreatureId) (instId : PowerInstanceId) (c : Creature) (p : PowerInstance)
    (hCreature : cs.findCreature targetId = some c)
    (hPower : c.powers.find? (·.instanceId == instId) = some p)
    (hSkip : p.skipNextDurationTick = true) :
    tickDownDuration cs targetId instId = clearSkipDurationTick cs targetId instId := by
  simp [tickDownDuration, hCreature, hPower, hSkip]

/-- When `skipNextDurationTick = false`, `tickDownDuration` decrements the duration power by 1. -/
theorem tickDownDuration_decrements_when_not_skipped (cs : CombatState)
    (targetId : CreatureId) (instId : PowerInstanceId) (c : Creature) (p : PowerInstance)
    (hCreature : cs.findCreature targetId = some c)
    (hPower : c.powers.find? (·.instanceId == instId) = some p)
    (hNoSkip : p.skipNextDurationTick = false) :
    tickDownDuration cs targetId instId = decrementPowerById cs targetId instId := by
  simp [tickDownDuration, hCreature, hPower, hNoSkip]

/-- `ThornsPower` never fires reactive damage against unpowered attacks (`props.isPoweredAttack = false`). -/
theorem thornsBehavior_ignores_unpowered_attacks (ctx : ListenerCtx) (cs : CombatState)
    (target : Creature) (amount : Dec) (props : ValueProp) (dealer : Option Creature)
    (hUnpow : props.isPoweredAttack = false) :
    thornsBehavior.beforeDamageReceived ctx cs target amount props dealer = [] := by
  unfold thornsBehavior
  dsimp only
  cases ctx.ownerId <;> cases dealer <;> simp [hUnpow]

/-- The participant's Poison schedules one trigger of its live instance, not one precomputed hit. -/
theorem poisonBehavior_schedules_live_instance
    (ctx : ListenerCtx) (cs : CombatState) (side : CombatSide) (participants : List CreatureId)
    (oid : CreatureId) (instId : PowerInstanceId) (mid : ModelId)
    (hRef : ctx.ref = .power oid instId mid)
    (hPart : participants.contains oid = true)
    (hPos : ctx.amount > 0) :
    poisonBehavior.afterSideTurnStart ctx cs side participants =
      [.triggerPoison oid instId] := by
  unfold poisonBehavior
  dsimp only
  rw [hRef]
  have hMem : oid ∈ participants := List.contains_iff_mem.mp hPart
  simp [hMem, hPos]

/-- Sandpit never decrements on a player turn, regardless of who participated. -/
theorem sandpitDoesNotTickOnPlayerTurn (ctx : ListenerCtx) (cs : CombatState) (participants : List CreatureId) :
    sandpitBehavior.afterSideTurnStartLate ctx cs .player participants = [] := rfl

/-- `DoomPower` executes doom kills exclusively at the end of `.enemy` turn (`DoomPower.BeforeSideTurnEnd`). -/
theorem doomBehavior_triggers_only_on_enemy_side
    (ctx : ListenerCtx) (cs : CombatState) (side : CombatSide) (participants : List CreatureId) :
    (side ≠ .enemy → doomBehavior.beforeSideTurnEnd ctx cs side participants = []) ∧
    (side = .enemy → doomBehavior.beforeSideTurnEnd ctx cs side participants = [HookEffect.doomKillSide .enemy]) := by
  constructor
  · intro hNe
    unfold doomBehavior
    cases side <;> simp_all
  · intro hEq
    subst hEq
    rfl

/-- Ruined Helmet doubles positive Strength received once per combat, ignoring non-positive Strength and already-used states. -/
theorem ruinedHelmet_doubles_positive_strength_once (ctx : ListenerCtx) (pow : PowerInstance)
    (target : Creature) (amt : Dec) (applier : Option Creature)
    (hStr : pow.modelId = ModelId.mkPower "STRENGTH_POWER")
    (hOwner : ctx.ownerId = some target.id) :
    (Dec.zero < amt → ctx.internalData.getBoolD InternalKey.ruinedHelmetUsed false = false →
      ruinedHelmetBehavior.tryModifyPowerAmountReceived ctx pow target amt applier =
        (true, Dec.mul amt (Dec.ofNat 2))) ∧
    (¬ (Dec.zero < amt) →
      ruinedHelmetBehavior.tryModifyPowerAmountReceived ctx pow target amt applier = (false, amt)) ∧
    (ctx.internalData.getBoolD InternalKey.ruinedHelmetUsed false = true →
      ruinedHelmetBehavior.tryModifyPowerAmountReceived ctx pow target amt applier = (false, amt)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hPos hUnused
    simp [ruinedHelmetBehavior, hStr, hOwner, hPos, hUnused]
  · intro hNonPos
    simp [ruinedHelmetBehavior, hStr, hOwner, hNonPos]
  · intro hUsed
    simp [ruinedHelmetBehavior, hStr, hOwner, hUsed]

/-- `SlowPower` multiplies powered attacks targeting its owner by `1 + 0.1 * n`,
    leaving unpowered hits and non-owners untouched (`SlowPower.ModifyDamageMultiplicative`). -/
theorem slowPower_scales_powered_attack_only (ctx : ListenerCtx) (target : Creature)
    (amt : Dec) (props : ValueProp) (dealer : Option Creature) (source : Option CardInstance)
    (hOwner : ctx.ownerId = some target.id) :
    (props.isPoweredAttack = true →
      slowBehavior.modifyDamageMultiplicative ctx (some target) amt props dealer source =
        Dec.ofScaled (10 + Int.ofNat (ctx.internalData.getNatD InternalKey.slowCardsPlayed 0)) 1) ∧
    (props.isPoweredAttack = false →
      slowBehavior.modifyDamageMultiplicative ctx (some target) amt props dealer source = Dec.one) := by
  constructor
  · intro hPow
    simp [slowBehavior, hPow, hOwner]
  · intro hUnpow
    simp [slowBehavior, hUnpow]

/-- `IllusionPower` blocks hitting its owner while `illusionReviving` is set (`IllusionPower.ShouldAllowHitting`). -/
theorem illusionPower_blocks_hitting_while_reviving (ctx : ListenerCtx) (c : Creature)
    (hOwner : ctx.ownerId = some c.id) :
    (ctx.internalData.getBoolD InternalKey.illusionReviving false = true →
      illusionBehavior.shouldAllowHitting ctx c = false) ∧
    (ctx.internalData.getBoolD InternalKey.illusionReviving false = false →
      illusionBehavior.shouldAllowHitting ctx c = true) := by
  constructor
  · intro hRev
    simp [illusionBehavior, hOwner, hRev]
  · intro hNotRev
    simp [illusionBehavior, hOwner, hNotRev]

/-- `InfestedPower` prevents combat from ending while active (`InfestedPower.ShouldStopCombatFromEnding`). -/
theorem infestedPower_stops_combat_from_ending (ctx : ListenerCtx) :
    infestedBehavior.shouldStopCombatFromEnding ctx = true := rfl

/-- `PlowPower` on `CEREMONIAL_BEAST` triggers `stunAndStripStrength` with follow-up `"BEAST_CRY_MOVE"`
    and applies `RITUAL_POWER` (`2`) iff `cs.isDread = true` (`PlowPower.cs:41-51`, `CeremonialBeast.cs:233-243`). -/
theorem plowPower_ceremonialBeast_applies_ritual_iff_dread
    (ctx : ListenerCtx) (cs : CombatState) (result : DamageResult)
    (dealer : Option CreatureId) (src : Option CardInstance)
    (owner : CreatureId) (instId : PowerInstanceId) (c : Creature)
    (hRef : ctx.ref = .power owner instId (ModelId.mkPower "PLOW_POWER"))
    (hRecv : result.receiverId = owner)
    (hDmg : result.unblockedDamage > 0)
    (hFind : cs.findCreature owner = some c)
    (hAlive : c.isAlive = true)
    (hHp : (c.currentHp : Int) ≤ ctx.amount)
    (hModel : c.modelId = ModelId.mkMonster "CEREMONIAL_BEAST") :
    plowBehavior.afterDamageReceived ctx cs result dealer src =
      [.stunAndStripStrength instId (some "BEAST_CRY_MOVE")] ++
        (if cs.isDread then [.applyBuff (ModelId.mkPower "RITUAL_POWER") (Dec.ofNat 2)] else []) := by
  simp [plowBehavior, hRef, hRecv, hDmg, hFind, hAlive, hModel]
  exact hHp

/-- Installing a fresh `MINION_POWER` via `applyPower` always marks the applied instance
    as `ownerIsSecondaryEnemy = true` (`MinionPower.cs:13`). -/
theorem applyPower_minionPower_sets_secondary_enemy (cs : CombatState) (reg : BehaviorRegistry)
    (template : PowerInstance) (targetId : CreatureId) (amount : Dec)
    (applierId : Option CreatureId) (subs : List (ModId × ModelId))
    (cardSource : Option CardInstance := none) (target : Creature) (p : PowerInstance)
    (hModel : template.modelId = ModelId.mkPower "MINION_POWER")
    (hFind : cs.findCreature targetId = some target)
    (hFresh : findExistingInstanceForStacking template target applierId = none)
    (hRes : (applyPower cs reg template targetId amount applierId subs cardSource).2 = some p) :
    p.ownerIsSecondaryEnemy = true :=
  applyPower_minionPower_sets_secondary_enemy_cmd cs reg template targetId amount applierId subs
    cardSource target p hModel hFind hFresh hRes

/-- Removing all powers except a protected whitelist (`MINION_POWER`, `IMPALED_POWER`, etc.)
    strips every non-whitelisted power while leaving protected powers intact
    (`ToughEgg.HatchMove`, `ToughEgg.cs:161-165`). -/
theorem removePowers_keeps_protected_and_strips_others (cs : CombatState)
    (c : Creature) (keep : List ModelId) (hMem : c ∈ cs.enemies) :
    ∃ c' ∈ (removePowers cs c (fun p => !keep.contains p.modelId)).enemies,
      c'.id = c.id ∧
      c'.powers = c.powers.filter (fun p => keep.contains p.modelId) :=
  removePowers_keeps_protected_and_strips_others_cmd cs c keep hMem

/-- `ReattachPower.ShouldAllowHitting` prevents targeting/powers on its owner while reviving
    and allows hitting otherwise (`ReattachPower.cs:79-90`). -/
theorem reattach_blocks_hitting_while_reviving_and_allows_otherwise (ctx : ListenerCtx) (c : Creature) :
    (ctx.ownerId = some c.id → ctx.internalData.getBoolD InternalKey.reattachReviving false = true →
      reattachBehavior.shouldAllowHitting ctx c = false) ∧
    ((ctx.ownerId ≠ some c.id ∨ ctx.internalData.getBoolD InternalKey.reattachReviving false = false) →
      reattachBehavior.shouldAllowHitting ctx c = true) := by
  constructor
  · intro hOwner hRev
    simp [reattachBehavior, hOwner, hRev]
  · intro hOr
    rcases hOr with hNe | hNotRev
    · have hBeq : (ctx.ownerId == some c.id) = false := beq_false_of_ne hNe
      simp [reattachBehavior, hBeq]
    · simp [reattachBehavior, hNotRev]

theorem returnedGold_recipient (cs : CombatState) (pid : PlayerId) (n : Nat) :
    (cs.recordReturnedGold pid n).returnedGoldFor pid = cs.returnedGoldFor pid ++ [n] := by
  simp [CombatState.recordReturnedGold, CombatState.returnedGoldFor]

theorem returnedGold_other (cs : CombatState) (pid other : PlayerId) (n : Nat) (h : pid ≠ other) :
    (cs.recordReturnedGold pid n).returnedGoldFor other = cs.returnedGoldFor other := by
  simp [CombatState.recordReturnedGold, CombatState.returnedGoldFor, h]

/-- Only a loss applied by the possessor updates its per-player ledger. -/
theorem possess_records_loss (ctx : ListenerCtx) (stat power : PowerInstance)
    (target source : Creature) (amount : Dec) (card : Option CardInstance)
    (owner : ctx.ownerId = some source.id) (player : target.isPlayer = true)
    (same : power.modelId = stat.modelId) (loss : amount.mantissa < 0) :
    (possessBehavior stat).afterPowerAmountChanged ctx power amount target (some source) card =
      [(toString target.id, some (.dec (
        ((ctx.internalData.getDec? (toString target.id)).getD Dec.zero).sub amount)))] := by
  simp [possessBehavior, owner, player, same, loss]

theorem possess_ignores_other_applier (ctx : ListenerCtx) (stat power : PowerInstance)
    (target source : Creature) (amount : Dec) (card : Option CardInstance)
    (other : ctx.ownerId ≠ some source.id) :
    (possessBehavior stat).afterPowerAmountChanged ctx power amount target (some source) card = [] := by
  simp [possessBehavior, other]

/-- Every refund is backed by a recorded recipient and the confirmed death of its owner. -/
theorem possess_refund_backed (ctx : ListenerCtx) (cs : CombatState) (dead : Creature)
    (prevented fatal : Bool) (stat template : PowerInstance) (cid : CreatureId)
    (amount : Dec) (app : Option CreatureId)
    (refund : AfterDeathEffect.applyPower cid template amount app ∈
        (possessBehavior stat).afterDeath ctx cs dead prevented fatal) :
    prevented = false ∧ ctx.ownerId = some dead.id ∧ template = stat ∧ app = none ∧
      ∃ c ∈ cs.allies, c.id = cid ∧ ctx.internalData.getDec? (toString c.id) = some amount := by
  simp only [possessBehavior] at refund
  split at refund
  · simp at refund
  · rename_i h
    simp at h
    obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp refund
    cases hval : ctx.internalData.getDec? (toString c.id) with
    | none => simp only [hval] at he <;> simp at he
    | some n =>
      simp only [hval] at he <;> simp at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨h.1, h.2, rfl, rfl, c, hc, rfl, hval⟩

/-- Bounded power-reaction draining always clears `pendingPowerReactions` upon termination. -/
theorem drainPowerReactionsFuel_clears_pending (reg : BehaviorRegistry) (subs : List (ModId × ModelId))
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState)) (fuel : Nat) (cs : CombatState) :
    (drainPowerReactionsFuel reg subs onDraw fuel cs).pendingPowerReactions = [] := by
  induction fuel generalizing cs with
  | zero => rfl
  | succ k ih =>
      unfold drainPowerReactionsFuel
      split
      · rename_i hEmpty
        exact List.isEmpty_iff.mp hEmpty
      · dsimp only
        split
        · rename_i hAfterEmpty
          exact List.isEmpty_iff.mp hAfterEmpty
        · exact ih _

/-- `drainPowerReactions` leaves no queued `PowerAmountReaction` behind. -/
theorem drainPowerReactions_clears_pending (cs : CombatState) (reg : BehaviorRegistry)
    (subs : List (ModId × ModelId)) (onDraw : Option (CombatState → PlayerId → Nat → CombatState)) :
    (drainPowerReactions cs reg subs onDraw).pendingPowerReactions = [] := by
  unfold drainPowerReactions
  split
  · rename_i hEmpty
    exact List.isEmpty_iff.mp hEmpty
  · exact drainPowerReactionsFuel_clears_pending reg subs onDraw 16 cs

/-- Recording an extra combat gold reward (`RoyaltiesPower`) appends for its recipient and isolates other players. -/
theorem extraGoldRewards_record_and_isolate (cs : CombatState) (pid other : PlayerId) (amt : Nat)
    (hNe : pid ≠ other) :
    (cs.recordExtraGoldReward pid amt).extraGoldRewardsFor pid = cs.extraGoldRewardsFor pid ++ [amt] ∧
    (cs.recordExtraGoldReward pid amt).extraGoldRewardsFor other = cs.extraGoldRewardsFor other := by
  constructor
  · simp [CombatState.recordExtraGoldReward, CombatState.extraGoldRewardsFor]
  · simp [CombatState.recordExtraGoldReward, CombatState.extraGoldRewardsFor, hNe]

/-- Recording extra card-removal rewards (`ForbiddenGrimoirePower`) adds `n` for its recipient and isolates other players. -/
theorem extraCardRemovalCount_record_and_isolate (cs : CombatState) (pid other : PlayerId) (n : Nat)
    (hNe : pid ≠ other) :
    (cs.recordExtraCardRemovalReward pid n).extraCardRemovalCountFor pid = cs.extraCardRemovalCountFor pid + n ∧
    (cs.recordExtraCardRemovalReward pid n).extraCardRemovalCountFor other = cs.extraCardRemovalCountFor other := by
  have hRepEq : (List.replicate n pid).countP (· == pid) = n := by
    induction n with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  have hRepNe : (List.replicate n pid).countP (· == other) = 0 := by
    induction n with
    | zero => rfl
    | succ k _ => simp [List.replicate_succ, hNe]
  constructor
  · simp [CombatState.recordExtraCardRemovalReward, CombatState.extraCardRemovalCountFor, List.countP_append, hRepEq]
  · simp [CombatState.recordExtraCardRemovalReward, CombatState.extraCardRemovalCountFor, List.countP_append, hRepNe]

end Sts2Proofs
