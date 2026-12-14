/-
  Formal proofs for STS2 damage, block, HP-loss, and Osty redirection pipelines.
  All theorems proved in Lean 4 kernel with zero `sorry`.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Hooks/Hook.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Commands/CreatureCmd.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Entities.Creatures/Creature.cs`
-/
import Sts2Model.Hook.Pipeline
import Sts2Model.Command.AttackCommand
import Sts2Model.Content.Registry

namespace Sts2Proofs

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Content

theorem modifyDamageWithListeners_nonneg (listeners : List ListenerCtx) (reg : BehaviorRegistry)
    (target dealer : Option Creature) (damage : Dec) (props : ValueProp)
    (cardSource : Option CardInstance) (hookType : ModifyDamageHookType) :
    Dec.nonneg (modifyDamageWithListeners listeners reg target dealer damage props cardSource hookType).1 := by
  unfold modifyDamageWithListeners
  exact Dec.nonneg_maxZero _

theorem modifyDamage_nonneg (cs : CombatState) (reg : BehaviorRegistry)
    (target dealer : Option Creature) (damage : Dec) (props : ValueProp)
    (cardSource : Option CardInstance) (hookType : ModifyDamageHookType)
    (modSubscribers : List (ModId × ModelId) := []) :
    Dec.nonneg (modifyDamage cs reg target dealer damage props cardSource hookType modSubscribers).1 :=
  modifyDamageWithListeners_nonneg ..

theorem modifyBlockWithListeners_nonneg (listeners : List ListenerCtx) (reg : BehaviorRegistry)
    (target : Creature) (block : Dec) (props : ValueProp) (cardSource : Option CardInstance) :
    Dec.nonneg (modifyBlockWithListeners listeners reg target block props cardSource).1 := by
  unfold modifyBlockWithListeners
  exact Dec.nonneg_maxZero _

theorem modifyBlock_nonneg (cs : CombatState) (reg : BehaviorRegistry)
    (target : Creature) (block : Dec) (props : ValueProp) (cardSource : Option CardInstance)
    (modSubscribers : List (ModId × ModelId) := []) :
    Dec.nonneg (modifyBlock cs reg target block props cardSource modSubscribers).1 :=
  modifyBlockWithListeners_nonneg ..

private def capFoldStep (reg : BehaviorRegistry) (target : Option Creature) (props : ValueProp)
    (dealer : Option Creature) (cardSource : Option CardInstance)
    (st : Dec × Dec × List ListenerRef) (ctx : ListenerCtx) : Dec × Dec × List ListenerRef :=
  let (num, minCap, mods) := st
  let cap := (reg ctx.ref.modelId).modifyDamageCap ctx target props dealer cardSource
  if cap < minCap then
    if cap < num then (cap, cap, mods ++ [ctx.ref]) else (num, cap, mods)
  else
    (num, minCap, mods)

private theorem runDamageCap_fold_inv (listeners : List ListenerCtx) (reg : BehaviorRegistry)
    (target : Option Creature) (props : ValueProp) (dealer : Option Creature)
    (cardSource : Option CardInstance)
    (num₀ minCap₀ : Dec) (mods₀ : List ListenerRef)
    (hInv : num₀ ≤ minCap₀) :
    let res := listeners.foldl (capFoldStep reg target props dealer cardSource) (num₀, minCap₀, mods₀)
    res.1 ≤ res.2.1 ∧ res.2.1 ≤ minCap₀ ∧
    ∀ ctx ∈ listeners, res.2.1 ≤ (reg ctx.ref.modelId).modifyDamageCap ctx target props dealer cardSource := by
  induction listeners generalizing num₀ minCap₀ mods₀ with
  | nil =>
      refine ⟨hInv, Dec.le_refl minCap₀, ?_⟩
      intro _ hmem
      cases hmem
  | cons hd tl ih =>
      dsimp only [List.foldl_cons, capFoldStep]
      let cap := (reg hd.ref.modelId).modifyDamageCap hd target props dealer cardSource
      split
      · rename_i hlt
        have hcap_le_min : cap ≤ minCap₀ := by
          rw [Dec.lt_iff_not_le] at hlt
          cases Dec.le_total cap minCap₀ with
          | inl h => exact h
          | inr h => exact False.elim (hlt h)
        split
        · rename_i hltNum
          have ihRes := ih cap cap (mods₀ ++ [hd.ref]) (Dec.le_refl cap)
          refine ⟨ihRes.1, Dec.le_trans ihRes.2.1 hcap_le_min, ?_⟩
          intro ctx hmem
          cases List.mem_cons.mp hmem with
          | inl heq => subst heq; exact ihRes.2.1
          | inr htl => exact ihRes.2.2 ctx htl
        · rename_i hltNum
          have hnum_le_cap : num₀ ≤ cap := by
            rw [Dec.lt_iff_not_le] at hltNum
            exact Decidable.of_not_not hltNum
          have ihRes := ih num₀ cap mods₀ hnum_le_cap
          refine ⟨ihRes.1, Dec.le_trans ihRes.2.1 hcap_le_min, ?_⟩
          intro ctx hmem
          cases List.mem_cons.mp hmem with
          | inl heq => subst heq; exact ihRes.2.1
          | inr htl => exact ihRes.2.2 ctx htl
      · rename_i hlt
        have hmin_le_cap : minCap₀ ≤ cap := by
          rw [Dec.lt_iff_not_le] at hlt
          exact Decidable.of_not_not hlt
        have ihRes := ih num₀ minCap₀ mods₀ hInv
        refine ⟨ihRes.1, ihRes.2.1, ?_⟩
        intro ctx hmem
        cases List.mem_cons.mp hmem with
        | inl heq => subst heq; exact Dec.le_trans ihRes.2.1 hmin_le_cap
        | inr htl => exact ihRes.2.2 ctx htl

/-- Every damage cap listener dominates the output of `runDamageCap` whenever `startDmg ≤ Dec.maxDecimal`. -/
theorem damage_cap_dominates (listeners : List ListenerCtx) (reg : BehaviorRegistry)
    (target : Option Creature) (startDmg : Dec) (props : ValueProp)
    (dealer : Option Creature) (cardSource : Option CardInstance)
    (hStart : startDmg ≤ Dec.maxDecimal)
    {ctx : ListenerCtx} (hMem : ctx ∈ listeners) :
    (runDamageCap listeners reg target startDmg props dealer cardSource).1 ≤
      (reg ctx.ref.modelId).modifyDamageCap ctx target props dealer cardSource := by
  have hFold := runDamageCap_fold_inv listeners reg target props dealer cardSource
    startDmg Dec.maxDecimal [] hStart
  unfold runDamageCap
  change (listeners.foldl (capFoldStep reg target props dealer cardSource) (startDmg, Dec.maxDecimal, [])).1 ≤ _
  exact Dec.le_trans hFold.1 (hFold.2.2 ctx hMem)

/-- Receipt-based damage with the Cap mask is not re-scaled, even with a card source. -/
theorem capOnly_damage_eq (listeners : List ListenerCtx) (reg : BehaviorRegistry)
    (target dealer : Option Creature) (damage : Dec) (props : ValueProp)
    (source : Option CardInstance) :
    (modifyDamageWithListeners listeners reg target dealer damage props source .capOnly).1 =
      Dec.maxZero (runDamageCap listeners reg target damage props dealer source).1 := by
  cases h : source.bind (·.enchantment) <;>
    simp [modifyDamageWithListeners, ModifyDamageHookType.capOnly, h]

/-- Enchantment additive & multiplicative modifiers are always applied before any listener hook. -/
theorem enchantment_applied_before_listeners (listeners : List ListenerCtx) (reg : BehaviorRegistry)
    (target dealer : Option Creature) (damage : Dec) (props : ValueProp)
    (card : CardInstance) (ench : EnchantmentInstance)
    (hEnch : card.enchantment = some ench) :
    let preDamage := Dec.mul (Dec.add damage (ench.damageBonus props)) (ench.damageFactor props)
    (modifyDamageWithListeners listeners reg target dealer damage props (some card) ModifyDamageHookType.all).1 =
      (let (a1, _) := runDamageAdditive listeners reg target preDamage props dealer (some card)
       let (a2, _) := runDamageMultiplicative listeners reg target a1 props dealer (some card)
       let (a3, _) := runDamageMultiplicativeLate listeners reg target a2 props dealer (some card)
       let (a4, _) := runDamageCap listeners reg target a3 props dealer (some card)
       Dec.maxZero a4) := by
  simp [modifyDamageWithListeners, ModifyDamageHookType.all, hEnch]

/-- Source enchantments do not modify unpowered or cap-only damage. -/
theorem native_damage_enchantments_respect_phases :
    let card : CardInstance :=
      { instanceId := 1, ownerId := 1, modelId := ModelId.mkCard "STRIKE_FOOL"
      , cardType := .attack, rarity := .basic, targetType := .anyEnemy, energyCost := CardEnergyCost.mkCanonical 1 }
    let run entry props phase :=
      let enchantment : EnchantmentInstance :=
        { modelId := ModelId.mkEnchantment entry, amount := 3, momentumDamage := 4 }
      (modifyDamageWithListeners [] (vanillaBehaviorRegistry {}) none none (Dec.ofNat 6) props
        (some { card with enchantment := some enchantment }) phase).1.toNat
    run "SHARP" DamageProps.card .all = 9 ∧ run "INSTINCT" DamageProps.card .all = 12 ∧
    run "SHARP" DamageProps.nonCardUnpowered .all = 6 ∧
    run "INSTINCT" DamageProps.nonCardUnpowered .all = 6 ∧
    run "SHARP" DamageProps.card .capOnly = 6 ∧ run "INSTINCT" DamageProps.card .capOnly = 6 ∧
    run "CORRUPTED" DamageProps.card .all = 9 ∧ run "CORRUPTED" DamageProps.cardHpLoss .all = 6 ∧
    run "MOMENTUM" DamageProps.card .all = 10 ∧ run "VIGOROUS" DamageProps.card .all = 9 := by
  decide

/-- Unpowered damage (`props.unpowered = true`) is immune to Strength, Vulnerable and Weak. -/
theorem unpowered_ignores_powered_damage_modifiers (cs : CombatState) (ctx : ListenerCtx)
    (target dealer : Option Creature) (dmg : Dec) (props : ValueProp) (card : Option CardInstance)
    (hUnpowered : props.unpowered = true) :
    strengthBehavior.modifyDamageAdditive ctx target dmg props dealer card none = Dec.zero ∧
    (vulnerableBehavior cs).modifyDamageMultiplicative ctx target dmg props dealer card = Dec.one ∧
    (weakBehavior cs).modifyDamageMultiplicative ctx target dmg props dealer card = Dec.one := by
  have hp : props.isPoweredAttack = false := by
    simp [ValueProp.isPoweredAttack, hUnpowered]
  refine ⟨?_, ?_, ?_⟩
  · simp only [strengthBehavior, hp]; split <;> simp
  · simp only [vulnerableBehavior, hp]; split <;> simp
  · simp only [weakBehavior, hp]; split <;> simp

/-- Paper Krane lowers Weak's powered attack multiplier from 0.75 to 0.60,
    while unpowered attacks still bypass Weak + Paper Krane completely. -/
theorem weak_with_paper_krane_powered_and_unpowered (cs : CombatState) (ctx : ListenerCtx)
    (targetC dealerC : Creature) (targetP : Player) (dmg : Dec) (props : ValueProp)
    (card : Option CardInstance) (oid : CreatureId)
    (hOwner : ctx.ownerId = some oid)
    (hDealer : dealerC.id = oid)
    (hTargetPid : targetC.playerId = some targetP.playerId)
    (hFindPlayer : cs.findPlayer targetP.playerId = some targetP)
    (hKrane : targetP.relics.any (fun r => !r.isMelted && r.modelId == ModelId.mkRelic "PAPER_KRANE") = true)
    (hNoDebil : dealerC.hasPower (ModelId.mkPower "DEBILITATE_POWER") = false) :
    (props.isPoweredAttack = true →
      (weakBehavior cs).modifyDamageMultiplicative ctx (some targetC) dmg props (some dealerC) card = Dec.ofScaled 60 2) ∧
    (props.isPoweredAttack = false →
      (weakBehavior cs).modifyDamageMultiplicative ctx (some targetC) dmg props (some dealerC) card = Dec.one) := by
  constructor
  · intro hp
    simp [weakBehavior, hOwner, hDealer, hp, hTargetPid, hFindPlayer, hKrane, hNoDebil]
  · intro hp
    simp [weakBehavior, hOwner, hDealer, hp]

/-- Unpowered block (`props.unpowered = true`) is immune to Dexterity and Frail. -/
theorem unpowered_ignores_powered_block_modifiers (cs : CombatState) (ctx : ListenerCtx)
    (target : Creature) (blk : Dec) (props : ValueProp) (card : Option CardInstance)
    (hUnpowered : props.unpowered = true) :
    (dexterityBehavior cs).modifyBlockAdditive ctx target blk props card none = Dec.zero ∧
    frailBehavior.modifyBlockMultiplicative ctx target blk props card none = Dec.one := by
  have hp : props.isPoweredCardOrMonsterMoveBlock = false := by
    simp [ValueProp.isPoweredCardOrMonsterMoveBlock, hUnpowered]
  constructor
  · simp [dexterityBehavior, hp]
  · simp only [frailBehavior, hp]; split <;> simp

theorem stretch_ignores_unpowered_block (cs : CombatState) (ctx : ListenerCtx)
    (target : Creature) (block : Dec) (props : ValueProp) (source : Option CardInstance)
    (play : Option CardPlay) (h : props.unpowered = true) :
    (vanillaBehaviorRegistry cs stretchPowerId).modifyBlockAdditive ctx target block props source play = Dec.zero := by
  have noPower : props.isPoweredCardOrMonsterMoveBlock = false := by
    simp [ValueProp.isPoweredCardOrMonsterMoveBlock, h]
  change (if !props.isPoweredCardOrMonsterMoveBlock then Dec.zero else _) = Dec.zero
  simp [noPower]

theorem unpoweredAttack_does_not_claim_attack_powers (cs : CombatState) (attacker : CreatureId)
    (props : ValueProp) (source : Option CardInstance) (h : props.unpowered = true) :
    Sts2Model.Command.AttackCommand.begin cs attacker props source = (cs, []) := by
  simp [Sts2Model.Command.AttackCommand.begin, ValueProp.isPoweredAttack, h]

theorem firstUnblocked_ignores_later_hits (attack : AttackResolution)
    (first : DamageResult) (later : List (List DamageResult)) (h : first.unblockedDamage = 0) :
    ({ attack with receiptGroups := [first] :: later } : AttackResolution).firstUnblocked first.receiverId = false := by
  simp [AttackResolution.firstUnblocked, h]

/-- Later attack listeners read Suck's filtered group; earlier listeners keep
    the actual player overflow. The pet still counts for Suck once. -/
theorem suck_edits_receipts_at_its_listener_position :
    let hero := ModelId.mkCharacter "NECROBINDER"
    let osty := ModelId.mkMonster "OSTY"
    let body : Creature :=
      { id := 1, modelId := hero, side := .player, playerId := some 1, currentHp := 15, maxHp := 20 }
    let pet : Creature :=
      { id := 2, modelId := osty, side := .player, petOwnerId := some 1, currentHp := 0, maxHp := 1 }
    let suck := ModelId.mkPower "SUCK_POWER"
    let stabs := ModelId.mkPower "PAINFUL_STABS_POWER"
    let strength := ModelId.mkPower "STRENGTH_POWER"
    let power (modelId : ModelId) (instanceId : Nat) (amount : Int) : PowerInstance :=
      { modelId, instanceId, amount, ownerId := 3, powerType := .buff }
    let state (powers : List PowerInstance) : CombatState :=
      { allies := [body, pet]
      , enemies := [{ id := 3, modelId := ModelId.mkMonster "DUMMY", side := .enemy, currentHp := 20, maxHp := 20, powers }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero, combatState := some {} }]
      , nextInstanceId := 10 }
    let receipt (receiverId amount : Nat) : DamageResult :=
      { receiverId, originalTargetId := 1, props := DamageProps.monsterMove, unblockedDamage := amount }
    let attack : AttackResolution :=
      ⟨3, DamageProps.monsterMove, none, some .player, [[receipt 2 1, receipt 1 5]]⟩
    let run (powers : List PowerInstance) :=
      let cs := state powers
      let done := Sts2Model.Command.AttackCommand.finish cs (vanillaBehaviorRegistry cs) attack
      let cards := ((done.combat.findPlayer 1).bind (·.combatState)).elim [] fun pcs =>
        pcs.piles.discard.map (·.modelId)
      ((done.combat.findCreature 3).map (·.getPowerAmount strength), done.attack.results.map (·.receiverId), cards)
    run [power suck 4 2, power stabs 5 1] = (some 2, [2], []) ∧
    run [power stabs 5 1, power suck 4 2] = (some 2, [2], [ModelId.mkCard "WOUND"]) := by
  decide

/-- Unblockable damage (`props.unblockable = true`) completely bypasses creature Block. -/
theorem unblockable_bypasses_block (c : Creature) (amt : Dec) (props : ValueProp)
    (hUnb : props.unblockable = true) :
    (c.damageBlockInternal amt props).2 = Dec.zero ∧
    (c.damageBlockInternal amt props).1.block = c.block := by
  simp [Creature.damageBlockInternal, hUnb, Dec.truncate, Dec.zero, Dec.pow10]

/-- Integer truncation exactness for `Dec.ofNat`. -/
theorem truncate_ofNat (n : Nat) : (Dec.ofNat n).truncate = (n : Int) := by
  unfold Dec.ofNat Dec.truncate
  have hp : Dec.pow10 0 = 1 := by decide
  rw [hp]
  exact Int.tdiv_one (n : Int)

private theorem clamp_ofNat_statCap (n : Nat) (hBound : n ≤ Creature.statCap) :
    Dec.clamp (Dec.ofNat n) Dec.zero (Dec.ofNat Creature.statCap) = Dec.ofNat n := by
  have hpow : Dec.pow10 0 = 1 := by decide
  unfold Dec.clamp
  have h1 : ¬ Dec.ofNat n < Dec.zero := by
    change ¬ ((n : Int) * Dec.pow10 0 < 0 * Dec.pow10 0)
    rw [hpow]; omega
  have h2 : ¬ Dec.ofNat Creature.statCap < Dec.ofNat n := by
    change ¬ ((Creature.statCap : Int) * Dec.pow10 0 < (n : Int) * Dec.pow10 0)
    rw [hpow]; omega
  simp [h1, h2]

private theorem loseHpInternal_ofNat (c : Creature) (rem : Nat) (props : ValueProp)
    (hAlive : 0 < c.currentHp) (hBound : rem ≤ Creature.statCap) :
    let (c', res) := c.loseHpInternal (Dec.ofNat rem) props
    res.unblockedDamage + res.overkillDamage = rem ∧
    c.currentHp - c'.currentHp = res.unblockedDamage := by
  have hpow : Dec.pow10 0 = 1 := by decide
  simp +zetaDelta [Creature.loseHpInternal, clamp_ofNat_statCap rem hBound]
  rw [truncate_ofNat, Int.max_eq_right (Int.natCast_nonneg rem), Int.toNat_natCast]
  split
  · rename_i hkill
    have hle : c.currentHp ≤ rem := by
      have h2 := hkill.2
      change (c.currentHp : Int) * Dec.pow10 0 ≤ (rem : Int) * Dec.pow10 0 at h2
      rw [hpow] at h2
      omega
    omega
  · rename_i hkill
    simp only [not_and] at hkill
    have hnot := hkill hAlive
    change ¬ ((c.currentHp : Int) * Dec.pow10 0 ≤ (rem : Int) * Dec.pow10 0) at hnot
    rw [hpow] at hnot
    simp only [Int.mul_one] at hnot
    omega

/-- Conservation of integer damage across Block absorption, HP loss, and Overkill damage
    for a living creature (`CreatureCmd.Damage` skips already-dead targets). -/
theorem damage_block_hp_conservation (c : Creature) (dmg : Nat) (props : ValueProp)
    (hAlive : c.isAlive = true) (hBound : dmg ≤ Creature.statCap) :
    let (cAfterBlk, blockedDec) := c.damageBlockInternal (Dec.ofNat dmg) props
    let blocked := blockedDec.toNat
    let rem := dmg - blocked
    let (cFinal, res) := cAfterBlk.loseHpInternal (Dec.ofNat rem) props
    blocked + res.unblockedDamage + res.overkillDamage = dmg ∧
    c.block - cAfterBlk.block = blocked ∧
    cAfterBlk.currentHp - cFinal.currentHp = res.unblockedDamage := by
  have hPos : 0 < c.currentHp := by
    unfold Creature.isAlive at hAlive
    exact of_decide_eq_true hAlive
  by_cases hUnb : props.unblockable = true
  · have hcBlk : c.damageBlockInternal (Dec.ofNat dmg) props = (c, Dec.zero) := by
      simp [Creature.damageBlockInternal, hUnb, Dec.truncate, Dec.zero, Dec.pow10]
    rw [hcBlk]
    dsimp only
    have htoNat : Dec.zero.toNat = 0 := by decide
    rw [htoNat, Nat.sub_zero]
    have hl := loseHpInternal_ofNat c dmg props hPos hBound
    dsimp only at hl
    omega
  · have hUnbF : props.unblockable = false := by
      cases h : props.unblockable <;> simp_all
    have hpow : Dec.pow10 0 = 1 := by decide
    have hmin : Dec.min (Dec.ofNat c.block) (Dec.ofNat dmg) = Dec.ofNat (Nat.min c.block dmg) := by
      unfold Dec.min
      by_cases hcb : c.block ≤ dmg
      · have hdec : Dec.ofNat c.block ≤ Dec.ofNat dmg := by
          change (c.block : Int) * Dec.pow10 0 ≤ (dmg : Int) * Dec.pow10 0
          rw [hpow]; omega
        simp [hdec, Nat.min_eq_left hcb]
      · have hndec : ¬ Dec.ofNat c.block ≤ Dec.ofNat dmg := by
          change ¬ ((c.block : Int) * Dec.pow10 0 ≤ (dmg : Int) * Dec.pow10 0)
          rw [hpow]; omega
        have hlt : dmg ≤ c.block := by omega
        simp [hndec, Nat.min_eq_right hlt]
    let blkUsed := Nat.min c.block dmg
    have htoNat : (Dec.ofNat blkUsed).toNat = blkUsed := by
      unfold Dec.toNat Dec.maxZero
      have hnot : ¬ (Dec.ofNat blkUsed).mantissa < 0 := by
        change ¬ ((blkUsed : Int) < 0); omega
      simp [hnot, truncate_ofNat]
    have hBlkStep : c.damageBlockInternal (Dec.ofNat dmg) props =
        ({ c with block := c.block - blkUsed }, Dec.ofNat blkUsed) := by
      have hmin' : Dec.min (Dec.ofNat c.block) (Dec.ofNat dmg) = Dec.ofNat blkUsed := hmin
      have hle : blkUsed ≤ c.block := Nat.min_le_left _ _
      simp only [Creature.damageBlockInternal, hUnbF, Bool.false_eq_true, ↓reduceIte, hmin', truncate_ofNat]
      have hint : Int.toNat (max 0 (blkUsed : Int)) = blkUsed := by omega
      rw [hint, Nat.min_eq_right hle]
    rw [hBlkStep]
    dsimp only
    rw [htoNat]
    have hremBound : dmg - blkUsed ≤ Creature.statCap := by omega
    have hl := loseHpInternal_ofNat { c with block := c.block - blkUsed } (dmg - blkUsed) props hPos hremBound
    dsimp only at hl
    have hblkLeDmg : blkUsed ≤ dmg := Nat.min_le_right _ _
    have hblkLeC : blkUsed ≤ c.block := Nat.min_le_left _ _
    omega

/-- Osty unblocked damage redirection + overkill spill-over conserves total unblocked damage
    when both Osty and the Necrobinder owner are alive. Ref: `CreatureCmd.cs` lines 169-189. -/
theorem osty_redirection_conservation (osty owner : Creature) (unblocked : Nat)
    (hOstyAlive : osty.isAlive = true) (hOwnerAlive : owner.isAlive = true)
    (hBound : unblocked ≤ Creature.statCap) :
    let (osty', res1) := osty.loseHpInternal (Dec.ofNat unblocked) DamageProps.monsterMove
    let (owner', res2) := owner.loseHpInternal (Dec.ofNat res1.overkillDamage) DamageProps.monsterMove
    res1.unblockedDamage + res2.unblockedDamage + res2.overkillDamage = unblocked ∧
    osty.currentHp - osty'.currentHp = res1.unblockedDamage ∧
    owner.currentHp - owner'.currentHp = res2.unblockedDamage := by
  have hOstyPos : 0 < osty.currentHp := of_decide_eq_true (by simpa [Creature.isAlive] using hOstyAlive)
  have hOwnerPos : 0 < owner.currentHp := of_decide_eq_true (by simpa [Creature.isAlive] using hOwnerAlive)
  have h1 := loseHpInternal_ofNat osty unblocked DamageProps.monsterMove hOstyPos hBound
  dsimp only at h1
  have hovBound : (osty.loseHpInternal (Dec.ofNat unblocked) DamageProps.monsterMove).2.overkillDamage ≤ Creature.statCap := by
    omega
  have h2 := loseHpInternal_ofNat owner
    (osty.loseHpInternal (Dec.ofNat unblocked) DamageProps.monsterMove).2.overkillDamage
    DamageProps.monsterMove hOwnerPos hovBound
  dsimp only at h2
  dsimp only
  omega

theorem vulnerable_factor_bounds :
    Dec.one ≤ Dec.ofScaled 15 1 ∧ Dec.ofScaled 15 1 ≤ Dec.ofScaled 175 2 := by
  constructor <;> decide

theorem vulnerable_damage_ge_unvulnerable (d : Dec) (hd : Dec.nonneg d) :
    d ≤ Dec.mul d (Dec.ofScaled 15 1) := by
  have hMulOne : Dec.eqVal (Dec.mul d Dec.one) d := Dec.mul_one_eqVal d
  have hLe1 : d ≤ Dec.mul d Dec.one := Dec.le_of_eqVal (Dec.eqVal_symm hMulOne)
  have hLe2 : Dec.mul d Dec.one ≤ Dec.mul d (Dec.ofScaled 15 1) :=
    Dec.mul_le_mul_of_nonneg_left vulnerable_factor_bounds.1 hd
  exact Dec.le_trans hLe1 hLe2

theorem vulnerable_damage_strictly_gt_for_ge_two (n : Nat) (hn : 2 ≤ n) :
    (Dec.ofNat n).truncate < (Dec.mul (Dec.ofNat n) (Dec.ofScaled 15 1)).truncate := by
  have hpow0 : Dec.pow10 0 = 1 := by decide
  have hpow1 : Dec.pow10 1 = 10 := by decide
  unfold Dec.ofNat Dec.ofScaled Dec.mul Dec.truncate
  simp only [Nat.zero_add, hpow0, hpow1]
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

theorem accuracy_ignores_unpowered (cs : CombatState) (ctx : ListenerCtx)
    (target dealer : Option Creature) (amount : Dec) (card : Option CardInstance) :
    (vanillaBehaviorRegistry cs (ModelId.mkPower "ACCURACY_POWER")).modifyDamageAdditive
      ctx target amount DamageProps.cardUnpowered dealer card none = Dec.zero := rfl

theorem thumbscrew_preserves_single_hit (cs : CombatState) (ctx : ListenerCtx) (card : Option CardInstance) :
    (vanillaBehaviorRegistry cs (ModelId.mkRelic "THUMBSCREW")).modifyAttackHitCount ctx card 1 = 1 := rfl

/-- Ready Pen Nib previews damage outside Play. Once bound, only the specific
    attack gets the multiplier, and cap-only derived damage does not reapply it. -/
theorem pen_nib_distinguishes_preview_binding_and_cap_only :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let source : CardInstance :=
      { instanceId := 5, modelId := ModelId.mkCard "STRIKE_IRONCLAD", ownerId := 1
      , cardType := .attack, rarity := .basic, targetType := .anyEnemy, energyCost := CardEnergyCost.mkCanonical 1 }
    let other := { source with instanceId := 6 }
    let body : Creature :=
      { id := 1, side := .player, modelId := hero, currentHp := 20, maxHp := 20, playerId := some 1 }
    let target : Creature :=
      { id := 2, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 20, maxHp := 20 }
    let state (pile : PlayerPiles) (count : Int) (bound : Option CardInstanceId) : CombatState :=
      { allies := [body], enemies := [target]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                    , combatState := some { piles := pile }
                    , relics := [{ modelId := ModelId.mkRelic "PEN_NIB", counter := count
                                 , internalData := InternalData.empty.setOptNat InternalKey.attackToDoubleCardId bound }] }] }
    let preview := state { hand := [source] } 9 none
    let justBefore := state { play := [source] } 9 none
    let playing := state { play := [source] } 0 (some 5)
    let measure := fun cs card phase =>
      (modifyDamage cs (vanillaBehaviorRegistry cs) (some target) (some body)
        (Dec.ofNat 6) DamageProps.card (some card) phase).1.toNat
    measure preview source .all = 12 ∧ measure justBefore source .all = 6 ∧
    measure playing source .all = 12 ∧ measure playing other .all = 6 ∧
    measure playing source .capOnly = 6 := by
  decide

/-- A whole fully blocked Osty attack grants the owner one Block award,
    not one per hit, even without a source card. -/
theorem boneFlute_once_per_osty_attack :
    let hero := ModelId.mkCharacter "NECROBINDER"
    let body : Creature :=
      { id := 1, side := .player, modelId := hero, playerId := some 1, currentHp := 20, maxHp := 20 }
    let pet : Creature :=
      { id := 2, side := .player, modelId := ModelId.mkMonster "OSTY", petOwnerId := some 1
      , currentHp := 7, maxHp := 7 }
    let enemy : Creature :=
      { id := 3, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 20, maxHp := 20, block := 10 }
    let cs : CombatState :=
      { allies := [body, pet], enemies := [enemy]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero, combatState := some {}
                     , relics := [{ modelId := ModelId.mkRelic "BONE_FLUTE" }] }] }
    let cmd : Sts2Model.Command.AttackCommand :=
      { damagePerHit := Dec.ofNat 3, hitCount := 2, props := DamageProps.monsterMove
      , dealerId := some 2, targetIds := [3] }
    let (next, results) := cmd.execute cs (vanillaBehaviorRegistry cs)
    results.map (·.unblockedDamage) = [0, 0] ∧
    (next.findCreature 1).map (·.block) = some 2 ∧
    (next.findCreature 2).map (·.block) = some 0 := by
  decide

theorem shrink_ignores_unpowered (ctx : ListenerCtx) (dealer victim : Option Creature)
    (damage : Dec) (props : ValueProp) (card : Option CardInstance) (h : props.isPoweredAttack = false) :
    shrinkBehavior.modifyDamageMultiplicative ctx victim damage props dealer card = Dec.one := by
  simp [shrinkBehavior, h]

/-- Paper Phrog raises Vulnerable's powered attack multiplier from 1.5 to 1.75
    when attacking someone else, preserves 1.5 on self-damage, and ignores unpowered hits. -/
theorem vulnerable_with_paper_phrog_powered_and_unpowered (cs : CombatState) (ctx : ListenerCtx)
    (targetC dealerC : Creature) (dealerP : Player) (dmg : Dec) (props : ValueProp)
    (card : Option CardInstance) (oid : CreatureId)
    (hOwner : ctx.ownerId = some oid)
    (hTarget : targetC.id = oid)
    (hDealerPid : dealerC.playerId = some dealerP.playerId)
    (hFindPlayer : cs.findPlayer dealerP.playerId = some dealerP)
    (hPhrog : dealerP.relics.any (fun r => !r.isMelted && r.modelId == ModelId.mkRelic "PAPER_PHROG") = true)
    (hNoCruelty : dealerC.getPower (ModelId.mkPower "CRUELTY_POWER") = none)
    (hNoPet : dealerC.petOwnerId = none)
    (hNoDebil : targetC.hasPower (ModelId.mkPower "DEBILITATE_POWER") = false) :
    (props.isPoweredAttack = true → dealerP.creatureId ≠ targetC.id →
      (vulnerableBehavior cs).modifyDamageMultiplicative ctx (some targetC) dmg props (some dealerC) card =
        Dec.ofScaled 175 2) ∧
    (props.isPoweredAttack = true → dealerP.creatureId = targetC.id →
      (vulnerableBehavior cs).modifyDamageMultiplicative ctx (some targetC) dmg props (some dealerC) card =
        Dec.ofScaled 15 1) ∧
    (props.isPoweredAttack = false →
      (vulnerableBehavior cs).modifyDamageMultiplicative ctx (some targetC) dmg props (some dealerC) card =
        Dec.one) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp hNe
    have hNeOid : dealerP.creatureId ≠ oid := hTarget ▸ hNe
    simp [vulnerableBehavior, hOwner, hTarget, hp, hDealerPid, hFindPlayer, hPhrog, hNeOid, hNoCruelty, hNoPet, hNoDebil]
  · intro hp hEq
    simp [vulnerableBehavior, hOwner, hTarget, hp, hDealerPid, hFindPlayer, hEq, hNoCruelty, hNoPet, hNoDebil]
  · intro hp
    simp [vulnerableBehavior, hOwner, hTarget, hp]

/-- `CrueltyPower` raises Vulnerable's powered multiplier by `Amount / 100` (excluding self-damage),
    and `DebilitatePower` doubles both Vulnerable's excess above `1.0` and Weak's deficit below `1.0`
    (`VulnerablePower.cs:46-56`, `WeakPower.cs:41-45`, `CrueltyPower.cs:510-521`, `DebilitatePower.cs:553-576`). -/
theorem cruelty_and_debilitate_scale_vulnerable_and_weak (cs : CombatState) (ctxV ctxW : ListenerCtx)
    (targetC dealerC : Creature) (crueltyPow : PowerInstance) (dmg : Dec) (props : ValueProp)
    (card : Option CardInstance)
    (hPow : props.isPoweredAttack = true)
    (hOwnerV : ctxV.ownerId = some targetC.id)
    (hOwnerW : ctxW.ownerId = some dealerC.id)
    (hNe : targetC.id ≠ dealerC.id)
    (hNoPhrog : dealerC.playerId = none)
    (hCruelty : dealerC.getPower (ModelId.mkPower "CRUELTY_POWER") = some crueltyPow)
    (hDebilTarget : targetC.hasPower (ModelId.mkPower "DEBILITATE_POWER") = true)
    (hNoKrane : targetC.playerId = none)
    (hDebilDealer : dealerC.hasPower (ModelId.mkPower "DEBILITATE_POWER") = true) :
    let vBase := (Dec.ofScaled 15 1).add (Dec.ofScaled crueltyPow.amount 2)
    (vulnerableBehavior cs).modifyDamageMultiplicative ctxV (some targetC) dmg props (some dealerC) card =
      vBase.add (vBase.sub Dec.one) ∧
    (weakBehavior cs).modifyDamageMultiplicative ctxW (some targetC) dmg props (some dealerC) card =
      (Dec.ofScaled 75 2).sub (Dec.one.sub (Dec.ofScaled 75 2)) := by
  constructor
  · simp [vulnerableBehavior, hOwnerV, hPow, hNoPhrog, hCruelty, hNe, hDebilTarget]
  · simp [weakBehavior, hOwnerW, hPow, hNoKrane, hDebilDealer]

/-- Undying Sigil halves powered attack damage from another creature only when the
    attacker's current HP is at or below its Doom stacks. -/
theorem undyingSigil_requires_powered_doomed_other (ctx : ListenerCtx)
    (targetC dealerC : Creature) (dmg : Dec) (props : ValueProp) (card : Option CardInstance)
    (oid : CreatureId) (hOwner : ctx.ownerId = some oid) (hTarget : targetC.id = oid) :
    (props.isPoweredAttack = true → dealerC.id ≠ oid →
      (dealerC.currentHp : Int) ≤ dealerC.getPowerAmount (ModelId.mkPower "DOOM_POWER") →
      undyingSigilBehavior.modifyDamageMultiplicative ctx (some targetC) dmg props (some dealerC) card =
        Dec.ofScaled 5 1) ∧
    (props.isPoweredAttack = false →
      undyingSigilBehavior.modifyDamageMultiplicative ctx (some targetC) dmg props (some dealerC) card =
        Dec.one) ∧
    (dealerC.getPowerAmount (ModelId.mkPower "DOOM_POWER") < (dealerC.currentHp : Int) →
      undyingSigilBehavior.modifyDamageMultiplicative ctx (some targetC) dmg props (some dealerC) card =
        Dec.one) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp hNe hDoom
    simp [undyingSigilBehavior, hOwner, hTarget, hp, hNe, hDoom]
  · intro hp
    simp [undyingSigilBehavior, hOwner, hTarget, hp]
  · intro hNotDoom
    have hLe : ¬ (dealerC.currentHp : Int) ≤ dealerC.getPowerAmount (ModelId.mkPower "DOOM_POWER") :=
      Int.not_le.mpr hNotDoom
    simp [undyingSigilBehavior, hOwner, hTarget, hLe]

/-- Conductors Baton Power lowers incoming powered attack damage to 0.75x and ignores unpowered hits. -/
theorem conductorsBatonPower_powered_and_unpowered (ctx : ListenerCtx)
    (targetC : Creature) (dealer : Option Creature) (dmg : Dec) (props : ValueProp)
    (card : Option CardInstance) (oid : CreatureId)
    (hOwner : ctx.ownerId = some oid) (hTarget : targetC.id = oid) :
    (props.isPoweredAttack = true →
      conductorsBatonPowerBehavior.modifyDamageMultiplicative ctx (some targetC) dmg props dealer card =
        Dec.ofScaled 75 2) ∧
    (props.isPoweredAttack = false →
      conductorsBatonPowerBehavior.modifyDamageMultiplicative ctx (some targetC) dmg props dealer card =
        Dec.one) := by
  constructor
  · intro hp; simp [conductorsBatonPowerBehavior, hOwner, hTarget, hp]
  · intro hp; simp [conductorsBatonPowerBehavior, hp]

/-- Pre-block redirection (`Wuppy`) conserves incoming hit damage between the pet's HP loss
    and the overkill forwarded into the owner's block stage, and forwards zero on non-lethal hits. -/
theorem damagePreBlockStage_overkill_conservation (cs : CombatState) (reg : BehaviorRegistry)
    (originalTarget preTarget : Creature) (originalTargetId : CreatureId)
    (amount modifiedAmt : Dec) (props : ValueProp) (dealer : Option Creature)
    (cardSource : Option CardInstance) (subs : List (ModId × ModelId))
    (hAlive : 0 < preTarget.currentHp)
    (hRedirect : (modifyPreBlockDamageTarget cs reg originalTarget amount props dealer subs).bind cs.findCreature = some preTarget) :
    let wAmt := (modifyHpLost cs reg originalTarget modifiedAmt props dealer cardSource HpLossHookPhase.wuppyOnly subs).1
    let hpLoss : Nat := Int.toNat (max 0 (Dec.clamp wAmt Dec.zero (Dec.ofNat Creature.statCap)).truncate)
    let (_, dmgAfterPre, results) :=
      Sts2Model.Command.damagePreBlockStage cs reg originalTarget originalTargetId amount modifiedAmt props dealer cardSource subs
    ∃ resW : DamageResult, results = [resW] ∧
      dmgAfterPre = Dec.ofNat resW.overkillDamage ∧
      resW.unblockedDamage = min preTarget.currentHp hpLoss ∧
      (Dec.ofNat preTarget.currentHp ≤ wAmt → resW.unblockedDamage + resW.overkillDamage = hpLoss) ∧
      (¬ Dec.ofNat preTarget.currentHp ≤ wAmt → resW.overkillDamage = 0) := by
  dsimp only
  unfold Sts2Model.Command.damagePreBlockStage
  rw [hRedirect]
  dsimp only
  refine ⟨{ (preTarget.loseHpInternal
              (modifyHpLost cs reg originalTarget modifiedAmt props dealer cardSource HpLossHookPhase.wuppyOnly subs).1
              props).2 with
            intendedHpLoss := modifiedAmt.truncate
            originalTargetId := originalTargetId }, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Creature.loseHpInternal]
    omega
  · intro hLethal
    simp [Creature.loseHpInternal, hAlive, hLethal]
    omega
  · intro hSurv
    simp [Creature.loseHpInternal, hSurv]

end Sts2Proofs
