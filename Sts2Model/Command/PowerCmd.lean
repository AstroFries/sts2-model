/-
  Power application, stacking (`None` / `Instanced` / `InstancedPerApplier`),
  Artifact debuff negation, `AllowNegative`, and zero/non-positive removal.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Commands/PowerCmd.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models/PowerModel.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/ArtifactPower.cs`
-/
import Sts2Model.Core.Dec
import Sts2Model.Core.Enums
import Sts2Model.Model.State
import Sts2Model.Hook.Pipeline
import Sts2Model.Catalog.TemporaryPowers

namespace Sts2Model.Command

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open CombatState (playerOrbCapacities)

/-- Edit a live combat card without changing its pile or position. -/
def modifyCardInPiles (cs : CombatState) (pid : PlayerId) (cid : CardInstanceId)
    (update : CardInstance → CardInstance) : CombatState :=
  cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        match pcs.piles.findPileOf cid with
        | none => pcs
        | some pile =>
            let cards := pcs.piles.getPile pile
            { pcs with piles := pcs.piles.setPile pile (cards.modify (cards.findIdx (·.instanceId == cid)) update) } }

/-- Apply one upgrade level through the registry's canonical upgrade program. -/
def tryUpgradeCard (reg : BehaviorRegistry) (card : CardInstance) : Option CardInstance := do
  unless card.modelId.category == "CARD" do none
  let (maxLevel, some ops) ← (reg card.modelId).cardUpgradeSpec | none
  if card.upgradeLevel ≥ maxLevel then none
  if card.hasStarCostX && ops.any (fun | .stars _ => true | _ => false) then none
  return card.applyUpgradeProgram ops

/-- `CardModel.DowngradeInternal` (2336–2358) resets canonical values, not arithmetic
    deltas. Keep combat cost modifiers and keyword changes unrelated to the upgrade. -/
private def editCardLevel (reg : BehaviorRegistry) : CardUpgradeEffect → Except String CardInstance
  | .downgrade card => do
      let behavior := reg card.modelId
      let some instantiate := behavior.instantiateCard
        | throw s!"unknown card for downgrade: {card.modelId.entry}"
      let some (_, some ops) := behavior.cardUpgradeSpec
        | throw s!"unmodeled card upgrade: {card.modelId.entry}"
      let base := instantiate card.ownerId card.instanceId
      let upgraded := base.applyUpgradeProgram ops
      let localKeys := base.keywords.filter fun k => !upgraded.hasKeyword k || card.hasKeyword k
      let added := card.keywords.filter fun k => !upgraded.hasKeyword k && !base.hasKeyword k
      return { card with
        upgradeLevel := 0, baseDamage := base.baseDamage, baseBlock := base.baseBlock
        baseStarCost := base.baseStarCost, keywords := localKeys ++ added
        energyCost := { card.energyCost with baseCost := card.energyCost.canonical } }
  | .upgrade card levels => do
      let some (cap, _) := (reg card.modelId).cardUpgradeSpec
        | throw s!"unknown card for upgrade: {card.modelId.entry}"
      let mut restored := card
      for _ in [:min levels (cap - card.upgradeLevel)] do
        let some next := tryUpgradeCard reg restored
          | throw s!"unmodeled card upgrade: {card.modelId.entry}"
        restored := next
      return restored

private def applyCardUpgradeEffect (cs : CombatState) (reg : BehaviorRegistry)
    (effect : CardUpgradeEffect) : CombatState :=
  match editCardLevel reg effect with
  | .error msg => { cs with deathEffectError := some msg }
  | .ok card => modifyCardInPiles cs card.ownerId card.instanceId (fun _ => card)

private def applyCardUpgradeEffects (cs : CombatState) (reg : BehaviorRegistry)
    (effects : List CardUpgradeEffect) : CombatState :=
  effects.foldl (fun state effect => applyCardUpgradeEffect state reg effect) cs

/-- Locate an existing power instance to stack onto, matching `PowerCmd.FindExistingInstanceForStacking`.
    Ref: `Core.Commands/PowerCmd.cs` lines 169-178. -/
def findExistingInstanceForStacking (basePower : PowerInstance) (target : Creature)
    (applierId : Option CreatureId) : Option PowerInstance :=
  match basePower.instanceType with
  | .instanced => none
  | .instancedPerApplier =>
      target.powers.find? fun p => p.modelId == basePower.modelId && p.applierId == applierId
  | .none =>
      target.powers.find? fun p => p.modelId == basePower.modelId

private def swordSagePowerId : ModelId := ModelId.mkPower "SWORD_SAGE_POWER"

private def adjustBladeReplay (cs : CombatState) (pid : PlayerId) (delta : Int)
    (eligible : CardInstance → Bool) : CombatState :=
  if delta == 0 then cs else
  cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        { pcs with piles := pcs.piles.mapCards fun c =>
            if c.modelId == ModelId.mkCard "SOVEREIGN_BLADE" && eligible c then
              { c with baseReplayCount := c.baseReplayCount + delta }
            else c } }

private def afterPowerAmountChanged (cs : CombatState) (owner : Creature)
    (power : PowerInstance) (delta : Int) : CombatState :=
  if power.modelId == swordSagePowerId then
    owner.playerId.elim cs fun pid => adjustBladeReplay cs pid delta (·.ownerId == pid)
  else cs

def clearPlayerAffliction (cs : CombatState) (pid : PlayerId) (affId : ModelId) : CombatState :=
  cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        { pcs with piles := pcs.piles.mapCards fun c =>
            if c.affliction.any (·.modelId == affId) then { c with affliction := none } else c } }

private def afflictAllPlayerCards (cs : CombatState) (pid : PlayerId) (aff : AfflictionInstance) : CombatState :=
  cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        { pcs with piles := pcs.piles.mapCards fun c =>
            if c.affliction.isNone then { c with affliction := some aff } else c } }

private def afflictMatchingPlayerCards (cs : CombatState) (pid : PlayerId) (cardType : CardType)
    (aff : AfflictionInstance) : CombatState :=
  cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        { pcs with piles := pcs.piles.mapCards fun c =>
            if c.cardType == cardType && c.affliction.isNone then { c with affliction := some aff } else c } }

private def applyPowerLifecycleEffect (cs : CombatState) (eff : PowerLifecycleEffect) : CombatState :=
  match eff with
  | .afflictMatchingCards pid cardType aff =>
      afflictMatchingPlayerCards cs pid cardType aff
  | .applyPowerToLivingTeammates applier pid amt pType sType iType =>
      match cs.findCreature applier with
      | none => cs
      | some owner =>
          let mates := (cs.getTeammatesOf owner.side).filter fun c =>
            c.isAlive && c.isPlayer && c.id != applier
          mates.foldl (fun s mate =>
            let (iid, sAlloc) := s.allocInstanceId
            let clamped := PowerInstance.clampAmount (if sType == .single then 1 else amt)
            let p : PowerInstance :=
              { instanceId := iid, modelId := pid, ownerId := mate.id, applierId := some applier
              , powerType := pType, stackType := sType, instanceType := iType, amount := clamped }
            if p.shouldRemoveDueToAmount then sAlloc
            else
              let added := sAlloc.updateCreature mate.id fun c => { c with powers := c.powers ++ [p] }
              added.recordHistory (.powerReceived added.turnStamp pid mate.id (some applier) (Dec.ofInt clamped))) cs
  | .removeTeammatePowersByApplier applier pid =>
      match cs.findCreature applier with
      | none => cs
      | some owner =>
          let mates := cs.getTeammatesOf owner.side
          mates.foldl (fun s mate =>
            s.updateCreature mate.id fun c =>
              { c with powers := c.powers.filter fun p => !(p.modelId == pid && p.applierId == some applier) }) cs
  | .ensureInterceptAndAddCovered applier covered =>
      let interceptMid := ModelId.mkPower "INTERCEPT_POWER"
      let patchCovered (s : CombatState) (iid : PowerInstanceId) : CombatState :=
        s.updateCreature applier fun c =>
          { c with powers := c.powers.map fun p =>
              if p.instanceId == iid then
                let cur := p.internalData.getNatListD InternalKey.interceptCovered []
                let next := if cur.contains covered then cur else cur ++ [covered]
                { p with internalData := p.internalData.setNatList InternalKey.interceptCovered next }
              else p }
      match cs.findCreature applier with
      | none => cs
      | some appC =>
          match appC.powers.find? (·.modelId == interceptMid) with
          | some existing => patchCovered cs existing.instanceId
          | none =>
              let newIid := cs.nextInstanceId
              let sAlloc := { cs with nextInstanceId := cs.nextInstanceId + 1 }
              let p : PowerInstance :=
                { instanceId := newIid, modelId := interceptMid, ownerId := applier
                , applierId := some covered, powerType := .buff, stackType := .single, amount := 1 }
              let added := sAlloc.updateCreature applier fun c => { c with powers := c.powers ++ [p] }
              let recorded := added.recordHistory (.powerReceived added.turnStamp interceptMid applier (some covered) Dec.one)
              patchCovered recorded newIid
  | .removeCoveredAndPruneIntercept applier covered =>
      let coveredMid := ModelId.mkPower "COVERED_POWER"
      let interceptMid := ModelId.mkPower "INTERCEPT_POWER"
      let stillCovered := (cs.findCreature covered).any fun c =>
        c.powers.any fun p => p.modelId == coveredMid && p.applierId == some applier
      if stillCovered then cs
      else cs.updateCreature applier fun c =>
        { c with powers := c.powers.filterMap fun p =>
            if p.modelId == interceptMid then
              let cur := p.internalData.getNatListD InternalKey.interceptCovered []
              let next := cur.filter (· != covered)
              if next.isEmpty then none
              else some { p with internalData := p.internalData.setNatList InternalKey.interceptCovered next }
            else some p }

private def applyPowerLifecycleEffects (cs : CombatState) (effects : List PowerLifecycleEffect) : CombatState :=
  effects.foldl applyPowerLifecycleEffect cs

private def afterPowerRemoved (cs : CombatState) (owner : Creature)
    (power : PowerInstance) : CombatState :=
  if power.modelId == swordSagePowerId then
    owner.playerId.elim cs fun pid => adjustBladeReplay cs pid (-power.amount) (fun _ => true)
  else if power.modelId == ModelId.mkPower "BURROWED_POWER" && cs.isInProgress && !cs.isEnding &&
      cs.pendingLoss.isNone && owner.isAlive && owner.block > 0 then
    -- The native removal passes a null breaker. After detachment neither the Burrowed
    -- listener nor any currently modeled null-breaker listener can act on this creature.
    cs.updateCreature owner.id (fun current => current.loseBlockInternal (Dec.ofNat Creature.statCap))
  else match power.internalData.getStr? InternalKey.clearAfflictionOnRemove with
    | some entry =>
        let affId := ModelId.mkAffliction entry
        match owner.playerId with
        | some pid => clearPlayerAffliction cs pid affId
        | none => cs.players.foldl (fun s p => clearPlayerAffliction s p.playerId affId) cs
    | none => cs

/-- First combat-pile insertion, before generated-card reactions. A clone already copies Replay. -/
def swordSageCardEntered (cs : CombatState) (ref : ListenerRef) (card : CardInstance) : CombatState :=
  match ref with
  | .power owner iid mid =>
    if mid == swordSagePowerId && card.modelId == ModelId.mkCard "SOVEREIGN_BLADE" then
      match cs.findCreature owner with
      | some creature =>
        if creature.playerId == some card.ownerId then
          (creature.powers.find? (·.instanceId == iid)).elim cs fun power =>
            adjustBladeReplay cs card.ownerId power.amount (·.instanceId == card.instanceId)
        else cs
      | none => cs
    else cs
  | _ => cs

/-- Detach matching instances before dispatching their removal callbacks. -/
def removePowers (cs : CombatState) (owner : Creature) (shouldRemove : PowerInstance → Bool) : CombatState :=
  let parts := owner.powers.partition shouldRemove
  let detached := cs.updateCreature owner.id fun c => { c with powers := parts.2 }
  parts.1.foldl (fun s p => afterPowerRemoved s owner p) detached

private def setLivePowerAmount (cs : CombatState) (owner : Creature) (power : PowerInstance) : CombatState :=
  cs.updateCreature owner.id fun c =>
    { c with powers := c.powers.map fun p => if p.instanceId == power.instanceId then power else p }

private def finishPowerAmountChange (cs : CombatState) (owner : Creature) (power : PowerInstance)
    (delta : Int) : CombatState :=
  let changed := afterPowerAmountChanged cs owner power delta
  if power.shouldRemoveDueToAmount then
    let detached := changed.updateCreature owner.id fun c =>
      { c with powers := c.powers.filter (·.instanceId != power.instanceId) }
    afterPowerRemoved detached owner power
  else changed

-- ShrinkPower.StackType is derived from Amount, not a cap on PowerCmd.ModifyAmount.
private def withPowerAmount (p : PowerInstance) (amount : Int) : PowerInstance :=
  { p with amount, stackType :=
      if p.modelId == ModelId.mkPower "SHRINK_POWER" then
        if amount < 0 then .single else .counter
      else p.stackType }

private def isFixedSingle (p : PowerInstance) : Bool :=
  p.stackType == .single &&
    p.modelId != ModelId.mkPower "SHRINK_POWER" &&
    p.modelId != ModelId.mkPower "REATTACH_POWER" &&
    p.modelId != ModelId.mkPower "HEX_POWER"

private def decrementPowerWithoutHooks (cs : CombatState) (targetId : CreatureId) (instId : PowerInstanceId) : CombatState :=
  cs.updateCreature targetId fun c =>
    { c with powers := c.powers.filterMap fun p =>
        if p.instanceId == instId then
          let next := withPowerAmount p (PowerInstance.clampAmount (p.amount - 1))
          if next.shouldRemoveDueToAmount then none else some next
        else some p }

/-- Decrement a power by 1 and remove it if `shouldRemoveDueToAmount`.
    Ref: `PowerCmd.Decrement` & `PowerCmd.ModifyAmount`. -/
def decrementPowerById (cs : CombatState) (targetId : CreatureId) (instId : PowerInstanceId) : CombatState :=
  match cs.findCreature targetId with
  | none => cs
  | some owner =>
    match owner.powers.find? (·.instanceId == instId) with
    | none => cs
    | some power =>
      let updated := withPowerAmount power (PowerInstance.clampAmount (power.amount - 1))
      finishPowerAmountChange (setLivePowerAmount cs owner updated) owner updated (-1)

/-- Run `AfterModifyingPowerAmountReceived` callbacks (falling back to Artifact decrement). -/
private def consumeTriggeredModifiers (cs : CombatState) (reg : BehaviorRegistry)
    (pow : PowerInstance) (mods : List ListenerRef) : CombatState :=
  mods.foldl (fun acc ref =>
    match (reg ref.modelId).afterModifyingPowerAmountReceived (resolveListenerCtx acc ref) pow with
    | some (.decrementPower ownerId instId) =>
        decrementPowerWithoutHooks acc ownerId instId
    | some (.updateRelicData pid mid patches) =>
        acc.patchRelicData pid mid patches
    | none =>
        match ref with
        | .power ownerId instId mid =>
            if mid == ModelId.mkPower "ARTIFACT_POWER" then
              decrementPowerWithoutHooks acc ownerId instId
            else acc
        | _ => acc) cs

private abbrev LinkedStat := PowerInstance → Option (CombatState → Dec → CombatState)

private def runLinkedStat (next : Option (CombatState → Dec → CombatState)) (cs : CombatState)
    (delta : Dec) : CombatState :=
  next.elim cs (fun apply => apply cs delta)

private def stackLinkedStat (next : Option (CombatState → Dec → CombatState))
    (deltaInt : Int) (amount : Dec) (newAmount : Int) : Option (CombatState → Dec → CombatState) :=
  if deltaInt == 0 || Dec.eqVal amount (Dec.ofInt newAmount) then none else next

private def applyListenerPatch (s : CombatState) (ref : ListenerRef)
    (patches : List (String × Option InternalVal)) : CombatState :=
  if patches.isEmpty then s else
    match ref with
    | .relic pid mid => s.patchRelicData pid mid patches
    | .power oid iid _ => s.patchPowerData oid iid patches
    | _ => s

private def pushPowerReactions (s : CombatState) (reactions : List PowerAmountReaction) : CombatState :=
  if reactions.isEmpty then s else { s with pendingPowerReactions := s.pendingPowerReactions ++ reactions }

/-- PowerCmd.Apply and ModifyAmount notify the snapshot again with the modified
    amount, before a zero stack is removed. Blocked changes do not trigger it. -/
private def dispatchPowerAmountData (cs : CombatState) (reg : BehaviorRegistry)
    (pow : PowerInstance) (amount : Dec) (target : Creature) (applier : Option Creature)
    (cardSource : Option CardInstance) (subs : List (ModId × ModelId)) (after : Bool := false) : CombatState :=
  if after && Dec.eqVal amount Dec.zero then cs else
  runSnapshotHooks (snapshotCombatListeners cs subs) cs fun s ref =>
    let hook := reg ref.modelId
    let ctx := resolveListenerCtx s ref
    let notify := bif after then hook.afterPowerAmountChanged else hook.beforePowerAmountChanged
    let s1 := applyListenerPatch s ref (notify ctx pow amount target applier cardSource)
    if !after then s1
    else pushPowerReactions s1 (hook.afterPowerAmountChangedReactions ctx s1 pow amount target applier)

private def modifyPowerAmountCore (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (instId : PowerInstanceId) (offset : Dec)
    (applierId : Option CreatureId) (modSubscribers : List (ModId × ModelId))
    (linked : LinkedStat) (cardSource : Option CardInstance := none) : CombatState × Int :=
  if cs.isEnding || isCombatEnding cs reg modSubscribers then (cs, 0)
  else
    match cs.findCreature targetId with
    | none => (cs, 0)
    | some target =>
        match target.powers.find? (·.instanceId == instId) with
        | none => (cs, 0)
        | some pow =>
            let applier := applierId.bind cs.findCreature
            let cs0 := dispatchPowerAmountData cs reg pow offset target applier cardSource modSubscribers
            let offset1 :=
              match applier with
              | some a =>
                  if cs0.containsCreature a.id then
                    (modifyPowerAmountGiven cs0 reg pow (some a) offset target modSubscribers cardSource).1
                  else offset
              | none => offset
            let received := modifyPowerAmountReceived cs0 reg pow target offset1 applier modSubscribers
            let offset2 := received.1
            let cs1 := consumeTriggeredModifiers cs0 reg pow received.2
            let deltaInt :=
              if isFixedSingle pow then 0 else offset2.truncate
            let newAmount := PowerInstance.clampAmount (pow.amount + deltaInt)
            let updatedPow :=
              { withPowerAmount pow newAmount with
                internalData := (reg pow.modelId).onModifyPowerData pow newAmount }
            let linked := stackLinkedStat (linked pow) deltaInt offset2 newAmount
            let cs2 := setLivePowerAmount cs1 target updatedPow
            let recorded := cs2.recordHistory (.powerReceived cs2.turnStamp pow.modelId targetId applierId offset2)
            let linkedState := runLinkedStat linked recorded offset2
            let notified := dispatchPowerAmountData linkedState reg updatedPow
              (if offset2.truncate == 0 then Dec.zero else offset2) target applier cardSource modSubscribers true
            (finishPowerAmountChange notified target updatedPow deltaInt, newAmount)

private def applyEnsurePower (cs : CombatState) (target : Creature)
    (spec : ModelId × Int × PowerType × PowerStackType × Bool) : CombatState :=
  let (mid, amt, pType, sType, isSec) := spec
  if target.hasPower mid then cs
  else
    let (iid, csAlloc) := cs.allocInstanceId
    let extra : PowerInstance :=
      { instanceId := iid, modelId := mid, ownerId := target.id, powerType := pType
      , stackType := sType, ownerIsSecondaryEnemy := isSec, amount := amt }
    csAlloc.updateCreature target.id fun c => { c with powers := c.powers ++ [extra] }

private def installPower (cs : CombatState) (reg : BehaviorRegistry) (owner : Creature)
    (power : PowerInstance) (modified : Dec) (cardSource : Option CardInstance)
    (subs : List (ModId × ModelId)) : CombatState × Option PowerInstance :=
  let recorded := if Dec.eqVal modified Dec.zero then cs
    else cs.recordHistory (.powerReceived cs.turnStamp power.modelId power.ownerId power.applierId modified)
  if power.shouldRemoveDueToAmount then (recorded, none)
  else
    let next := recorded.updateCreature power.ownerId fun c => { c with powers := c.powers ++ [power] }
    let afterAff := match (reg power.modelId).onPowerAppliedAfflictAll with
      | some aff => owner.playerId.elim next fun pid => afflictAllPlayerCards next pid aff
      | none => next
    let afterEns := match (reg power.modelId).onPowerAppliedEnsurePower with
      | some spec => applyEnsurePower afterAff owner spec
      | none => afterAff
    let changed := afterPowerAmountChanged afterEns owner power modified.truncate
    let appliedCtx := resolveListenerCtx changed (.power power.ownerId power.instanceId power.modelId)
    let appliedCards := (reg power.modelId).afterPowerApplied appliedCtx changed
    let withCards := applyCardUpgradeEffects changed reg appliedCards
    let withLifecycle := applyPowerLifecycleEffects withCards
      ((reg power.modelId).afterPowerAppliedEffects appliedCtx withCards)
    (dispatchPowerAmountData withLifecycle reg power modified owner (power.applierId.bind cs.findCreature)
      cardSource subs true, some power)

private def applyPowerCore (cs : CombatState) (reg : BehaviorRegistry)
    (template : PowerInstance) (targetId : CreatureId) (amount : Dec)
    (applierId : Option CreatureId) (modSubscribers : List (ModId × ModelId))
    (linked : LinkedStat) (cardSource : Option CardInstance := none) : CombatState × Option PowerInstance :=
  if cs.isEnding || Dec.eqVal amount Dec.zero || isCombatEnding cs reg modSubscribers then (cs, none)
  else
    match cs.findCreature targetId with
    | none => (cs, none)
    | some target =>
        if !target.isHittableFlag || (snapshotCombatListeners cs modSubscribers).any (fun ref =>
            !(reg ref.modelId).shouldAllowHitting (resolveListenerCtx cs ref) target) then (cs, none)
        else
          match findExistingInstanceForStacking template target applierId with
          | some existing =>
              let modified := modifyPowerAmountCore cs reg targetId existing.instanceId amount applierId modSubscribers linked cardSource
              (modified.1, if modified.2 == 0 then none else
                (modified.1.findCreature targetId).bind (·.powers.find? (·.instanceId == existing.instanceId)))
          | none =>
              let (newInstId, csAlloc) := cs.allocInstanceId
              let applier := applierId.bind csAlloc.findCreature
              let cs0 := dispatchPowerAmountData csAlloc reg template amount target applier cardSource modSubscribers
              let (amt1, _) :=
                match applier with
                | some a =>
                    if cs0.containsCreature a.id then
                      modifyPowerAmountGiven cs0 reg template (some a) amount target modSubscribers cardSource
                    else (amount, [])
                | none => (amount, [])
              let (amt2, recvMods) :=
                modifyPowerAmountReceived cs0 reg template target amt1 applier modSubscribers
              let scaled :=
                if template.modelId == ModelId.mkPower "SLIPPERY_POWER" && target.side == .enemy then
                  match cs0.players with
                  | _ :: _ :: tail => Dec.mul amt2 (Dec.ofNat (tail.length + 2))
                  | _ => amt2
                else if template.modelId == ModelId.mkPower "SKITTISH_POWER" && target.side == .enemy &&
                    cs0.players.length > 1 then
                  Dec.mul amt2 (Dec.ofScaled (100 + 50 * Int.ofNat (cs0.players.length - 1)) 2)
                else if (template.modelId == ModelId.mkPower "PLOW_POWER" ||
                    template.modelId == ModelId.mkPower "REGEN_POWER") && target.side == .enemy &&
                    cs0.players.length > 1 then
                  Dec.mul amt2 (Dec.ofNat cs0.players.length)
                else if (template.modelId == ModelId.mkPower "REATTACH_POWER" ||
                    template.modelId == ModelId.mkPower "FLUTTER_POWER") &&
                    target.side == .enemy && cs0.players.length > 1 then
                  Dec.mul (Dec.mul amt2 (Dec.ofNat cs0.players.length)) (Dec.ofScaled 12 1)
                else amt2
              -- `Temporary*Power.BeforeApplied` sees the already-modified amount,
              -- and its linked stat is applied before the temporary power is installed.
              let followed := runLinkedStat (linked template) cs0 scaled
              let cs1 := consumeTriggeredModifiers followed reg template recvMods
              let rawInt := if isFixedSingle template then
                  if scaled.truncate == 0 then 0 else 1
                else scaled.truncate
              let clamped := PowerInstance.clampAmount rawInt
              let newPow : PowerInstance :=
                { withPowerAmount template clamped with
                  instanceId := newInstId
                , ownerId := targetId
                , applierId := applierId
                , ownerIsSecondaryEnemy :=
                    template.ownerIsSecondaryEnemy || template.modelId == ModelId.mkPower "MINION_POWER"
                , internalData := (reg template.modelId).initPowerData cs1 target template.internalData
                , skipNextDurationTick :=
                    (target.side == .player && cs1.currentSide == .enemy && template.powerType == .debuff) ||
                    (target.side == .enemy && cs1.currentSide == .enemy && template.modelId == ModelId.mkPower "RITUAL_POWER") }
              installPower cs1 reg target newPow scaled cardSource modSubscribers

private def vanillaLinkedStat (reg : BehaviorRegistry) (targetId : CreatureId)
    (applierId : Option CreatureId) (modSubscribers : List (ModId × ModelId))
    (cardSource : Option CardInstance := none) : LinkedStat := fun power =>
  if power.modelId.category != ModelCategory.power.slug then none
  else (Sts2Model.Catalog.temporaryPowerLink power.modelId.entry).map fun (stat, sign) cs delta =>
    let template : PowerInstance :=
      { instanceId := 0, modelId := ModelId.mkPower stat, ownerId := targetId, allowNegative := stat != "THORNS_POWER" }
    let delta := if sign == -1 then delta.neg else delta
    (applyPowerCore cs reg template targetId delta applierId modSubscribers (fun _ => none) cardSource).1

/-- Modify the live instance, run linked stat adjustments, and remove an expired amount. -/
def modifyPowerAmount (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (instId : PowerInstanceId) (offset : Dec)
    (applierId : Option CreatureId := none)
    (modSubscribers : List (ModId × ModelId) := [])
    (cardSource : Option CardInstance := none) : CombatState × Int :=
  modifyPowerAmountCore cs reg targetId instId offset applierId modSubscribers
    (vanillaLinkedStat reg targetId applierId modSubscribers cardSource) cardSource

/-- Apply or stack a power with source modifiers, Artifact and linked-stat semantics. -/
def applyPower (cs : CombatState) (reg : BehaviorRegistry)
    (template : PowerInstance) (targetId : CreatureId) (amount : Dec)
    (applierId : Option CreatureId := none)
    (modSubscribers : List (ModId × ModelId) := [])
    (cardSource : Option CardInstance := none) : CombatState × Option PowerInstance :=
  applyPowerCore cs reg template targetId amount applierId modSubscribers
    (vanillaLinkedStat reg targetId applierId modSubscribers cardSource) cardSource

/-- Remove a specific power instance from a creature. Ref: `PowerCmd.Remove`. -/
def removePower (cs : CombatState) (targetId : CreatureId) (instId : PowerInstanceId) : CombatState :=
  (cs.findCreature targetId).elim cs fun owner => removePowers cs owner (·.instanceId == instId)

/-- Remove all instances matching `powerModelId` from `targetId`. Ref: `PowerCmd.Remove<T>`. -/
def removePowerByModel (cs : CombatState) (targetId : CreatureId) (powerModelId : ModelId) : CombatState :=
  (cs.findCreature targetId).elim cs fun owner => removePowers cs owner (·.modelId == powerModelId)

/-- Detach one instance and run its `AfterRemoved` card edits (native `PowerCmd.Remove`).
    Uses the detached instance's own context, since the live listener is already gone. -/
def removePowerWithHooks (cs : CombatState) (reg : BehaviorRegistry)
    (ownerId : CreatureId) (instId : PowerInstanceId) : CombatState :=
  match cs.findCreature ownerId with
  | none => cs
  | some owner =>
      match owner.powers.find? (·.instanceId == instId) with
      | none => cs
      | some power =>
          let ctx := resolveListenerCtx cs (.power ownerId instId power.modelId)
          let removed := removePower cs ownerId instId
          let afterCards := applyCardUpgradeEffects removed reg ((reg power.modelId).afterPowerRemoved ctx removed)
          applyPowerLifecycleEffects afterCards ((reg power.modelId).afterPowerRemovedEffects ctx afterCards)

/-- Directly assign a power's amount (`PowerModel.SetAmount`, e.g. `RollingBoulderPower`). -/
def setPowerAmountDirect (cs : CombatState) (ownerId : CreatureId) (instId : PowerInstanceId)
    (newAmount : Int) : CombatState :=
  cs.updateCreature ownerId fun c =>
    { c with powers := c.powers.map fun p =>
        if p.instanceId == instId then { p with amount := PowerInstance.clampAmount newAmount } else p }

/-- Clear `skipNextDurationTick` without decrementing (`RitualPower` / `TickDownDuration`). -/
def clearSkipDurationTick (cs : CombatState) (targetId : CreatureId) (instId : PowerInstanceId) : CombatState :=
  cs.updateCreature targetId fun c =>
    { c with powers := c.powers.map fun q =>
        if q.instanceId == instId then { q with skipNextDurationTick := false } else q }

/-- Tick down a duration-based power (`Vulnerable`, `Weak`, `Frail`), respecting `SkipNextDurationTick`.
    Ref: `PowerCmd.TickDownDuration`. -/
def tickDownDuration (cs : CombatState) (targetId : CreatureId) (instId : PowerInstanceId) : CombatState :=
  match cs.findCreature targetId |>.bind (·.powers.find? (·.instanceId == instId)) with
  | none => cs
  | some p =>
      if p.skipNextDurationTick then
        clearSkipDurationTick cs targetId instId
      else
        decrementPowerById cs targetId instId

theorem patchRelicData_preserves_orbCapacities (cs : CombatState) (pid : PlayerId)
    (mid : ModelId) (patches : List (String × Option InternalVal)) :
    playerOrbCapacities (cs.patchRelicData pid mid patches) = playerOrbCapacities cs := by
  unfold CombatState.patchRelicData CombatState.updatePlayer playerOrbCapacities
  split
  · rfl
  · dsimp only
    rw [List.map_map]
    congr 1
    funext p
    dsimp only [Function.comp_def]
    split <;> rfl

theorem patchPowerData_preserves_orbCapacities (cs : CombatState) (oid : CreatureId)
    (iid : PowerInstanceId) (patches : List (String × Option InternalVal)) :
    playerOrbCapacities (cs.patchPowerData oid iid patches) = playerOrbCapacities cs := by
  unfold CombatState.patchPowerData
  split
  · rfl
  · rfl

private theorem decrementPowerWithoutHooks_preserves_players (cs : CombatState)
    (targetId : CreatureId) (instId : PowerInstanceId) :
    (decrementPowerWithoutHooks cs targetId instId).players = cs.players := rfl

private theorem adjustBladeReplay_preserves_orbCapacities (cs : CombatState) (pid : PlayerId)
    (delta : Int) (eligible : CardInstance → Bool) :
    playerOrbCapacities (adjustBladeReplay cs pid delta eligible) = playerOrbCapacities cs := by
  unfold adjustBladeReplay
  split
  · rfl
  · unfold playerOrbCapacities CombatState.updatePlayer
    dsimp only
    rw [List.map_map]
    congr 1
    funext p
    dsimp only [Function.comp_def]
    split
    · cases p.combatState <;> rfl
    · rfl

private theorem afterPowerAmountChanged_preserves_orbCapacities (cs : CombatState)
    (owner : Creature) (power : PowerInstance) (delta : Int) :
    playerOrbCapacities (afterPowerAmountChanged cs owner power delta) = playerOrbCapacities cs := by
  unfold afterPowerAmountChanged
  split
  · cases owner.playerId
    · rfl
    · exact adjustBladeReplay_preserves_orbCapacities _ _ _ _
  · rfl

private theorem clearPlayerAffliction_preserves_orbCapacities (cs : CombatState) (pid : PlayerId)
    (affId : ModelId) :
    playerOrbCapacities (clearPlayerAffliction cs pid affId) = playerOrbCapacities cs := by
  unfold clearPlayerAffliction playerOrbCapacities CombatState.updatePlayer
  dsimp only
  rw [List.map_map]
  congr 1
  funext p
  dsimp only [Function.comp_def]
  split
  · cases p.combatState <;> rfl
  · rfl

private theorem modifyCardInPiles_preserves_orbCapacities (cs : CombatState) (pid : PlayerId)
    (cid : CardInstanceId) (update : CardInstance → CardInstance) :
    playerOrbCapacities (modifyCardInPiles cs pid cid update) = playerOrbCapacities cs := by
  unfold modifyCardInPiles playerOrbCapacities CombatState.updatePlayer
  dsimp only
  rw [List.map_map]
  congr 1
  funext p
  dsimp only [Function.comp_def]
  split
  · cases p.combatState with
    | none => rfl
    | some pcs => simp only [Option.map_some]; cases pcs.piles.findPileOf cid <;> rfl
  · rfl

private theorem applyCardUpgradeEffect_preserves_orbCapacities (cs : CombatState)
    (reg : BehaviorRegistry) (effect : CardUpgradeEffect) :
    playerOrbCapacities (applyCardUpgradeEffect cs reg effect) = playerOrbCapacities cs := by
  unfold applyCardUpgradeEffect
  split
  · rfl
  · exact modifyCardInPiles_preserves_orbCapacities _ _ _ _

private theorem applyCardUpgradeEffects_preserves_orbCapacities (cs : CombatState)
    (reg : BehaviorRegistry) (effects : List CardUpgradeEffect) :
    playerOrbCapacities (applyCardUpgradeEffects cs reg effects) = playerOrbCapacities cs := by
  unfold applyCardUpgradeEffects
  induction effects generalizing cs with
  | nil => rfl
  | cons effect rest ih =>
      rw [List.foldl_cons, ih, applyCardUpgradeEffect_preserves_orbCapacities]

private theorem afflictAllPlayerCards_preserves_orbCapacities (cs : CombatState) (pid : PlayerId)
    (aff : AfflictionInstance) :
    playerOrbCapacities (afflictAllPlayerCards cs pid aff) = playerOrbCapacities cs := by
  unfold afflictAllPlayerCards playerOrbCapacities CombatState.updatePlayer
  dsimp only
  rw [List.map_map]
  congr 1
  funext p
  dsimp only [Function.comp_def]
  split
  · cases p.combatState <;> rfl
  · rfl

private theorem afflictMatchingPlayerCards_preserves_orbCapacities (cs : CombatState) (pid : PlayerId)
    (cardType : CardType) (aff : AfflictionInstance) :
    playerOrbCapacities (afflictMatchingPlayerCards cs pid cardType aff) = playerOrbCapacities cs := by
  unfold afflictMatchingPlayerCards playerOrbCapacities CombatState.updatePlayer
  dsimp only
  rw [List.map_map]
  congr 1
  funext p
  dsimp only [Function.comp_def]
  split
  · cases p.combatState <;> rfl
  · rfl

private theorem applyPowerLifecycleEffect_preserves_orbCapacities (cs : CombatState)
    (eff : PowerLifecycleEffect) :
    playerOrbCapacities (applyPowerLifecycleEffect cs eff) = playerOrbCapacities cs := by
  cases eff with
  | afflictMatchingCards pid cardType aff =>
      exact afflictMatchingPlayerCards_preserves_orbCapacities cs pid cardType aff
  | applyPowerToLivingTeammates applier pid amt pType sType iType =>
      simp only [applyPowerLifecycleEffect]
      split
      · rfl
      · rename_i owner hFind
        generalize ((cs.getTeammatesOf owner.side).filter fun c => c.isAlive && c.isPlayer && c.id != applier) = mates
        clear hFind
        induction mates generalizing cs with
        | nil => rfl
        | cons _ _ ih =>
            rw [List.foldl_cons, ih]
            unfold CombatState.allocInstanceId
            dsimp only
            split <;> (try split) <;> rfl
  | removeTeammatePowersByApplier applier pid =>
      simp only [applyPowerLifecycleEffect]
      split
      · rfl
      · rename_i owner hFind
        generalize cs.getTeammatesOf owner.side = mates
        clear hFind
        induction mates generalizing cs with
        | nil => rfl
        | cons _ _ ih => rw [List.foldl_cons, ih]; rfl
  | ensureInterceptAndAddCovered applier covered =>
      simp only [applyPowerLifecycleEffect]
      split
      · rfl
      · split <;> rfl
  | removeCoveredAndPruneIntercept applier covered =>
      simp only [applyPowerLifecycleEffect]
      split <;> rfl

private theorem applyPowerLifecycleEffects_preserves_orbCapacities (cs : CombatState)
    (effects : List PowerLifecycleEffect) :
    playerOrbCapacities (applyPowerLifecycleEffects cs effects) = playerOrbCapacities cs := by
  unfold applyPowerLifecycleEffects
  induction effects generalizing cs with
  | nil => rfl
  | cons eff rest ih =>
      rw [List.foldl_cons, ih, applyPowerLifecycleEffect_preserves_orbCapacities]

private theorem applyEnsurePower_preserves_orbCapacities (cs : CombatState) (target : Creature)
    (spec : ModelId × Int × PowerType × PowerStackType × Bool) :
    playerOrbCapacities (applyEnsurePower cs target spec) = playerOrbCapacities cs := by
  unfold applyEnsurePower CombatState.allocInstanceId
  dsimp only
  split <;> rfl

private theorem foldl_clearPlayerAffliction_preserves_orbCapacities (ps : List Player)
    (s : CombatState) (affId : ModelId) :
    playerOrbCapacities (ps.foldl (fun st p => clearPlayerAffliction st p.playerId affId) s) =
      playerOrbCapacities s := by
  induction ps generalizing s with
  | nil => rfl
  | cons _ rest ih =>
      rw [List.foldl_cons, ih, clearPlayerAffliction_preserves_orbCapacities]

private theorem afterPowerRemoved_preserves_orbCapacities (cs : CombatState)
    (owner : Creature) (power : PowerInstance) :
    playerOrbCapacities (afterPowerRemoved cs owner power) = playerOrbCapacities cs := by
  unfold afterPowerRemoved
  split
  · cases owner.playerId
    · rfl
    · exact adjustBladeReplay_preserves_orbCapacities _ _ _ _
  · split
    · rfl
    · cases power.internalData.getStr? InternalKey.clearAfflictionOnRemove with
      | none => rfl
      | some entry =>
          cases owner.playerId with
          | none => exact foldl_clearPlayerAffliction_preserves_orbCapacities _ _ _
          | some pid => exact clearPlayerAffliction_preserves_orbCapacities _ _ _

private theorem finishPowerAmountChange_preserves_orbCapacities (cs : CombatState)
    (owner : Creature) (power : PowerInstance) (delta : Int) :
    playerOrbCapacities (finishPowerAmountChange cs owner power delta) = playerOrbCapacities cs := by
  unfold finishPowerAmountChange
  split
  · rw [afterPowerRemoved_preserves_orbCapacities]
    exact afterPowerAmountChanged_preserves_orbCapacities _ _ _ _
  · exact afterPowerAmountChanged_preserves_orbCapacities _ _ _ _

theorem removePowers_preserves_orbCapacities (cs : CombatState) (owner : Creature)
    (shouldRemove : PowerInstance → Bool) :
    playerOrbCapacities (removePowers cs owner shouldRemove) = playerOrbCapacities cs := by
  have fold : ∀ (ps : List PowerInstance) (s : CombatState),
      playerOrbCapacities (ps.foldl (fun st p => afterPowerRemoved st owner p) s) =
        playerOrbCapacities s := by
    intro ps
    induction ps with
    | nil => intro s; rfl
    | cons p rest ih =>
      intro s
      rw [List.foldl_cons, ih, afterPowerRemoved_preserves_orbCapacities]
  unfold removePowers
  rw [fold]
  rfl

theorem removePower_preserves_orbCapacities (cs : CombatState) (target : CreatureId) (instId : PowerInstanceId) :
    playerOrbCapacities (removePower cs target instId) = playerOrbCapacities cs := by
  unfold removePower
  cases cs.findCreature target
  · rfl
  · exact removePowers_preserves_orbCapacities _ _ _

/-- Detaching a power and applying its `AfterRemoved` card edits preserves every
    player's orb-slot capacity (only combat piles and creature powers change). -/
theorem removePowerWithHooks_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (ownerId : CreatureId) (iid : PowerInstanceId) :
    playerOrbCapacities (removePowerWithHooks cs reg ownerId iid) = playerOrbCapacities cs := by
  unfold removePowerWithHooks
  split
  · rfl
  · split
    · rfl
    · dsimp only
      rw [applyPowerLifecycleEffects_preserves_orbCapacities,
        applyCardUpgradeEffects_preserves_orbCapacities, removePower_preserves_orbCapacities]

private theorem applyListenerPatch_preserves_orbCapacities (s : CombatState) (ref : ListenerRef)
    (patches : List (String × Option InternalVal)) :
    playerOrbCapacities (applyListenerPatch s ref patches) = playerOrbCapacities s := by
  unfold applyListenerPatch
  split
  · rfl
  · cases ref with
    | relic pid mid => exact patchRelicData_preserves_orbCapacities _ _ _ _
    | power oid iid _ => exact patchPowerData_preserves_orbCapacities _ _ _ _
    | _ => rfl

private theorem pushPowerReactions_preserves_orbCapacities (s : CombatState)
    (reactions : List PowerAmountReaction) :
    playerOrbCapacities (pushPowerReactions s reactions) = playerOrbCapacities s := by
  unfold pushPowerReactions
  split <;> rfl

private theorem dispatchPowerAmountData_preserves_orbCapacities
    (cs : CombatState) (reg : BehaviorRegistry) (pow : PowerInstance) (amount : Dec)
    (target : Creature) (applier : Option Creature) (cardSource : Option CardInstance)
    (subs : List (ModId × ModelId)) (after : Bool) :
    playerOrbCapacities (dispatchPowerAmountData cs reg pow amount target applier cardSource subs after) =
      playerOrbCapacities cs := by
  unfold dispatchPowerAmountData runSnapshotHooks
  split
  · rfl
  generalize snapshotCombatListeners cs subs = refs
  induction refs generalizing cs with
  | nil => rfl
  | cons ref _ ih =>
      rw [List.foldl_cons, ih]
      split
      · dsimp only
        split
        · exact applyListenerPatch_preserves_orbCapacities _ _ _
        · rw [pushPowerReactions_preserves_orbCapacities]
          exact applyListenerPatch_preserves_orbCapacities _ _ _
      · rfl

private theorem installPower_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (owner : Creature) (power : PowerInstance) (amount : Dec) (cardSource : Option CardInstance)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (installPower cs reg owner power amount cardSource subs).1 = playerOrbCapacities cs := by
  unfold installPower
  dsimp only
  have hRec : playerOrbCapacities (if Dec.eqVal amount Dec.zero then cs
      else cs.recordHistory (.powerReceived cs.turnStamp power.modelId power.ownerId power.applierId amount)) =
      playerOrbCapacities cs := by
    split <;> rfl
  split
  · exact hRec
  · dsimp only
    rw [dispatchPowerAmountData_preserves_orbCapacities, applyPowerLifecycleEffects_preserves_orbCapacities,
      applyCardUpgradeEffects_preserves_orbCapacities, afterPowerAmountChanged_preserves_orbCapacities]
    have hAff : ∀ s, playerOrbCapacities (match (reg power.modelId).onPowerAppliedAfflictAll with
        | some aff => owner.playerId.elim s fun pid => afflictAllPlayerCards s pid aff
        | none => s) = playerOrbCapacities s := by
      intro s
      cases (reg power.modelId).onPowerAppliedAfflictAll with
      | none => rfl
      | some aff =>
          cases owner.playerId with
          | none => rfl
          | some pid => exact afflictAllPlayerCards_preserves_orbCapacities _ _ _
    have hEns : ∀ s, playerOrbCapacities (match (reg power.modelId).onPowerAppliedEnsurePower with
        | some spec => applyEnsurePower s owner spec
        | none => s) = playerOrbCapacities s := by
      intro s
      cases (reg power.modelId).onPowerAppliedEnsurePower with
      | none => rfl
      | some spec => exact applyEnsurePower_preserves_orbCapacities _ _ _
    rw [hEns, hAff]
    exact hRec

private theorem consumeTriggeredModifiers_preserves_orbCapacities (cs : CombatState)
    (reg : BehaviorRegistry) (pow : PowerInstance) (refs : List ListenerRef) :
    playerOrbCapacities (consumeTriggeredModifiers cs reg pow refs) = playerOrbCapacities cs := by
  induction refs generalizing cs with
  | nil => rfl
  | cons ref _ ih =>
    unfold consumeTriggeredModifiers at *
    rw [List.foldl_cons, ih]
    cases hEff : (reg ref.modelId).afterModifyingPowerAmountReceived (resolveListenerCtx cs ref) pow with
    | some eff =>
        cases eff with
        | decrementPower ownerId instId =>
            unfold playerOrbCapacities
            rw [decrementPowerWithoutHooks_preserves_players]
        | updateRelicData pid mid patches =>
            exact patchRelicData_preserves_orbCapacities _ _ _ _
    | none =>
        cases ref <;> dsimp only <;> try rfl
        split
        · unfold playerOrbCapacities
          rw [decrementPowerWithoutHooks_preserves_players]
        · rfl

private theorem runLinkedStat_preserves_orbCapacities (next : Option (CombatState → Dec → CombatState))
    (h : ∀ f, next = some f → ∀ s d, playerOrbCapacities (f s d) = playerOrbCapacities s)
    (cs : CombatState) (delta : Dec) :
    playerOrbCapacities (runLinkedStat next cs delta) = playerOrbCapacities cs := by
  cases next with
  | none => rfl
  | some f => exact h f rfl cs delta

private theorem stackLinkedStat_eq_some {next : Option (CombatState → Dec → CombatState)}
    {delta actual : Int} {amount : Dec} {f : CombatState → Dec → CombatState}
    (h : stackLinkedStat next delta amount actual = some f) : next = some f := by
  unfold stackLinkedStat at h
  split at h
  · contradiction
  · exact h

private theorem recordHistory_preserves_orbCapacities (cs : CombatState) (e : CombatHistoryEntry) :
    playerOrbCapacities (cs.recordHistory e) = playerOrbCapacities cs := rfl

private theorem setLivePowerAmount_preserves_orbCapacities (cs : CombatState) (c : Creature) (p : PowerInstance) :
    playerOrbCapacities (setLivePowerAmount cs c p) = playerOrbCapacities cs := rfl

private theorem modifyPowerAmountCore_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (instId : PowerInstanceId) (amount : Dec) (applier : Option CreatureId)
    (subs : List (ModId × ModelId)) (linked : LinkedStat) (cardSource : Option CardInstance := none)
    (h : ∀ p f, linked p = some f → ∀ s d, playerOrbCapacities (f s d) = playerOrbCapacities s) :
    playerOrbCapacities (modifyPowerAmountCore cs reg target instId amount applier subs linked cardSource).1 =
      playerOrbCapacities cs := by
  unfold modifyPowerAmountCore
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · dsimp only
        rw [finishPowerAmountChange_preserves_orbCapacities, dispatchPowerAmountData_preserves_orbCapacities,
            runLinkedStat_preserves_orbCapacities]
        · rw [recordHistory_preserves_orbCapacities, setLivePowerAmount_preserves_orbCapacities,
              consumeTriggeredModifiers_preserves_orbCapacities,
              dispatchPowerAmountData_preserves_orbCapacities]
        · intro f hf s d
          exact h _ f (stackLinkedStat_eq_some hf) s d

private theorem applyPowerCore_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (template : PowerInstance) (target : CreatureId) (amount : Dec) (applier : Option CreatureId)
    (subs : List (ModId × ModelId)) (linked : LinkedStat) (cardSource : Option CardInstance := none)
    (h : ∀ p f, linked p = some f → ∀ s d, playerOrbCapacities (f s d) = playerOrbCapacities s) :
    playerOrbCapacities (applyPowerCore cs reg template target amount applier subs linked cardSource).1 =
      playerOrbCapacities cs := by
  unfold applyPowerCore
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · exact modifyPowerAmountCore_preserves_orbCapacities _ _ _ _ _ _ _ _ _ h
        · rw [installPower_preserves_orbCapacities, consumeTriggeredModifiers_preserves_orbCapacities,
              runLinkedStat_preserves_orbCapacities _ (h template),
              dispatchPowerAmountData_preserves_orbCapacities]
          rfl

private theorem vanillaLinkedStat_preserves_orbCapacities (reg : BehaviorRegistry) (target : CreatureId)
    (applier : Option CreatureId) (subs : List (ModId × ModelId))
    (cardSource : Option CardInstance := none) :
    ∀ p f, vanillaLinkedStat reg target applier subs cardSource p = some f →
      ∀ s d, playerOrbCapacities (f s d) = playerOrbCapacities s := by
  intro p f h s d
  unfold vanillaLinkedStat at h
  split at h
  · contradiction
  · cases hk : Sts2Model.Catalog.temporaryPowerLink p.modelId.entry with
    | none => simp [hk] at h
    | some pair =>
        simp only [hk, Option.map_some, Option.some.injEq] at h
        subst f
        exact applyPowerCore_preserves_orbCapacities _ _ _ _ _ _ _ _ _ (by intros; contradiction)

theorem modifyPowerAmount_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (instId : PowerInstanceId) (amount : Dec) (applier : Option CreatureId)
    (subs : List (ModId × ModelId)) (cardSource : Option CardInstance := none) :
    playerOrbCapacities (modifyPowerAmount cs reg target instId amount applier subs cardSource).1 =
      playerOrbCapacities cs :=
  modifyPowerAmountCore_preserves_orbCapacities _ _ _ _ _ _ _ _ _
    (vanillaLinkedStat_preserves_orbCapacities _ _ _ _ _)

theorem applyPower_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (template : PowerInstance) (target : CreatureId) (amount : Dec) (applier : Option CreatureId)
    (subs : List (ModId × ModelId)) (cardSource : Option CardInstance := none) :
    playerOrbCapacities (applyPower cs reg template target amount applier subs cardSource).1 =
      playerOrbCapacities cs :=
  applyPowerCore_preserves_orbCapacities _ _ _ _ _ _ _ _ _
    (vanillaLinkedStat_preserves_orbCapacities _ _ _ _ _)

private theorem installPower_ownerIsSecondaryEnemy (cs : CombatState) (reg : BehaviorRegistry)
    (owner : Creature) (power : PowerInstance) (modified : Dec) (p : PowerInstance)
    (cardSource : Option CardInstance) (subs : List (ModId × ModelId))
    (hp : (installPower cs reg owner power modified cardSource subs).2 = some p) :
    p.ownerIsSecondaryEnemy = power.ownerIsSecondaryEnemy := by
  unfold installPower at hp
  by_cases hRem : power.shouldRemoveDueToAmount = true
  · simp [hRem] at hp
  · simp [hRem] at hp
    subst hp
    rfl

theorem applyPower_minionPower_sets_secondary_enemy_cmd (cs : CombatState) (reg : BehaviorRegistry)
    (template : PowerInstance) (targetId : CreatureId) (amount : Dec)
    (applierId : Option CreatureId) (subs : List (ModId × ModelId))
    (cardSource : Option CardInstance := none) (target : Creature) (p : PowerInstance)
    (hModel : template.modelId = ModelId.mkPower "MINION_POWER")
    (hFind : cs.findCreature targetId = some target)
    (hFresh : findExistingInstanceForStacking template target applierId = none)
    (hRes : (applyPower cs reg template targetId amount applierId subs cardSource).2 = some p) :
    p.ownerIsSecondaryEnemy = true := by
  unfold applyPower applyPowerCore at hRes
  split at hRes
  · contradiction
  · rw [hFind] at hRes
    dsimp only at hRes
    split at hRes
    · contradiction
    · rw [hFresh] at hRes
      dsimp only at hRes
      have hSec := installPower_ownerIsSecondaryEnemy _ _ _ _ _ _ _ _ hRes
      dsimp only at hSec
      rw [hModel, beq_self_eq_true, Bool.or_true] at hSec
      exact hSec

private theorem foldl_clearPlayerAffliction_preserves_enemies (ps : List Player)
    (s : CombatState) (affId : ModelId) :
    (ps.foldl (fun st p => clearPlayerAffliction st p.playerId affId) s).enemies = s.enemies := by
  induction ps generalizing s with
  | nil => rfl
  | cons _ rest ih =>
      rw [List.foldl_cons, ih]
      rfl

theorem afterPowerRemoved_preserves_enemies_powers (s : CombatState)
    (owner : Creature) (p : PowerInstance) :
    (afterPowerRemoved s owner p).enemies.map (fun cr => (cr.id, cr.powers)) =
      s.enemies.map (fun cr => (cr.id, cr.powers)) := by
  unfold afterPowerRemoved
  split
  · cases owner.playerId with
    | none => rfl
    | some _ => unfold adjustBladeReplay; split <;> rfl
  · split
    · unfold CombatState.updateCreature
      simp only [List.map_map]
      refine congrArg (fun f => List.map f s.enemies) (funext fun cr => ?_)
      dsimp only [Function.comp]
      split
      · unfold Creature.loseBlockInternal; split <;> rfl
      · rfl
    · cases p.internalData.getStr? InternalKey.clearAfflictionOnRemove with
      | none => rfl
      | some _ =>
          cases owner.playerId with
          | some _ => rfl
          | none => simp only [foldl_clearPlayerAffliction_preserves_enemies]

theorem removePowers_keeps_protected_and_strips_others_cmd (cs : CombatState)
    (c : Creature) (keep : List ModelId) (hMem : c ∈ cs.enemies) :
    ∃ c' ∈ (removePowers cs c (fun p => !keep.contains p.modelId)).enemies,
      c'.id = c.id ∧
      c'.powers = c.powers.filter (fun p => keep.contains p.modelId) := by
  have hFold : ∀ (xs : List PowerInstance) (s : CombatState),
      (xs.foldl (fun st p => afterPowerRemoved st c p) s).enemies.map (fun cr => (cr.id, cr.powers)) =
        s.enemies.map (fun cr => (cr.id, cr.powers)) := by
    intro xs
    induction xs with
    | nil => intro s; rfl
    | cons hd tl ih =>
        intro s
        rw [List.foldl_cons, ih, afterPowerRemoved_preserves_enemies_powers]
  have hFilt : List.filter (not ∘ fun p : PowerInstance => !keep.contains p.modelId) c.powers =
      c.powers.filter (fun p => keep.contains p.modelId) := by
    congr 1
    funext p
    simp
  have hPart : (c.powers.partition (fun p => !keep.contains p.modelId)).2 =
      c.powers.filter (fun p => keep.contains p.modelId) := by
    rw [List.partition_eq_filter_filter]
    exact hFilt
  have hDet : ∃ c' ∈ (cs.updateCreature c.id fun cr =>
        { cr with powers := c.powers.filter (fun p => keep.contains p.modelId) }).enemies,
      (c'.id, c'.powers) = (c.id, c.powers.filter (fun p => keep.contains p.modelId)) := by
    refine ⟨_, List.mem_map.mpr ⟨c, hMem, rfl⟩, ?_⟩
    simp
  unfold removePowers
  dsimp only
  rw [hPart]
  rcases hDet with ⟨c0, hMem0, hEq0⟩
  have hPairIn : (c.id, c.powers.filter (fun p => keep.contains p.modelId)) ∈
      ((cs.updateCreature c.id fun cr =>
          { cr with powers := c.powers.filter (fun p => keep.contains p.modelId) }).enemies.map
        (fun cr => (cr.id, cr.powers))) :=
    hEq0 ▸ List.mem_map.mpr ⟨c0, hMem0, rfl⟩
  rw [← hFold (c.powers.partition (fun p => !keep.contains p.modelId)).1] at hPairIn
  rcases List.mem_map.mp hPairIn with ⟨c', hMem', hPairEq⟩
  exact ⟨c', hMem', congrArg Prod.fst hPairEq, congrArg Prod.snd hPairEq⟩

end Sts2Model.Command
