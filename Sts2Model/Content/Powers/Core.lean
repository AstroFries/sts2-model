/-
  Core status, combat stat, and generic keyword-level Power behaviors.
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/*.cs`
-/
import Sts2Model.Hook.Behavior

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

def decrementAtOwnerTurnEnd (ctx : ListenerCtx) (participants : List CreatureId) : List HookEffect :=
  match ctx.ref with
  | .power owner iid _ => if participants.contains owner then [.modifyPowerAmount owner iid (-1)] else []
  | _ => []

def addPowerAmountForOwner (ctx : ListenerCtx) (player : Player) (amount : Dec) : Dec :=
  if ctx.ownerId == some player.creatureId then amount.add (Dec.ofInt ctx.amount) else amount

def poisonEnemyEffects (cs : CombatState) (giver : CreatureId) (amount : Int) : List HookEffect :=
  cs.hittableEnemies.map fun enemy =>
    .applyPowerById enemy.id (ModelId.mkPower "POISON_POWER") amount .debuff false (some giver)

def strengthBehavior : HookBehavior :=
  { HookBehavior.neutral with
    modifyDamageAdditive := fun ctx _ _ props dealer _ _ =>
      match dealer, ctx.ownerId with
      | some d, some oid =>
          if d.id == oid && props.isPoweredAttack then Dec.ofInt ctx.amount else Dec.zero
      | _, _ => Dec.zero }

private def accuracyBehavior : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props dealer card _ =>
      if props.isPoweredAttack && dealer.any (fun d => ctx.ownerId == some d.id) &&
          card.any (·.hasTag .shiv) then Dec.ofInt ctx.amount else Dec.zero }

def dexterityBehavior (cs : CombatState) : HookBehavior :=
  { HookBehavior.neutral with
    modifyBlockAdditive := fun ctx target _ props card _ =>
      let recipient := match card with
        | none => some target.id
        | some c => (cs.findPlayer c.ownerId).map (·.creatureId)
      if recipient.isSome && recipient == ctx.ownerId && props.isPoweredCardOrMonsterMoveBlock then
        Dec.ofInt ctx.amount else Dec.zero }

def vulnerableBehavior (cs : CombatState) : HookBehavior :=
  { HookBehavior.neutral with
    modifyDamageMultiplicative := fun ctx target _ props dealer _ =>
      match target, ctx.ownerId with
      | some t, some oid =>
          if t.id == oid && props.isPoweredAttack then
            let baseMul := Dec.ofScaled 15 1 -- 1.5m
            let hasPaperPhrog := match dealer.bind (·.playerId.bind cs.findPlayer) with
              | some p => p.creatureId != t.id &&
                  p.relics.any fun r => !r.isMelted && r.modelId == ModelId.mkRelic "PAPER_PHROG"
              | none   => false
            let afterPhrog := if hasPaperPhrog then Dec.ofScaled 175 2 else baseMul
            let crueltyOwner : Option (CreatureId × Int) :=
              match dealer with
              | none => none
              | some d =>
                  match d.getPower (ModelId.mkPower "CRUELTY_POWER") with
                  | some p => some (d.id, p.amount)
                  | none =>
                      match (d.petOwnerId.bind cs.findPlayer).bind (fun p => cs.findCreature p.creatureId) with
                      | some ownerC => (ownerC.getPower (ModelId.mkPower "CRUELTY_POWER")).map fun p => (ownerC.id, p.amount)
                      | none => none
            let afterCruelty := match crueltyOwner with
              | some (cid, amt) => if t.id != cid then afterPhrog.add (Dec.ofScaled amt 2) else afterPhrog
              | none => afterPhrog
            if t.hasPower (ModelId.mkPower "DEBILITATE_POWER") then
              afterCruelty.add (afterCruelty.sub Dec.one)
            else afterCruelty
          else Dec.one
      | _, _ => Dec.one
    afterSideTurnEnd := fun ctx _ side _ =>
      if side == .enemy then
        match ctx.ref with
        | .power oid instId _ => [.tickDownDuration oid instId]
        | _ => []
      else [] }

def shrinkBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx _ _ props dealer _ =>
      if props.isPoweredAttack && dealer.any (fun d => ctx.ownerId == some d.id) then
        Dec.ofScaled 7 1
      else Dec.one
    afterSideTurnEnd := fun ctx _ _ participants =>
      if ctx.amount > 0 then decrementAtOwnerTurnEnd ctx participants else [] }

def weakBehavior (cs : CombatState) : HookBehavior :=
  { HookBehavior.neutral with
    modifyDamageMultiplicative := fun ctx target _ props dealer _ =>
      match dealer, ctx.ownerId with
      | some d, some oid =>
          if d.id == oid && props.isPoweredAttack then
            let hasPaperKrane :=
              ((target.bind (·.playerId)).bind cs.findPlayer).any fun p =>
                p.relics.any fun r => !r.isMelted && r.modelId == ModelId.mkRelic "PAPER_KRANE"
            let baseMul := if hasPaperKrane then Dec.ofScaled 60 2 else Dec.ofScaled 75 2
            if d.hasPower (ModelId.mkPower "DEBILITATE_POWER") then
              baseMul.sub (Dec.one.sub baseMul)
            else baseMul
          else Dec.one
      | _, _ => Dec.one
    afterSideTurnEnd := fun ctx _ side _ =>
      if side == .enemy then
        match ctx.ref with
        | .power oid instId _ => [.tickDownDuration oid instId]
        | _ => []
      else [] }

def frailBehavior : HookBehavior :=
  { HookBehavior.neutral with
    modifyBlockMultiplicative := fun ctx target _ props _ _ =>
      match ctx.ownerId with
      | some oid =>
          if target.id == oid && props.isPoweredCardOrMonsterMoveBlock then Dec.ofScaled 75 2 else Dec.one
      | none => Dec.one
    afterSideTurnEnd := fun ctx _ side _ =>
      if side == .enemy then
        match ctx.ref with
        | .power oid instId _ => [.tickDownDuration oid instId]
        | _ => []
      else [] }

def intangibleBehavior : HookBehavior :=
  { HookBehavior.neutral with
    modifyDamageCap := fun ctx target _ _ _ =>
      match target, ctx.ownerId with
      | some t, some oid => if t.id == oid then Dec.one else Dec.maxDecimal
      | _, _ => Dec.maxDecimal
    modifyHpLostAfterOsty := fun ctx _ target amt _ _ _ =>
      match ctx.ownerId with
      | some oid => if target.id == oid && Dec.one ≤ amt then Dec.one else amt
      | none => amt
    afterSideTurnEnd := fun ctx _ side _ =>
      if side == .enemy then
        match ctx.ref with
        | .power oid instId _ => [.decrementPower oid instId]
        | _ => []
      else [] }

def bufferBehavior : HookBehavior :=
  { modifyHpLostAfterOstyLate := fun ctx target amount _ _ source =>
      if ctx.ownerId == some target.id && !source.any (·.modelId == ModelId.mkCard "BRIGHTEST_FLAME")
      then Dec.zero else amount
  , afterModifyingHpLostAfterOsty := fun ctx =>
      match ctx.ref with
      | .power owner id _ => some (owner, id)
      | _ => none }

def artifactBehavior : HookBehavior :=
  { HookBehavior.neutral with
    tryModifyPowerAmountReceived := fun ctx pow target amt _ =>
      match ctx.ownerId with
      | some oid =>
          if target.id == oid &&
             pow.getTypeForAmount amt.truncate == .debuff &&
             pow.isVisible &&
             ctx.amount > 0 then
            (true, Dec.zero)
          else (false, amt)
      | none => (false, amt)
    afterModifyingPowerAmountReceived := fun ctx _ =>
      match ctx.ref with
      | .power oid instId _ => some (.decrementPower oid instId)
      | _ => none }

def barricadeBehavior : HookBehavior :=
  { HookBehavior.neutral with
    shouldClearBlock := fun ctx c =>
      match ctx.ownerId with
      | some oid => c.id != oid
      | none => true }

private def burrowedBehavior : HookBehavior :=
  { barricadeBehavior with
    afterBlockBroken := fun ctx target _ =>
      match ctx.ref with
      | .power owner id _ =>
          if target.id == owner && target.monster.any (·.modelId == ModelId.mkMonster "TUNNELER") then
            some (.stunAndRemovePower "BITE_MOVE" id)
          else none
      | _ => none }

/-- `SandpitPower.AfterSideTurnStartLate` ticks each live instance on enemy turns only. -/
def sandpitBehavior : HookBehavior :=
  { afterSideTurnStartLate := fun ctx _ side _ =>
      match side, ctx.ref with
      | .enemy, .power owner id _ => [.modifyPowerAmount owner id (-1)]
      | _, _ => [] }

private def blurBehavior : HookBehavior :=
  { barricadeBehavior with
    afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner id _ =>
          if participants.contains owner then [.modifyPowerAmount owner id (-1)] else []
      | _ => [] }

def poisonBehavior : HookBehavior :=
  { HookBehavior.neutral with
    afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power oid instId _ =>
          if participants.contains oid && ctx.amount > 0 then
            [.triggerPoison oid instId]
          else []
      | _ => [] }

private def noxiousFumesBehavior : HookBehavior :=
  { afterSideTurnStart := fun ctx cs _ participants =>
      match ctx.ownerId with
      | some owner => if participants.contains owner then poisonEnemyEffects cs owner ctx.amount else []
      | none => [] }

private def poisonPoweredHitBehavior (expiresOnOppositeSide : Bool) : HookBehavior :=
  { afterDamageGiven := fun ctx _ result dealer _ => do
      let owner ← ctx.ownerId
      if dealer == some owner && result.props.isPoweredAttack && result.unblockedDamage > 0 then
        some (.applyDebuff (ModelId.mkPower "POISON_POWER") (Dec.ofInt ctx.amount) owner)
      else none
    afterSideTurnEnd := fun ctx cs side _ =>
      if !expiresOnOppositeSide then []
      else match ctx.ref with
        | .power owner instId _ =>
            if (cs.findCreature owner).any (·.side != side) then [.removePower owner instId] else []
        | _ => [] }

def doomBehavior : HookBehavior :=
  { HookBehavior.neutral with
    beforeSideTurnEnd := fun _ _ side _ =>
      if side == .enemy then [.doomKillSide .enemy] else [] }

def thornsBehavior : HookBehavior :=
  { HookBehavior.neutral with
    beforeDamageReceived := fun ctx _ target _ props dealer =>
      match ctx.ownerId, dealer with
      | some oid, some d =>
          if target.id == oid && props.isPoweredAttack && ctx.amount > 0 then
            [.dealDamage (some oid) d.id (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else []
      | _, _ => [] }

def platingBehavior : HookBehavior :=
  { HookBehavior.neutral with
    beforeSideTurnEndEarly := fun ctx _ _ participants =>
      match ctx.ownerId with
      | some oid =>
          if participants.contains oid && ctx.amount > 0 then
            [.gainBlock oid (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | none => []
    afterSideTurnStart := fun ctx cs _ participants =>
      match ctx.ref with
      | .power oid instId _ =>
          if !participants.contains oid then []
          else
            match cs.findCreature oid with
            | none => []
            | some owner =>
                let skipPlayerTurn1 :=
                  match (owner.playerId.bind cs.findPlayer).bind (·.combatState) with
                  | some pcs => pcs.turnNumber == 1
                  | none     => false
                let skipEnemyRound1 := owner.side == .enemy && cs.roundNumber == 1
                if skipPlayerTurn1 || skipEnemyRound1 then []
                else
                  let decr : Int :=
                    if owner.side == .enemy then -(max 1 cs.players.length : Int) else -1
                  [.modifyPowerAmount oid instId decr]
      | _ => [] }

def ritualBehavior : HookBehavior :=
  { HookBehavior.neutral with
    afterSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ref with
      | .power oid instId _ =>
          if !participants.contains oid then []
          else
            let skipped :=
              (cs.findCreature oid |>.bind (·.powers.find? (·.instanceId == instId))).map
                (·.skipNextDurationTick) |>.getD false
            if skipped then [.clearSkipDurationTick oid instId]
            else if ctx.amount > 0 then
              [.applyPowerById oid (ModelId.mkPower "STRENGTH_POWER") ctx.amount .buff true]
            else []
      | _ => [] }

private def focusBehavior : HookBehavior :=
  { modifyOrbValue := fun ctx p _ value =>
      if ctx.ownerId == some p.creatureId then focusOrbValue ctx.amount value else value }

private def noEnergyGainBehavior : HookBehavior :=
  { modifyEnergyGain := fun ctx p amount => if ctx.ownerId == some p.creatureId then Dec.zero else amount
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power oid instId _ => if participants.contains oid then [.removePower oid instId] else []
      | _ => [] }

private def noDrawBehavior : HookBehavior :=
  { shouldDraw := fun ctx p fromHandDraw => fromHandDraw || ctx.ownerId != some p.creatureId
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power oid instId _ => if participants.contains oid then [.removePower oid instId] else []
      | _ => [] }

private def confusedBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx cs card _ =>
      if card.energyCost.canonical ≥ 0 &&
          (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then
        [.randomizeDrawnCardCost card.ownerId card.instanceId]
      else [] }

def reattachBehavior : HookBehavior :=
  { shouldAllowHitting := fun ctx c =>
      !(ctx.ownerId == some c.id && ctx.internalData.getBoolD InternalKey.reattachReviving false)
  , shouldCreatureBeRemovedFromCombatAfterDeath := fun ctx c => ctx.ownerId != some c.id
  , shouldPowerBeRemovedOnDeath := fun _ _ => false
  , shouldOwnerDeathTriggerFatal := fun ctx cs =>
      cs.enemies.all fun e => ctx.ownerId == some e.id || !e.hasPower (ModelId.mkPower "REATTACH_POWER") || e.isDead
  , afterDeath := fun ctx cs dead wasRemovalPrevented _ =>
      match ctx.ref with
      | .power owner instId _ =>
          if !wasRemovalPrevented && owner == dead.id then
            let allOthersDead := cs.enemies.all fun e =>
              e.id == owner || !e.hasPower (ModelId.mkPower "REATTACH_POWER") || e.isDead
            if !allOthersDead || !dead.isDead then
              [.updatePowerData owner instId [(InternalKey.reattachReviving, some (.bool true))]] ++
                (if dead.monster.any (fun m => m.modelId.entry.startsWith "DECIMILLIPEDE_SEGMENT_") then
                  [.setMonsterMove owner "DEAD_MOVE" none]
                 else [])
            else []
          else []
      | _ => [] }

def corePowerEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("STRENGTH_POWER", fun _ => strengthBehavior)
  , ("DEXTERITY_POWER", dexterityBehavior)
  , ("VULNERABLE_POWER", vulnerableBehavior)
  , ("WEAK_POWER", weakBehavior)
  , ("SHRINK_POWER", fun _ => shrinkBehavior)
  , ("FRAIL_POWER", fun _ => frailBehavior)
  , ("INTANGIBLE_POWER", fun _ => intangibleBehavior)
  , ("ARTIFACT_POWER", fun _ => artifactBehavior)
  , ("BUFFER_POWER", fun _ => bufferBehavior)
  , ("BARRICADE_POWER", fun _ => barricadeBehavior)
  , ("BURROWED_POWER", fun _ => burrowedBehavior)
  , ("SANDPIT_POWER", fun _ => sandpitBehavior)
  , ("BLUR_POWER", fun _ => blurBehavior)
  , ("POISON_POWER", fun _ => poisonBehavior)
  , ("NOXIOUS_FUMES_POWER", fun _ => noxiousFumesBehavior)
  , ("ENVENOM_POWER", fun _ => poisonPoweredHitBehavior false)
  , ("CONCOCT_POWER", fun _ => poisonPoweredHitBehavior true)
  , ("DOOM_POWER", fun _ => doomBehavior)
  , ("THORNS_POWER", fun _ => thornsBehavior)
  , ("PLATING_POWER", fun _ => platingBehavior)
  , ("RITUAL_POWER", fun _ => ritualBehavior)
  , ("ACCURACY_POWER", fun _ => accuracyBehavior)
  , ("FOCUS_POWER", fun _ => focusBehavior)
  , ("MINION_POWER", fun _ =>
      { shouldPowerBeRemovedOnDeath := fun _ _ => false
      , shouldOwnerDeathTriggerFatal := fun _ _ => false })
  , ("REATTACH_POWER", fun _ => reattachBehavior)
  , ("NO_ENERGY_GAIN_POWER", fun _ => noEnergyGainBehavior)
  , ("NO_DRAW_POWER", fun _ => noDrawBehavior)
  , ("CONFUSED_POWER", fun _ => confusedBehavior)
  ]

end Sts2Model.Content
