/-
  Combat-triggered and monster/card-sourced Power behaviors.
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/*.cs`
-/
import Sts2Model.Content.Powers.Core
import Sts2Model.Catalog.TemporaryPowers

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

def matchesAttackSource (ctx : ListenerCtx) (source : Option CardInstance) : Bool :=
  source.all fun card => (ctx.internalData.getOptOptNat InternalKey.boundAttackSource).all (· == some card.instanceId)

private def vigorBehavior : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props dealer source _ =>
      if props.isPoweredAttack && dealer.any (fun c => ctx.ownerId == some c.id) &&
          matchesAttackSource ctx source then Dec.ofInt ctx.amount else Dec.zero }

private def gigantificationBehavior (cs : CombatState) : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx _ _ props _ source =>
      if props.isPoweredAttack && source.any (fun card =>
          (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) &&
            matchesAttackSource ctx source) then Dec.ofNat 3 else Dec.one }

private def skittishBehavior : HookBehavior :=
  { afterAttack := fun ctx _ attack =>
      match ctx.ref with
      | .power owner id _ =>
          if !ctx.internalData.getBoolD InternalKey.skittishTriggered false &&
              attack.props.move && attack.source.isSome && attack.firstUnblocked owner then
            [ .run (.updatePowerData owner id [(InternalKey.skittishTriggered, some (.bool true))])
            , .run (.gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered) ]
          else []
      | _ => []
    afterSideTurnEnd := fun ctx cs side _ =>
      match ctx.ref with
      | .power owner id _ =>
          if ctx.internalData.getBoolD InternalKey.skittishTriggered false &&
              (cs.findCreature owner).any (·.side != side) then
            [.updatePowerData owner id [(InternalKey.skittishTriggered, none)]]
          else []
      | _ => [] }

private def attackPowerTriggers (ctx : ListenerCtx) (cs : CombatState) (attack : AttackResolution) : Bool :=
  ctx.ownerId == some attack.attacker && attack.props.isPoweredAttack &&
    attack.targetSide.any (fun side => (cs.findCreature attack.attacker).any (·.side != side))

private def suckBehavior : HookBehavior :=
  { afterAttack := fun ctx cs attack =>
      if !attackPowerTriggers ctx cs attack then []
      else
        let groups := attack.receiptGroups.map fun group =>
          let bodies := group.filterMap fun hit => do
            let pet ← cs.findCreature hit.receiverId
            let pid ← pet.petOwnerId
            let player ← cs.findPlayer pid
            pure player.creatureId
          if bodies.isEmpty then group else group.filter fun hit => !bodies.contains hit.receiverId
        let hits := groups.countP (·.any (·.unblockedDamage > 0))
        .replaceReceiptGroups groups :: (if hits == 0 then [] else
          [.run (.applyPowerById attack.attacker (ModelId.mkPower "STRENGTH_POWER") (ctx.amount * Int.ofNat hits) .buff true)]) }

private def painfulStabsBehavior : HookBehavior :=
  { shouldPowerBeRemovedOnDeath := fun _ _ => false
    afterAttack := fun ctx cs attack =>
      if !attackPowerTriggers ctx cs attack then []
      else
        let counts := attack.receiptGroups.foldl (fun totals group =>
          group.foldl (fun (acc : List (PlayerId × Nat)) hit =>
            match (cs.findCreature hit.receiverId).bind (·.playerId) with
            | none => acc
            | some pid =>
                let n := if hit.unblockedDamage > 0 then 1 else 0
                match acc.findIdx? (·.1 == pid) with
                | some i => acc.modify i (fun (pid, total) => (pid, total + n))
                | none => acc ++ [(pid, n)]) totals) []
        counts.filterMap fun (pid, hits) =>
          let count := ctx.amount.toNat * hits
          if count == 0 then none else some (.generate pid "WOUND" count .discard) }

private def conquerorBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props _ source =>
      if props.isPoweredAttack && target.any (fun t => ctx.ownerId == some t.id) &&
          source.any (fun c => c.modelId == ModelId.mkCard "SOVEREIGN_BLADE") then Dec.ofInt 2
      else Dec.one
  , afterSideTurnEnd := fun ctx _ _ participants => decrementAtOwnerTurnEnd ctx participants }

private def doubleDamageBehavior (cs : CombatState) : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx _ _ props dealer source =>
      if !props.isPoweredAttack || source.isNone then Dec.one
      else match ctx.ownerId, dealer with
        | some owner, some attacker =>
            if attacker.id == owner then Dec.ofNat 2
            else
              let pcs := (cs.findCreature owner).bind (·.playerId.bind cs.findPlayer) |>.bind (·.combatState)
              if pcs.any (·.petIds.contains attacker.id) then Dec.ofNat 2 else Dec.one
        | _, _ => Dec.one
  , afterSideTurnEnd := fun ctx _ _ participants => decrementAtOwnerTurnEnd ctx participants }

private def shadowStepBehavior : HookBehavior :=
  { afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner then
            [.applyPowerById owner (ModelId.mkPower "DOUBLE_DAMAGE_POWER") ctx.amount .buff false (some owner),
              .removePower owner iid]
          else []
      | _ => [] }

private def slipperyBehavior : HookBehavior :=
  { modifyHpLostAfterOsty := fun ctx _ target amount _ _ _ =>
      if ctx.ownerId == some target.id then Dec.min amount Dec.one else amount
  , afterDamageReceived := fun ctx _ result _ _ =>
      match ctx.ref with
      | .power owner instId _ =>
          if owner == result.receiverId && result.unblockedDamage > 0 then [.decrementPower instId]
          else []
      | _ => [] }

def machineLearningBehavior : HookBehavior :=
  { modifyHandDraw := addPowerAmountForOwner }

def sentryModeBehavior : HookBehavior :=
  { beforeHandDraw := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.generate "SWEEPING_GAZE" ctx.amount.toNat]
      else [] }

private def drawCardsNextTurnBehavior : HookBehavior :=
  { modifyHandDraw := fun ctx player count =>
      if ctx.amountOnTurnStart == 0 then count else addPowerAmountForOwner ctx player count
    afterModifyingHandDraw := fun ctx _ =>
      match ctx.ref with
      | .power owner instanceId _ => [.removePower owner instanceId]
      | _ => [] }

private def clarityBehavior : HookBehavior :=
  { modifyHandDraw := fun ctx player count =>
      if ctx.ownerId == some player.creatureId then count.add Dec.one else count
    afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner instanceId _ =>
          if participants.contains owner then [.modifyPowerAmount owner instanceId (-1)] else []
      | _ => [] }

private def summonNextTurnBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player => pure <|
      match ctx.ref with
      | .power owner instanceId _ =>
          if owner == player.creatureId && ctx.amountOnTurnStart != 0 then
            [.summonOsty player.playerId (Dec.ofInt ctx.amount), .removePower owner instanceId]
          else []
      | _ => [] }

private def hibernateBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player => pure <|
      match ctx.ref with
      | .power owner instanceId _ =>
          if owner == player.creatureId then [.modifyPowerAmount owner instanceId (-1)] else []
      | _ => [] }

def loopBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player => pure <|
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.activateFirstOrbPassives player.playerId ctx.amount.toNat]
      else [] }

private def keepHandBehavior : HookBehavior :=
  { shouldFlush := fun ctx player => ctx.ownerId != some player.creatureId }

private def retainHandBehavior : HookBehavior :=
  { keepHandBehavior with
    afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner then [.modifyPowerAmount owner iid (-1)] else []
      | _ => [] }

private def blockNextTurnBehavior : HookBehavior :=
  { afterBlockCleared := fun ctx _ creature =>
      match ctx.ref with
      | .power owner iid _ =>
          if owner == creature.id then
            [.gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered, .removePower owner iid]
          else []
      | _ => [] }

def demesneBehavior : HookBehavior :=
  { modifyHandDraw := addPowerAmountForOwner
  , modifyMaxEnergy := addPowerAmountForOwner }

def pyreBehavior : HookBehavior :=
  { modifyMaxEnergy := addPowerAmountForOwner }

def spinnerBehavior : HookBehavior :=
  { afterEnergyReset := fun ctx player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.channelOrb player.playerId .glass ctx.amount.toNat]
      else [] }

private def afterOwnerEnergyReset
    (effects : CreatureId → PowerInstanceId → Nat → PlayerId → List HookEffect) : HookBehavior :=
  { afterEnergyReset := fun ctx player =>
      match ctx.ref with
      | .power owner instanceId _ =>
          if owner == player.creatureId then effects owner instanceId ctx.amount.toNat player.playerId else []
      | _ => [] }

private def blackHoleBehavior : HookBehavior :=
  { afterStarsGainedDamage := fun ctx player amount =>
      if amount > 0 && ctx.ownerId == some player.creatureId then
        some (player.creatureId, Dec.ofInt ctx.amount)
      else none
  , afterCardPlayed := fun ctx cs card play =>
      match ctx.ownerId with
      | some owner =>
          if play.starsSpent > 0 && play.playIndex + 1 == play.playCount &&
              (cs.findPlayer card.ownerId).any (·.creatureId == owner) then
            [.damageEnemies owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else []
      | none => [] }

private def limitedReplayPower (qualifies : CardInstance → Bool) (expires : Bool := true) : HookBehavior :=
  { modifyCardPlayCount := fun ctx cs card _ _ count =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) && qualifies card then
        count + 1 else count
    afterModifyingCardPlayCount := fun ctx _ =>
      match ctx.ref with
      | .power owner iid _ => [.modifyPowerAmount owner iid (-1)]
      | _ => []
    afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if expires && participants.contains owner then [.removePower owner iid] else []
      | _ => [] }

private def echoFormBehavior : HookBehavior :=
  { modifyCardPlayCount := fun ctx cs card _ _ count =>
      if !(cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then count
      else
        let started := cs.history.countP fun
          | .cardPlayStarted turn play _ =>
              play.playerId == card.ownerId && play.playIndex == 0 && cs.matchesTurnStamp turn
          | _ => false
        if started < ctx.amount.toNat then count + 1 else count }

private def tagTeamReplayBehavior : HookBehavior :=
  { modifyCardPlayCount := fun ctx cs card targetType play count =>
      match ctx.ref with
      | .power owner iid _ =>
          if card.cardType != .attack ||
              (targetType != .allEnemies && (targetType != .anyEnemy || play.targetId != some owner)) then count
          else
            let power := (cs.findCreature owner).bind fun c => c.powers.find? (·.instanceId == iid)
            let applier := power.bind (·.applierId)
            if (cs.findPlayer card.ownerId).any (fun p => applier == some p.creatureId) then count
            else count + ctx.amount
      | _ => count
    afterModifyingCardPlayCount := fun ctx _ =>
      match ctx.ref with
      | .power owner iid _ => [.removePower owner iid]
      | _ => [] }

private def afterimageBehavior : HookBehavior :=
  { captureBeforeCardPlayed := fun ctx cs card =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then some ctx.amount else none
  , afterCardPlayed := fun ctx _ _ play =>
      match ctx.ref with
      | .power owner id _ =>
          match play.capturedPowerAmounts.find? (·.1 == id) with
          | some (_, amount) => if amount > 0 then [.gainBlock owner (Dec.ofInt amount) BlockProps.nonCardUnpowered] else []
          | none => []
      | _ => [] }

private def enrageBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx _ card _ =>
      match ctx.ownerId with
      | some owner =>
          if card.cardType == .skill then
            [.applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") ctx.amount .buff true]
          else []
      | none => [] }

private def masterPlannerBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx cs card _ =>
      if card.cardType == .skill && !card.hasKeyword .sly &&
          (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then
        [.addCardKeyword card.ownerId card.instanceId .sly]
      else [] }

private def sneakyBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx cs card _ =>
      match ctx.ownerId, cs.findPlayer card.ownerId with
      | some owner, some player =>
          if player.creatureId != owner && card.cardType == .attack then
            [.gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | _, _ => [] }

private def reboundBehavior : HookBehavior :=
  { modifyCardPlayResultLocation := fun ctx player _ play =>
      if ctx.ownerId == some player.creatureId && play.resultPile == .discard then (.draw, .top)
      else (play.resultPile, play.resultPosition)
  , afterModifyingCardPlayResultLocation := fun ctx =>
      match ctx.ref with
      | .power owner instId _ => [.modifyPowerAmount owner instId (-1)]
      | _ => []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner instId _ => if participants.contains owner then [.removePower owner instId] else []
      | _ => [] }

private def corruptionBehavior (cs : CombatState) : HookBehavior :=
  { modifyEnergyCostInCombatLate := fun ctx card amount =>
      if card.cardType == .skill && (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId)
      then Dec.zero else amount
  , modifyCardPlayResultLocation := fun ctx player card play =>
      if ctx.ownerId == some player.creatureId && card.cardType == .skill then (.exhaust, play.resultPosition)
      else (play.resultPile, play.resultPosition) }

private def arsenalBehavior : HookBehavior :=
  { afterCardGenerated := fun ctx _ creator =>
      match creator with
      | some p =>
          if ctx.ownerId == some p.creatureId then
            [.applyPowerById p.creatureId (ModelId.mkPower "STRENGTH_POWER") ctx.amount .buff true]
          else []
      | none => [] }

private def pillarOfCreationBehavior : HookBehavior :=
  { afterCardGenerated := fun ctx _ creator =>
      match creator with
      | some p =>
          if ctx.ownerId == some p.creatureId then
            [.gainBlock p.creatureId (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | none => [] }

private def statusGenerationDamageBehavior : HookBehavior :=
  { afterCardGenerated := fun ctx card creator =>
      match creator with
      | some p =>
          if card.cardType == .status && ctx.ownerId == some p.creatureId then
            [.damageEnemies p.creatureId (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else []
      | none => [] }

private def sadnessGenerationBlockBehavior : HookBehavior :=
  { afterCardGenerated := fun ctx card creator =>
      match creator with
      | some p =>
          if card.modelId == ModelId.mkCard "SADNESS" && ctx.ownerId == some p.creatureId then
            [.gainBlock p.creatureId (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | none => [] }

private def thunderBehavior : HookBehavior :=
  { afterOrbEvokedDamage := fun ctx cs player orb targets =>
      if ctx.ownerId == some player.creatureId && orb.kind == .lightning then
        let alive := targets.filter fun id => (cs.findCreature id).any Creature.isAlive
        if alive.isEmpty then none else some (player.creatureId, alive, Dec.ofInt ctx.amount)
      else none }

private def feelNoPainBehavior : HookBehavior :=
  { afterCardExhausted := fun ctx cs card _ =>
      match cs.findPlayer card.ownerId with
      | some p =>
          if ctx.ownerId == some p.creatureId then
            [.gainBlock p.creatureId (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | none => [] }

/-- The Ethereal flag records why the card was exhausted, not its keywords. -/
private def darkEmbraceBehavior : HookBehavior :=
  { afterCardExhaustedPile := fun ctx cs card causedByEthereal =>
      match ctx.ref, cs.findPlayer card.ownerId with
      | .power owner instId _, some player =>
          if owner != player.creatureId then []
          else if causedByEthereal then
            let nextCount := ctx.internalData.getNatD InternalKey.darkEmbraceEtherealCount 0 + 1
            [.run (.updatePowerData owner instId [(InternalKey.darkEmbraceEtherealCount, some (.nat nextCount))])]
          else [.draw player.playerId ctx.amount.toNat]
      | _, _ => []
    afterSideTurnEndPile := fun ctx cs _ participants =>
      match ctx.ref with
      | .power owner instId _ =>
          let count := ctx.internalData.getNatD InternalKey.darkEmbraceEtherealCount 0
          if !participants.contains owner || count == 0 then []
          else match (cs.findCreature owner).filter Creature.isAlive |>.bind (·.playerId) with
               | none => []
               | some pid =>
                   [.draw pid (ctx.amount.toNat * count),
                    .run (.updatePowerData owner instId [(InternalKey.darkEmbraceEtherealCount, none)])]
      | _ => [] }

private def speedsterBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx cs card fromHandDraw =>
      if fromHandDraw then [] else
        match (cs.findPlayer card.ownerId).bind (fun p => cs.findCreature p.creatureId) with
        | some owner =>
            if ctx.ownerId == some owner.id && cs.currentSide == owner.side then
              [.damageEnemies owner.id (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
            else []
        | none => [] }

private def corrosiveWaveBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx cs card _ =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) then
            poisonEnemyEffects cs owner ctx.amount
          else []
      | none => []
    afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner instId _ => if participants.contains owner then [.removePower owner instId] else []
      | _ => [] }

private def automationBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx cs card _ =>
      match ctx.ref, cs.findPlayer card.ownerId with
      | .power owner iid _, some player =>
          if player.creatureId != owner then []
          else
            let left := (ctx.internalData.getNat? InternalKey.drawsUntilTrigger).getD 10 - 1
            if left == 0 then
              [.updatePowerData owner iid [(InternalKey.drawsUntilTrigger, some (.nat 0))],
               .gainEnergy player.playerId ctx.amount.toNat,
               .updatePowerData owner iid [(InternalKey.drawsUntilTrigger, none)]]
            else [.updatePowerData owner iid [(InternalKey.drawsUntilTrigger, some (.nat left))]]
      | _, _ => [] }

private def cacophonyBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx _ _ _ =>
      match ctx.ref with
      | .power owner iid _ =>
          let left := (ctx.internalData.getNat? InternalKey.drawsUntilTrigger).getD 33 - 1
          if left == 0 then
            [.updatePowerData owner iid [(InternalKey.drawsUntilTrigger, none)],
             .damageRandomEnemy (some owner) (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else [.updatePowerData owner iid [(InternalKey.drawsUntilTrigger, some (.nat left))]]
      | _ => [] }

private def panacheBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx cs card _ =>
      match ctx.ref, cs.findPlayer card.ownerId with
      | .power owner iid _, some player =>
          if player.creatureId != owner then []
          else match ctx.internalData.getNat? InternalKey.playsUntilTrigger with
            | none => [.updatePowerData owner iid [(InternalKey.playsUntilTrigger, some (.nat 5))]]
            | some n =>
                let remaining := n - 1
                if remaining == 0 then
                  [.updatePowerData owner iid [(InternalKey.playsUntilTrigger, some (.nat 0))],
                   .damageEnemies owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered,
                   .updatePowerData owner iid [(InternalKey.playsUntilTrigger, some (.nat 5))]]
                else [.updatePowerData owner iid [(InternalKey.playsUntilTrigger, some (.nat remaining))]]
      | _, _ => []
    afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if (ctx.internalData.getNat? InternalKey.playsUntilTrigger).isSome && participants.contains owner then
            [.updatePowerData owner iid [(InternalKey.playsUntilTrigger, some (.nat 5))]]
          else []
      | _ => [] }

private def witheringPresenceBehavior : HookBehavior :=
  { afterCardPlayedPile := fun ctx cs card _ =>
      match ctx.ref, cs.findPlayer card.ownerId, ctx.internalData.getNat? InternalKey.playsUntilTrigger with
      | .power owner id _, some player, some left =>
          if ctx.targetId != some player.creatureId then []
          else if left ≤ 1 then
            [.run (.updatePowerData owner id [(InternalKey.playsUntilTrigger, some (.nat 0))]),
             .generateInHand player.playerId "WITHER",
             .run (.updatePowerData owner id [(InternalKey.playsUntilTrigger, some (.nat 6))])]
          else [.run (.updatePowerData owner id [(InternalKey.playsUntilTrigger, some (.nat (left - 1)))])]
      | _, _, _ => [] }

private def crimsonMantleBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player => pure <|
      if ctx.ownerId != some player.creatureId then []
      else
        let selfDmg := ctx.internalData.getNatD InternalKey.crimsonMantleSelfDamage 0
        [ .dealDamage (some player.creatureId) player.creatureId (Dec.ofNat selfDmg) DamageProps.nonCardHpLoss
        , .gainBlock player.creatureId (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered ] }

private def infernoBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player => pure <|
      if ctx.ownerId != some player.creatureId then []
      else
        let selfDmg := ctx.internalData.getNatD InternalKey.infernoSelfDamage 0
        [.dealDamage (some player.creatureId) player.creatureId (Dec.ofNat selfDmg) DamageProps.nonCardHpLoss]
  , afterDamageReceived := fun ctx cs result _ _ =>
      if ctx.ownerId != some result.receiverId || result.unblockedDamage == 0 then []
      else if (cs.findCreature result.receiverId).any (·.side == cs.currentSide) then
        [.damageEnemies result.receiverId (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
      else [] }

private def theBombBehavior : HookBehavior :=
  { beforeSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if !participants.contains owner then []
          else if ctx.amount > 1 then [.modifyPowerAmount owner iid (-1)]
          else
            let dmg := ctx.internalData.getIntD InternalKey.theBombDamage 40
            [.damageEnemies owner (Dec.ofInt dmg) DamageProps.nonCardUnpowered, .removePower owner iid]
      | _ => [] }

private def toricToughnessBehavior : HookBehavior :=
  { afterBlockCleared := fun ctx _ creature =>
      match ctx.ref with
      | .power owner iid _ =>
          if owner == creature.id then
            let blk := ctx.internalData.getIntD InternalKey.toricToughnessBlock 0
            [.gainBlock owner (Dec.ofInt blk) BlockProps.nonCardUnpowered, .modifyPowerAmount owner iid (-1)]
          else []
      | _ => [] }

private def monologueBehavior : HookBehavior :=
  { captureBeforeCardPlayed := fun ctx cs card =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then
        some (ctx.internalData.getIntD InternalKey.monologueStrengthPerCard 1)
      else none
  , afterCardPlayed := fun ctx cs card play =>
      match ctx.ref with
      | .power owner iid _ =>
          if !(cs.findPlayer card.ownerId).any (fun p => p.creatureId == owner) then []
          else match play.capturedPowerAmounts.find? (·.1 == iid) with
            | none => []
            | some (_, val) =>
                let perCard := ctx.internalData.getIntD InternalKey.monologueStrengthPerCard 1
                let totalApplied := ctx.internalData.getIntD InternalKey.monologueStrengthApplied 0 + perCard
                [ .applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") val .buff true (some owner)
                , .updatePowerData owner iid [(InternalKey.monologueStrengthApplied, some (.int totalApplied))] ]
      | _ => []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if !participants.contains owner then []
          else
            let applied := ctx.internalData.getIntD InternalKey.monologueStrengthApplied 0
            [.removePower owner iid] ++ (if applied == 0 then [] else
              [.applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") (-applied) .buff true (some owner)])
      | _ => [] }

private def voidFormApplies (cs : CombatState) (ctx : ListenerCtx) (card : CardInstance) : Bool :=
  ctx.amount > 0 &&
  (ctx.internalData.getNatD InternalKey.voidFormCardsPlayed 0 < ctx.amount.toNat) &&
  (cs.findPlayer card.ownerId).any fun p =>
    ctx.ownerId == some p.creatureId && p.combatState.any fun pcs =>
      pcs.piles.hand.any (·.instanceId == card.instanceId) ||
        pcs.piles.play.any (·.instanceId == card.instanceId)

private def voidFormBehavior (cs : CombatState) : HookBehavior :=
  { initPowerData := fun _ _ d => d.set InternalKey.voidFormCardsPlayed (.nat 999999999)
  , onModifyPowerData := fun p _ => p.internalData.set InternalKey.voidFormCardsPlayed (.nat 999999999)
  , modifyEnergyCostInCombatLate := fun ctx card amount =>
      if voidFormApplies cs ctx card then Dec.zero else amount
  , modifyStarCost := fun ctx card amount =>
      if voidFormApplies cs ctx card then Dec.zero else amount
  , afterCardPlayed := fun ctx state card play =>
      match ctx.ref with
      | .power owner iid _ =>
          if (state.findPlayer card.ownerId).any (fun p => p.creatureId == owner) &&
              !play.isAutoPlay && play.playIndex + 1 == play.playCount then
            let n := ctx.internalData.getNatD InternalKey.voidFormCardsPlayed 0 + 1
            [.updatePowerData owner iid [(InternalKey.voidFormCardsPlayed, some (.nat n))]]
          else []
      | _ => []
  , beforeSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner then
            [.updatePowerData owner iid [(InternalKey.voidFormCardsPlayed, none)]]
          else []
      | _ => [] }

private def oneForAllBehavior (cs : CombatState) : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props _ cardSource cardPlay =>
      if !props.isPoweredAttack then Dec.zero
      else match cardSource with
        | none => Dec.zero
        | some card =>
            if !(cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then Dec.zero
            else if card.energyCost.costsX then Dec.zero
            else
              let zeroCost := match cardPlay with
                | some play =>
                    if !play.isAutoPlay then play.energySpent == 0
                    else play.energyValue.getD 0 == 0
                | none => card.energyCost.getWithModifiers card.isCanonical CostModifiers.localOnly == 0
              if zeroCost then Dec.ofInt ctx.amount else Dec.zero }

private def imitationLearningBehavior : HookBehavior :=
  { beforeCardPlayed := fun ctx _ card play =>
      match ctx.ref with
      | .power owner iid _ =>
          if card.cardType == .power && play.playIndex == 0 &&
              ctx.internalData.getNat? InternalKey.imitationTargetPlayer == some card.ownerId then
            let ids := ctx.internalData.getNatListD InternalKey.imitationPendingCardIds []
            [.updatePowerData owner iid [(InternalKey.imitationPendingCardIds, some (.natList (ids ++ [card.instanceId])))]]
          else []
      | _ => []
  , afterCardPlayedAutoPlay := fun ctx cs card _ => do
      match ctx.ref with
      | .power owner iid _ =>
          let pending := ctx.internalData.getNatListD InternalKey.imitationPendingCardIds []
          if !pending.contains card.instanceId then return .none
          else match (cs.findCreature owner).bind (·.playerId) with
            | none => return .none
            | some ownerPid => return .cloneForOwner owner iid ownerPid card InternalKey.imitationPendingCardIds
      | _ => return .none }

private def mayhemBehavior : HookBehavior :=
  { afterAutoPrePlay := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.autoPlayDrawTop player.playerId ctx.amount.toNat]
      else [] }

private def stampedeBehavior : HookBehavior :=
  { afterAutoPostPlay := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.autoPlayRandomHandAttack player.playerId ctx.amount.toNat]
      else [] }

private def simpletonBehavior : HookBehavior :=
  { afterAutoPostPlay := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.autoPlayLowestCostHand player.playerId ctx.amount.toNat]
      else [] }

private def curiousBehavior (cs : CombatState) : HookBehavior :=
  { modifyEnergyCostInCombat := fun ctx card amount =>
      if (cs.findPlayer card.ownerId).map (·.creatureId) == ctx.ownerId &&
          card.cardType == .power && Dec.zero < amount then
        Dec.maxZero (Dec.sub amount (Dec.ofInt ctx.amount))
      else amount }

private def improvementBehavior : HookBehavior :=
  { afterCombatEnd := fun ctx cs =>
      match ctx.ownerId.bind fun cid => (cs.findCreature cid).bind (·.playerId) with
      | some pid => if ctx.amount > 0 then [.upgradeRandomDeckCards pid ctx.amount.toNat] else []
      | none => [] }

private def extraTurnBehavior : HookBehavior :=
  { shouldTakeExtraTurn := fun ctx player =>
      ctx.amount > 0 && ctx.ownerId == some player.creatureId
  , afterTakingExtraTurn := fun ctx player =>
      match ctx.ref with
      | .power owner instId _ =>
          if ctx.ownerId == some player.creatureId then [.modifyPowerAmount owner instId (-1)] else []
      | _ => [] }

def territorialBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner _ _ =>
          if participants.contains owner then
            [.applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") ctx.amount .buff true (some owner)]
          else []
      | _ => [] }

def slowBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx _ _ _ =>
      match ctx.ref with
      | .power owner instId _ =>
          let n := ctx.internalData.getNatD InternalKey.slowCardsPlayed 0 + 1
          [.updatePowerData owner instId [(InternalKey.slowCardsPlayed, some (.nat n))]]
      | _ => []
  , modifyDamageMultiplicative := fun ctx target _ props _ _ =>
      if props.isPoweredAttack && target.any (fun t => ctx.ownerId == some t.id) then
        Dec.ofScaled (10 + Int.ofNat (ctx.internalData.getNatD InternalKey.slowCardsPlayed 0)) 1
      else Dec.one
  , afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner instId _ =>
          if participants.contains owner then
            [.updatePowerData owner instId [(InternalKey.slowCardsPlayed, none)]]
          else []
      | _ => [] }

def ringingBehavior : HookBehavior :=
  { initPowerData := fun _ _ d => d.set InternalKey.clearAfflictionOnRemove (.str "RINGING")
  , onPowerAppliedAfflictAll := some { modelId := ModelId.mkAffliction "RINGING" }
  , afterCardEnteredCombat := fun ctx cs card _ =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) && card.affliction.isNone then
        [.afflictCard card.ownerId card.instanceId { modelId := ModelId.mkAffliction "RINGING" }]
      else []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner instId _ =>
          if participants.contains owner then [.removePower owner instId] else []
      | _ => []
  , shouldPlay := fun ctx cs card _ =>
      if !(cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then true
      else if !card.affliction.any (·.modelId == ModelId.mkAffliction "RINGING") then true
      else !cs.history.any fun
        | .cardPlayStarted stamp play _ => cs.matchesTurnStamp stamp && play.playerId == card.ownerId
        | _ => false }

def plowBehavior : HookBehavior :=
  { afterDamageReceived := fun ctx cs result _ _ =>
      match ctx.ref with
      | .power owner instId _ =>
          if owner == result.receiverId && result.unblockedDamage > 0 &&
              (cs.findCreature owner).any (fun c => c.isAlive && Int.ofNat c.currentHp ≤ ctx.amount) then
            let isBeast := (cs.findCreature owner).any (·.modelId == ModelId.mkMonster "CEREMONIAL_BEAST")
            let followUp := if isBeast then some "BEAST_CRY_MOVE" else none
            [.stunAndStripStrength instId followUp] ++
              (if isBeast && cs.isDread then [.applyBuff (ModelId.mkPower "RITUAL_POWER") (Dec.ofNat 2)] else [])
          else []
      | _ => [] }

def infestedBehavior : HookBehavior :=
  { shouldStopCombatFromEnding := fun _ => true
  , afterDeath := fun ctx _ dead wasRemovalPrevented _ =>
      if !wasRemovalPrevented && ctx.ownerId == some dead.id then
        let specs : List SpawnMonsterSpec := (List.range 4).map fun i =>
          { modelId := ModelId.mkMonster "WRIGGLER"
          , minHpBase := 17, maxHpBase := 21, minHpAsc := 18, maxHpAsc := 22
          , initialMoveId := "SPAWNED_MOVE", slotName := s!"wriggler{i + 1}" }
        [.spawnMonsters dead.side specs]
      else [] }

def illusionBehavior : HookBehavior :=
  { onPowerAppliedEnsurePower := some (ModelId.mkPower "MINION_POWER", 1, .buff, .single, true)
  , shouldOtherPowerBeRemovedOnDeath := fun ctx p =>
      if ctx.ownerId != some p.ownerId then true
      else if p.powerType == .debuff then (Sts2Model.Catalog.temporaryPowerLink p.modelId.entry).isNone
      else false
  , shouldAllowHitting := fun ctx c =>
      if ctx.ownerId == some c.id && ctx.internalData.getBoolD InternalKey.illusionReviving false then false else true
  , shouldCreatureBeRemovedFromCombatAfterDeath := fun ctx c => ctx.ownerId != some c.id
  , afterDeath := fun ctx _ dead wasRemovalPrevented _ =>
      match ctx.ref with
      | .power owner instId _ =>
          if !wasRemovalPrevented && owner == dead.id then
            [.enterReviveState owner instId InternalKey.illusionReviving (ctx.internalData.getStr? InternalKey.illusionFollowUp)]
          else []
      | _ => [] }

/-- `WuppysLoyaltyPower.cs:10–66`: while alive, redirect powered attacks targeting Wuppy's owner
    to Wuppy before block; stay in combat un-hittable on death and keep this power. -/
def wuppysLoyaltyBehavior (cs : CombatState) : HookBehavior :=
  { modifyPreBlockDamageTarget := fun ctx target cur _ props _ =>
      if !props.isPoweredAttack then cur
      else match ctx.ownerId.bind cs.findCreature with
        | none => cur
        | some wuppy =>
            if wuppy.isDead then cur
            else match wuppy.petOwnerId.bind cs.findPlayer with
              | some owner => if target.id == owner.creatureId then some wuppy.id else cur
              | none => cur
  , shouldAllowHitting := fun ctx c =>
      if ctx.ownerId == some c.id then c.isAlive else true
  , shouldCreatureBeRemovedFromCombatAfterDeath := fun ctx c =>
      ctx.ownerId != some c.id
  , shouldPowerBeRemovedOnDeath := fun _ _ => false }

/-- `GodByrdPower.cs:21–37`: at the owner's next turn start, deal `Amount` unpowered damage to
    all hittable enemies and remove self. -/
def godByrdPowerBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player =>
      match ctx.ref with
      | .power owner instId _ =>
          if ctx.ownerId == some player.creatureId && ctx.amountOnTurnStart != 0 then
            pure [ .damageEnemies owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered
                 , .removePower owner instId ]
          else pure []
      | _ => pure [] }

def combatPowerEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("VIGOR_POWER", fun _ => vigorBehavior)
  , ("GIGANTIFICATION_POWER", gigantificationBehavior)
  , ("SKITTISH_POWER", fun _ => skittishBehavior)
  , ("SUCK_POWER", fun _ => suckBehavior)
  , ("PAINFUL_STABS_POWER", fun _ => painfulStabsBehavior)
  , ("CONQUEROR_POWER", fun _ => conquerorBehavior)
  , ("DOUBLE_DAMAGE_POWER", doubleDamageBehavior)
  , ("SHADOW_STEP_POWER", fun _ => shadowStepBehavior)
  , ("SLIPPERY_POWER", fun _ => slipperyBehavior)
  , ("MACHINE_LEARNING_POWER", fun _ => machineLearningBehavior)
  , ("SENTRY_MODE_POWER", fun _ => sentryModeBehavior)
  , ("DRAW_CARDS_NEXT_TURN_POWER", fun _ => drawCardsNextTurnBehavior)
  , ("CLARITY_POWER", fun _ => clarityBehavior)
  , ("SUMMON_NEXT_TURN_POWER", fun _ => summonNextTurnBehavior)
  , ("HIBERNATE_POWER", fun _ => hibernateBehavior)
  , ("LOOP_POWER", fun _ => loopBehavior)
  , ("RETAIN_HAND_POWER", fun _ => retainHandBehavior)
  , ("WELL_LAID_PLANS_POWER", fun _ => keepHandBehavior)
  , ("BLOCK_NEXT_TURN_POWER", fun _ => blockNextTurnBehavior)
  , ("SELF_FORMING_CLAY_POWER", fun _ => blockNextTurnBehavior)
  , ("DEMESNE_POWER", fun _ => demesneBehavior)
  , ("PYRE_POWER", fun _ => pyreBehavior)
  , ("SPINNER_POWER", fun _ => spinnerBehavior)
  , ("ENERGY_NEXT_TURN_POWER", fun _ =>
      afterOwnerEnergyReset fun owner instanceId amount pid => [.gainEnergy pid amount, .removePower owner instanceId])
  , ("STAR_NEXT_TURN_POWER", fun _ =>
      afterOwnerEnergyReset fun owner instanceId amount pid => [.gainStars pid amount, .removePower owner instanceId])
  , ("BLACK_HOLE_POWER", fun _ => blackHoleBehavior)
  , ("DUPLICATION_POWER", fun _ => limitedReplayPower (fun _ => true))
  , ("BURST_POWER", fun _ => limitedReplayPower (·.cardType == .skill))
  , ("ONE_TWO_PUNCH_POWER", fun _ => limitedReplayPower (·.cardType == .attack))
  , ("KI_VERSE_POWER", fun _ =>
      limitedReplayPower fun c => c.tags.contains .wah || c.tags.contains .cho || c.tags.contains .ki)
  , ("SIGNAL_BOOST_POWER", fun _ => limitedReplayPower (·.cardType == .power) false)
  , ("ECHO_FORM_POWER", fun _ => echoFormBehavior)
  , ("TAG_TEAM_POWER", fun _ => tagTeamReplayBehavior)
  , ("AFTERIMAGE_POWER", fun _ => afterimageBehavior)
  , ("ENRAGE_POWER", fun _ => enrageBehavior)
  , ("MASTER_PLANNER_POWER", fun _ => masterPlannerBehavior)
  , ("SNEAKY_POWER", fun _ => sneakyBehavior)
  , ("REBOUND_POWER", fun _ => reboundBehavior)
  , ("CORRUPTION_POWER", corruptionBehavior)
  , ("RADIANCE_POWER", fun _ =>
      afterOwnerEnergyReset fun owner instanceId _ pid => [.gainEnergy pid 1, .modifyPowerAmount owner instanceId (-1)])
  , ("LIGHTNING_ROD_POWER", fun _ =>
      afterOwnerEnergyReset fun owner instanceId _ pid => [.channelOrb pid .lightning 1, .modifyPowerAmount owner instanceId (-1)])
  , ("ARSENAL_POWER", fun _ => arsenalBehavior)
  , ("PILLAR_OF_CREATION_POWER", fun _ => pillarOfCreationBehavior)
  , ("SMOKESTACK_POWER", fun _ => statusGenerationDamageBehavior)
  , ("ALL_IS_WELL_POWER", fun _ => sadnessGenerationBlockBehavior)
  , ("THUNDER_POWER", fun _ => thunderBehavior)
  , ("FEEL_NO_PAIN_POWER", fun _ => feelNoPainBehavior)
  , ("DARK_EMBRACE_POWER", fun _ => darkEmbraceBehavior)
  , ("SPEEDSTER_POWER", fun _ => speedsterBehavior)
  , ("CORROSIVE_WAVE_POWER", fun _ => corrosiveWaveBehavior)
  , ("AUTOMATION_POWER", fun _ => automationBehavior)
  , ("CACOPHONY_POWER", fun _ => cacophonyBehavior)
  , ("PANACHE_POWER", fun _ => panacheBehavior)
  , ("WITHERING_PRESENCE_POWER", fun _ => witheringPresenceBehavior)
  , ("CRIMSON_MANTLE_POWER", fun _ => crimsonMantleBehavior)
  , ("INFERNO_POWER", fun _ => infernoBehavior)
  , ("THE_BOMB_POWER", fun _ => theBombBehavior)
  , ("TORIC_TOUGHNESS_POWER", fun _ => toricToughnessBehavior)
  , ("MONOLOGUE_POWER", fun _ => monologueBehavior)
  , ("VOID_FORM_POWER", voidFormBehavior)
  , ("ONE_FOR_ALL_POWER", oneForAllBehavior)
  , ("IMITATION_LEARNING_POWER", fun _ => imitationLearningBehavior)
  , ("MAYHEM_POWER", fun _ => mayhemBehavior)
  , ("STAMPEDE_POWER", fun _ => stampedeBehavior)
  , ("SIMPLETON_POWER", fun _ => simpletonBehavior)
  , ("CURIOUS_POWER", curiousBehavior)
  , ("IMPROVEMENT_POWER", fun _ => improvementBehavior)
  , ("EXTRA_TURN_POWER", fun _ => extraTurnBehavior)
  , ("TERRITORIAL_POWER", fun _ => territorialBehavior)
  , ("SLOW_POWER", fun _ => slowBehavior)
  , ("RINGING_POWER", fun _ => ringingBehavior)
  , ("PLOW_POWER", fun _ => plowBehavior)
  , ("INFESTED_POWER", fun _ => infestedBehavior)
  , ("ILLUSION_POWER", fun _ => illusionBehavior)
  , ("WUPPYS_LOYALTY_POWER", wuppysLoyaltyBehavior)
  , ("GOD_BYRD_POWER", fun _ => godByrdPowerBehavior)
  ]

end Sts2Model.Content
