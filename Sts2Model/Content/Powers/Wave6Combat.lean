/-
  Wave 6B combat-reaction, multiplayer tank/cover, block-trigger, damage-trigger,
  power-reaction, and combat-end-reward Power behaviors (23 powers).
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/*.cs`
-/
import Sts2Model.Content.Powers.Core
import Sts2Model.Catalog.TemporaryPowers

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def beaconOfHopeBehavior : HookBehavior :=
  { afterBlockGained := fun ctx cs receiver amount _ _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if Dec.one ≤ amount && receiver.id == owner && cs.currentSide == receiver.side &&
              !ctx.internalData.getBoolD InternalKey.beaconOfHopeGiven false then
            let giveAmt := amount.mul (Dec.ofScaled 5 1)
            if Dec.one ≤ giveAmt then
              [.giveTeammatesBlock owner iid InternalKey.beaconOfHopeGiven giveAmt]
            else []
          else []
      | _ => [] }

private def compostBehavior : HookBehavior :=
  { afterDeath := fun ctx cs dead _ _ =>
      match ctx.ownerId.bind cs.findCreature with
      | some owner =>
          if dead.side == owner.side then []
          else
            (cs.getTeammatesOf owner.side).filterMap fun c =>
              if c.isAlive && c.isPlayer && ctx.amount > 0 then
                c.playerId.map fun pid => .gainEnergy pid ctx.amount.toNat
              else none
      | none => [] }

private def coveredBehavior : HookBehavior :=
  { afterPowerAppliedEffects := fun ctx _ =>
      match ctx.ownerId, ctx.applierId with
      | some owner, some applier => [.ensureInterceptAndAddCovered applier owner]
      | _, _ => []
  , afterDeath := fun ctx _ dead prevented _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if !prevented && ctx.applierId == some dead.id then [.removePower owner iid] else []
      | _ => []
  , afterPowerRemovedEffects := fun ctx _ =>
      match ctx.ownerId, ctx.applierId with
      | some owner, some applier => [.removeCoveredAndPruneIntercept applier owner]
      | _, _ => []
  , modifyDamageMultiplicative := fun ctx target _ props _ _ =>
      if target.any (fun t => ctx.ownerId == some t.id) && props.isPoweredAttack then Dec.zero else Dec.one
  , afterSideTurnEnd := fun ctx cs side _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if side == .enemy && (cs.findCreature owner).any (fun c => c.powers.any (·.instanceId == iid)) then
            [.removePower owner iid]
          else []
      | _ => [] }

private def flameBarrierBehavior : HookBehavior :=
  { afterDamageReceived := fun ctx _ result dealer _ =>
      match ctx.ownerId, dealer with
      | some owner, some d =>
          if result.receiverId == owner && result.props.isPoweredAttack then
            [.dealDamage (some owner) d (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else []
      | _, _ => []
  , afterSideTurnEnd := fun ctx cs side _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findCreature owner).any (·.side != side) then [.removePower owner iid] else []
      | _ => [] }

private def forbiddenGrimoireBehavior : HookBehavior :=
  { afterCombatEnd := fun ctx cs =>
      match (ctx.ownerId.bind cs.findCreature).bind (·.playerId) with
      | some pid => if ctx.amount > 0 then [.addExtraCardRemovalReward pid ctx.amount.toNat] else []
      | none => [] }

private def guardedBehavior : HookBehavior :=
  { afterDeath := fun ctx _ dead prevented _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if !prevented && ctx.applierId == some dead.id then [.removePower owner iid] else []
      | _ => []
  , modifyDamageMultiplicative := fun ctx target _ props _ _ =>
      if target.any (fun t => ctx.ownerId == some t.id) && props.isPoweredAttack then Dec.ofScaled 5 1 else Dec.one }

private def hailstormBehavior : HookBehavior :=
  { beforeSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ownerId with
      | some owner =>
          if !participants.contains owner then []
          else
            let orbs := (((cs.findCreature owner).bind (·.playerId)).bind cs.findPlayer).bind (·.combatState)
              |>.elim [] (·.orbQueue.orbs)
            if orbs.countP (·.kind == .frost) ≥ 1 then
              [.damageEnemies owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
            else []
      | none => [] }

private def interceptBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props _ _ =>
      if target.any (fun t => ctx.ownerId == some t.id) && props.isPoweredAttack then
        Dec.ofNat ((ctx.internalData.getNatListD InternalKey.interceptCovered []).length + 1)
      else Dec.one
  , afterPowerRemovedEffects := fun ctx _ =>
      match ctx.ownerId with
      | some owner => [.removeTeammatePowersByApplier owner (ModelId.mkPower "COVERED_POWER")]
      | none => []
  , afterSideTurnEnd := fun ctx cs side _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if side == .enemy && (cs.findCreature owner).any (fun c => c.powers.any (·.instanceId == iid)) then
            [.removePower owner iid]
          else []
      | _ => [] }

private def juggernautBehavior : HookBehavior :=
  { afterBlockGained := fun ctx _ receiver amount _ _ =>
      match ctx.ownerId with
      | some owner =>
          if Dec.zero < amount && receiver.id == owner then
            [.damageRandomEnemy owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else []
      | none => [] }

private def knockdownBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props dealer _ =>
      if target.any (fun t => ctx.ownerId == some t.id) && props.isPoweredAttack &&
          dealer.map (·.id) != ctx.applierId then
        Dec.ofInt ctx.amount
      else Dec.one
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
      | _ => [] }

private def lethalityBehavior (cs : CombatState) : HookBehavior :=
  { modifyDamageMultiplicativeForPlay := fun ctx _ _ props _ cardSource cardPlay =>
      if !props.isPoweredAttack then Dec.one
      else match cardSource with
        | none => Dec.one
        | some card =>
            match cs.findPlayer card.ownerId with
            | none => Dec.one
            | some ownerP =>
                if ctx.ownerId != some ownerP.creatureId then Dec.one
                else
                  let inPlay := ownerP.combatState.any fun pcs =>
                    pcs.piles.play.any (·.instanceId == card.instanceId)
                  if inPlay && cardPlay.any (·.playIndex > 0) then Dec.one
                  else
                    let started := cs.countStartedAttacksThisTurn ownerP.playerId
                    let threshold := if inPlay && cardPlay.isSome then 1 else 0
                    if started > threshold then Dec.one
                    else Dec.one.add (Dec.ofScaled ctx.amount 2) }

private def monarchsGazeBehavior : HookBehavior :=
  { afterDamageGiven := fun ctx _ result dealer _ =>
      match ctx.ownerId with
      | some owner =>
          if dealer == some owner && result.props.isPoweredAttack then
            some (.applyDebuff (ModelId.mkPower "MONARCHS_GAZE_STRENGTH_DOWN_POWER") (Dec.ofInt ctx.amount) owner)
          else none
      | none => none }

private def reaperFormBehavior : HookBehavior :=
  { afterDamageGiven := fun ctx cs result dealer _ =>
      match ctx.ownerId, dealer.bind cs.findCreature with
      | some owner, some d =>
          let isOwnerOrPet := d.id == owner || (d.petOwnerId.bind cs.findPlayer).any (·.creatureId == owner)
          let totalDmg := result.blockedDamage + result.unblockedDamage
          if isOwnerOrPet && result.props.isPoweredAttack && totalDmg > 0 then
            some (.applyDebuff (ModelId.mkPower "DOOM_POWER") (Dec.ofInt (Int.ofNat totalDmg * ctx.amount)) owner)
          else none
      | _, _ => none }

private def reflectBehavior : HookBehavior :=
  { afterDamageReceived := fun ctx _ result dealer _ =>
      match ctx.ownerId, dealer with
      | some owner, some d =>
          if result.receiverId == owner && result.blockedDamage > 0 && result.props.isPoweredAttack then
            [.dealDamage (some owner) d (Dec.ofNat result.blockedDamage) DamageProps.nonCardUnpowered]
          else []
      | _, _ => []
  , afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.decrementPower owner iid] else []
      | _ => [] }

private def royaltiesBehavior : HookBehavior :=
  { afterCombatEnd := fun ctx cs =>
      match (ctx.ownerId.bind cs.findCreature).bind (·.playerId) with
      | some pid => if ctx.amount > 0 then [.addExtraGoldReward pid ctx.amount.toNat] else []
      | none => [] }

private def ruptureBehavior : HookBehavior :=
  { beforeCardPlayed := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) &&
              (cs.findCreature owner).any (·.side == cs.currentSide) then
            [.updatePowerData owner iid [(InternalKey.rupturePlayedCardPrefix ++ toString card.instanceId, some (.int 0))]]
          else []
      | _ => []
  , afterDamageReceived := fun ctx cs result _ cardSource =>
      match ctx.ref with
      | .power owner iid _ =>
          if result.receiverId == owner && result.unblockedDamage > 0 &&
              (cs.findCreature owner).any (·.side == cs.currentSide) then
            match cardSource.bind (fun c =>
                let k := InternalKey.rupturePlayedCardPrefix ++ toString c.instanceId
                (ctx.internalData.getInt? k).map fun prev => (k, prev)) with
            | some (k, prev) =>
                [.updatePowerData owner iid [(k, some (.int (prev + ctx.amount)))]]
            | none =>
                [.applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") ctx.amount .buff true (some owner)]
          else []
      | _ => []
  , afterCardPlayed := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) then
            let k := InternalKey.rupturePlayedCardPrefix ++ toString card.instanceId
            match ctx.internalData.getInt? k with
            | some gained =>
                .updatePowerData owner iid [(k, none)] ::
                  (if gained != 0 then
                    [.applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") gained .buff true (some owner)]
                   else [])
            | none => []
          else []
      | _ => [] }

private def shroudBehavior : HookBehavior :=
  { afterPowerAmountChangedReactions := fun ctx _ power _ _ applier =>
      match ctx.ownerId, applier with
      | some owner, some app =>
          if app.id == owner && power.modelId == ModelId.mkPower "DOOM_POWER" then
            [.gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | _, _ => [] }

private def sleightOfFleshBehavior : HookBehavior :=
  { afterPowerAmountChangedReactions := fun ctx _ power amount target applier =>
      match ctx.ownerId, applier with
      | some owner, some app =>
          if !Dec.eqVal amount Dec.zero &&
              power.getTypeForAmount amount.truncate == .debuff &&
              target.side == .enemy && app.id == owner &&
              (Sts2Model.Catalog.temporaryPowerLink power.modelId.entry).isNone then
            [.dealDamage (some owner) target.id (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else []
      | _, _ => [] }

private def tankBehavior : HookBehavior :=
  { afterPowerAppliedEffects := fun ctx _ =>
      match ctx.ownerId with
      | some owner => [.applyPowerToLivingTeammates owner (ModelId.mkPower "GUARDED_POWER") ctx.amount .buff .single .instanced]
      | none => []
  , afterPowerRemovedEffects := fun ctx _ =>
      match ctx.ownerId with
      | some owner => [.removeTeammatePowersByApplier owner (ModelId.mkPower "GUARDED_POWER")]
      | none => []
  , modifyDamageMultiplicative := fun ctx target _ props _ _ =>
      if target.any (fun t => ctx.ownerId == some t.id) && props.isPoweredAttack then Dec.ofScaled 15 1 else Dec.one }

private def theGambitBehavior : HookBehavior :=
  { afterDamageReceived := fun ctx _ result _ _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if result.receiverId == owner && result.props.isPoweredAttack && result.unblockedDamage > 0 then
            [.removeAndKill owner iid]
          else []
      | _ => [] }

private def underworldBehavior : HookBehavior :=
  { afterDamageGiven := fun ctx cs result dealer _ =>
      match ctx.ownerId.bind cs.findCreature, dealer.bind cs.findCreature with
      | some owner, some d =>
          let totalDmg := result.blockedDamage + result.unblockedDamage
          if d.side == owner.side && d.id != owner.id && d.petOwnerId != owner.playerId &&
              result.props.isPoweredAttack && totalDmg > 0 then
            some (.applyDebuff (ModelId.mkPower "DOOM_POWER") (Dec.ofInt (Int.ofNat totalDmg * ctx.amount)) owner.id)
          else none
      | _, _ => none
  , afterSideTurnEnd := fun ctx _ side _ =>
      match ctx.ref with
      | .power owner iid _ => if side == .enemy then [.removePower owner iid] else []
      | _ => [] }

private def unmovableBehavior (cs : CombatState) : HookBehavior :=
  { modifyBlockMultiplicative := fun ctx target _ props cardSource cardPlay =>
      if target.isMonster || !props.move then Dec.one
      else if cardSource.any (fun c => !(cs.findPlayer c.ownerId).any (fun p => ctx.ownerId == some p.creatureId)) then
        Dec.one
      else match (ctx.ownerId.bind cs.findCreature).bind (·.playerId) with
        | none => Dec.one
        | some pid =>
            let prior := cs.countBlockGainedFromCardPlaysThisTurn pid (cardPlay.bind (·.playId))
            if Int.ofNat prior ≥ ctx.amount then Dec.one else Dec.ofNat 2 }

private def viciousBehavior : HookBehavior :=
  { afterPowerAmountChangedReactions := fun ctx cs power amount _ applier =>
      match ctx.ownerId, applier with
      | some owner, some app =>
          if Dec.zero < amount && app.id == owner && power.modelId == ModelId.mkPower "VULNERABLE_POWER" then
            match (cs.findCreature owner).bind (·.playerId) with
            | some pid => if ctx.amount > 0 then [.drawCards pid ctx.amount.toNat] else []
            | none => []
          else []
      | _, _ => [] }

def wave6CombatPowerEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("BEACON_OF_HOPE_POWER", fun _ => beaconOfHopeBehavior)
  , ("COMPOST_POWER", fun _ => compostBehavior)
  , ("COVERED_POWER", fun _ => coveredBehavior)
  , ("FLAME_BARRIER_POWER", fun _ => flameBarrierBehavior)
  , ("FORBIDDEN_GRIMOIRE_POWER", fun _ => forbiddenGrimoireBehavior)
  , ("GUARDED_POWER", fun _ => guardedBehavior)
  , ("HAILSTORM_POWER", fun _ => hailstormBehavior)
  , ("INTERCEPT_POWER", fun _ => interceptBehavior)
  , ("JUGGERNAUT_POWER", fun _ => juggernautBehavior)
  , ("KNOCKDOWN_POWER", fun _ => knockdownBehavior)
  , ("LETHALITY_POWER", lethalityBehavior)
  , ("MONARCHS_GAZE_POWER", fun _ => monarchsGazeBehavior)
  , ("REAPER_FORM_POWER", fun _ => reaperFormBehavior)
  , ("REFLECT_POWER", fun _ => reflectBehavior)
  , ("ROYALTIES_POWER", fun _ => royaltiesBehavior)
  , ("RUPTURE_POWER", fun _ => ruptureBehavior)
  , ("SHROUD_POWER", fun _ => shroudBehavior)
  , ("SLEIGHT_OF_FLESH_POWER", fun _ => sleightOfFleshBehavior)
  , ("TANK_POWER", fun _ => tankBehavior)
  , ("THE_GAMBIT_POWER", fun _ => theGambitBehavior)
  , ("UNDERWORLD_POWER", fun _ => underworldBehavior)
  , ("UNMOVABLE_POWER", unmovableBehavior)
  , ("VICIOUS_POWER", fun _ => viciousBehavior)
  ]

def wave6CombatPowerIds : List String :=
  [ "BEACON_OF_HOPE_POWER", "COMPOST_POWER", "COVERED_POWER", "FLAME_BARRIER_POWER"
  , "FORBIDDEN_GRIMOIRE_POWER", "GUARDED_POWER", "HAILSTORM_POWER", "INTERCEPT_POWER"
  , "JUGGERNAUT_POWER", "KNOCKDOWN_POWER", "LETHALITY_POWER", "MONARCHS_GAZE_POWER"
  , "REAPER_FORM_POWER", "REFLECT_POWER", "ROYALTIES_POWER", "RUPTURE_POWER"
  , "SHROUD_POWER", "SLEIGHT_OF_FLESH_POWER", "TANK_POWER", "THE_GAMBIT_POWER"
  , "UNDERWORLD_POWER", "UNMOVABLE_POWER", "VICIOUS_POWER" ]

theorem wave6CombatPowerEntries_ids : wave6CombatPowerEntries.map Prod.fst = wave6CombatPowerIds := rfl

end Sts2Model.Content
