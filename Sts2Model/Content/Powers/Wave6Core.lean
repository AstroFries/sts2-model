/-
  Wave 6A core, stat, turn-trigger, dominion, and inline-backed Power behaviors (38 powers).
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/*.cs`
-/
import Sts2Model.Content.Powers.Core

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def aeonglassDominionBehavior : HookBehavior :=
  { beforeHandDraw := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId then
        [.generate "WITHER" 1 .draw .top true]
      else [] }

private def ownerTurnStartApplyBehavior (powerEntry : String) (powerType : PowerType)
    (allowNegative : Bool) (negate : Bool := false) : HookBehavior :=
  { afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ownerId with
      | some owner =>
          if participants.contains owner then
            let amt := if negate then -ctx.amount else ctx.amount
            [.applyPowerById owner (ModelId.mkPower powerEntry) amt powerType allowNegative (some owner)]
          else []
      | none => [] }

private def borrowedTimeBehavior (cs : CombatState) : HookBehavior :=
  { modifyEnergyCostInCombat := fun ctx card originalCost =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then
        originalCost.add (Dec.ofInt ctx.amount)
      else originalCost
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
      | _ => [] }

private def calcifyBehavior (cs : CombatState) : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props dealer _ _ =>
      if !props.isPoweredAttack then Dec.zero
      else match dealer with
        | some d =>
            if d.monster.any (·.modelId == ModelId.mkMonster "OSTY") &&
                (d.petOwnerId.bind cs.findPlayer).any (fun p => ctx.ownerId == some p.creatureId) then
              Dec.ofInt ctx.amount
            else Dec.zero
        | none => Dec.zero }

private def colossusBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props dealer _ =>
      if target.any (fun t => ctx.ownerId == some t.id) && props.isPoweredAttack &&
          dealer.any (·.hasPower (ModelId.mkPower "VULNERABLE_POWER")) then
        Dec.ofScaled 5 1
      else Dec.one
  , afterSideTurnEnd := fun ctx _ side _ =>
      if side == .enemy then
        match ctx.ref with
        | .power oid iid _ => [.decrementPower oid iid]
        | _ => []
      else [] }

private def constrictBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ownerId with
      | some owner =>
          if participants.contains owner then
            [.dealDamage (some owner) owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else []
      | none => []
  , afterDeath := fun ctx _ dead prevented _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if !prevented && ctx.applierId == some dead.id then [.removePower owner iid] else []
      | _ => [] }

private def consumingShadowBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ownerId with
      | some owner =>
          if !participants.contains owner || ctx.amount ≤ 0 then []
          else match (cs.findCreature owner).bind (·.playerId) with
            | some pid =>
                if ((cs.findPlayer pid).bind (·.combatState)).any (fun pcs => !pcs.orbQueue.orbs.isEmpty) then
                  [.evokeLastOrb pid ctx.amount.toNat]
                else []
            | none => []
      | none => [] }

private def coolantBehavior : HookBehavior :=
  { afterSideTurnStart := fun ctx cs _ participants =>
      match ctx.ownerId with
      | some owner =>
          if !participants.contains owner then []
          else
            let orbs := (((cs.findCreature owner).bind (·.playerId)).bind cs.findPlayer).bind (·.combatState)
              |>.elim [] (·.orbQueue.orbs)
            let distinct := (orbs.map (·.kind)).eraseDups.length
            let total := Int.ofNat distinct * ctx.amount
            if total > 0 then [.gainBlock owner (Dec.ofInt total) BlockProps.nonCardUnpowered] else []
      | none => [] }

private def countdownBehavior : HookBehavior :=
  { afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ownerId with
      | some owner =>
          if participants.contains owner then
            [.applyPowerToRandomEnemy owner (ModelId.mkPower "DOOM_POWER") ctx.amount .debuff]
          else []
      | none => [] }

private def debilitateBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.decrementPower owner iid] else []
      | _ => [] }

private def demiseBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ownerId with
      | some owner =>
          if participants.contains owner then
            [.dealDamage none owner (Dec.ofInt ctx.amount) DamageProps.nonCardHpLoss]
          else []
      | none => [] }

private def explosiveBehavior : HookBehavior :=
  { afterDeath := fun ctx _ dead prevented _ =>
      if !prevented && ctx.ownerId == some dead.id then
        [.damageLivingPlayers (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
      else [] }

private def fastenBehavior : HookBehavior :=
  { modifyBlockAdditive := fun ctx target _ props cardSource _ =>
      if ctx.ownerId == some target.id && props.isPoweredCardOrMonsterMoveBlock &&
          cardSource.all (·.hasTag .defend) then
        Dec.ofInt ctx.amount
      else Dec.zero }

private def friendshipBehavior : HookBehavior :=
  { modifyMaxEnergy := addPowerAmountForOwner }

private def genesisBehavior : HookBehavior :=
  { afterEnergyReset := fun ctx player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.gainStars player.playerId ctx.amount.toNat]
      else [] }

private def insatiableDominionBehavior : HookBehavior :=
  { afterSideTurnEndLate := fun ctx cs _ participants =>
      match ctx.ownerId with
      | some owner =>
          if !participants.contains owner then []
          else
            let turnNum := (((cs.findCreature owner).bind (·.playerId)).bind cs.findPlayer).bind (·.combatState)
              |>.elim 0 (·.turnNumber)
            [.dealDamage none owner (Dec.ofNat (2 + turnNum)) DamageProps.nonCardUnpowered]
      | none => [] }

private def lagavulinMatriarchDominionBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ side participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if side == .player && participants.contains owner then
            [ .applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") (-ctx.amount) .buff true none
            , .applyPowerById owner (ModelId.mkPower "DEXTERITY_POWER") (-ctx.amount) .buff true none
            , .removePower owner iid ]
          else []
      | _ => [] }

private def leadershipBehavior (cs : CombatState) : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props dealer _ _ =>
      if !props.isPoweredAttack then Dec.zero
      else match ctx.ownerId, dealer with
        | some oid, some d =>
            if oid != d.id && (cs.findCreature oid).any (·.side == d.side) then
              Dec.ofInt ctx.amount
            else Dec.zero
        | _, _ => Dec.zero }

private def magicBombBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner && (ctx.applierId.bind cs.findCreature).any Creature.isAlive then
            [ .dealDamage (some owner) owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered
            , .removePower owner iid ]
          else []
      | _ => []
  , afterDeath := fun ctx _ dead prevented _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if !prevented && ctx.applierId == some dead.id then [.removePower owner iid] else []
      | _ => [] }

private def noBlockBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ side _ =>
      if side == .enemy then
        match ctx.ref with
        | .power owner iid _ => [.decrementPower owner iid]
        | _ => []
      else []
  , modifyBlockMultiplicative := fun ctx target _ props cardSource _ =>
      if ctx.ownerId == some target.id && !props.unpowered && cardSource.isSome then
        Dec.zero
      else Dec.one }

private def regenBehavior : HookBehavior :=
  { beforeSideTurnEndEarly := fun ctx cs _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner && (cs.findCreature owner).any Creature.isAlive then
            [.heal owner (Dec.ofInt ctx.amount), .decrementPower owner iid]
          else []
      | _ => [] }

private def rollingBoulderBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player =>
      match ctx.ref with
      | .power owner iid _ =>
          if owner == player.creatureId then
            pure [ .damageEnemies owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered
                 , .setPowerAmount owner iid (ctx.amount + 5) ]
          else pure []
      | _ => pure [] }

private def serratedArrowsBehavior (cs : CombatState) : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props dealer _ =>
      if !props.isPoweredAttack || !target.any (·.hasPower (ModelId.mkPower "IMPALED_POWER")) then
        Dec.one
      else match ctx.ownerId, dealer with
        | some oid, some d =>
            if d.id == oid || (d.petOwnerId.bind cs.findPlayer).any (·.creatureId == oid) then
              Dec.one.add (Dec.ofScaled ctx.amount 2)
            else Dec.one
        | _, _ => Dec.one }

private def youAreMineBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player =>
      match ctx.ref with
      | .power owner iid _ =>
          if owner == player.creatureId && player.combatState.any (·.turnNumber ≥ 2) then
            pure [ .applyPowerById owner (ModelId.mkPower "WEAK_POWER") ctx.amount .debuff false none
                 , .applyPowerById owner (ModelId.mkPower "VULNERABLE_POWER") ctx.amount .debuff false none
                 , .applyPowerById owner (ModelId.mkPower "FRAIL_POWER") ctx.amount .debuff false none
                 , .removePower owner iid ]
          else pure []
      | _ => pure [] }

def wave6CorePowerEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("ACCELERANT_POWER", fun _ => HookBehavior.neutral)
  , ("AEONGLASS_DOMINION_POWER", fun _ => aeonglassDominionBehavior)
  , ("ARCHERY_POWER", fun _ => ownerTurnStartApplyBehavior "AIM_POWER" .buff false)
  , ("BIASED_COGNITION_POWER", fun _ => ownerTurnStartApplyBehavior "FOCUS_POWER" .buff true true)
  , ("BORROWED_TIME_POWER", borrowedTimeBehavior)
  , ("CALCIFY_POWER", calcifyBehavior)
  , ("COLOSSUS_POWER", fun _ => colossusBehavior)
  , ("CONSTRICT_POWER", fun _ => constrictBehavior)
  , ("CONSUMING_SHADOW_POWER", fun _ => consumingShadowBehavior)
  , ("COOLANT_POWER", fun _ => coolantBehavior)
  , ("COUNTDOWN_POWER", fun _ => countdownBehavior)
  , ("CRUELTY_POWER", fun _ => HookBehavior.neutral)
  , ("DEBILITATE_POWER", fun _ => debilitateBehavior)
  , ("DEMISE_POWER", fun _ => demiseBehavior)
  , ("DEMON_FORM_POWER", fun _ => ownerTurnStartApplyBehavior "STRENGTH_POWER" .buff true)
  , ("EXPLOSIVE_POWER", fun _ => explosiveBehavior)
  , ("FAN_OF_KNIVES_POWER", fun _ => HookBehavior.neutral)
  , ("FASTEN_POWER", fun _ => fastenBehavior)
  , ("FRIENDSHIP_POWER", fun _ => friendshipBehavior)
  , ("FURNACE_POWER", fun _ => HookBehavior.neutral)
  , ("GENESIS_POWER", fun _ => genesisBehavior)
  , ("HAMMER_TIME_POWER", fun _ => HookBehavior.neutral)
  , ("HIDDEN_ROOTS_POWER", fun _ => ownerTurnStartApplyBehavior "STRETCH_POWER" .buff false)
  , ("INSATIABLE_DOMINION_POWER", fun _ => insatiableDominionBehavior)
  , ("LAGAVULIN_MATRIARCH_DOMINION_POWER", fun _ => lagavulinMatriarchDominionBehavior)
  , ("LEADERSHIP_POWER", leadershipBehavior)
  , ("MAGIC_BOMB_POWER", fun _ => magicBombBehavior)
  , ("NEUROSURGE_POWER", fun _ => ownerTurnStartApplyBehavior "DOOM_POWER" .debuff false)
  , ("NO_BLOCK_POWER", fun _ => noBlockBehavior)
  , ("PARRY_POWER", fun _ => HookBehavior.neutral)
  , ("PREP_TIME_POWER", fun _ => ownerTurnStartApplyBehavior "VIGOR_POWER" .buff false)
  , ("REGEN_POWER", fun _ => regenBehavior)
  , ("ROLLING_BOULDER_POWER", fun _ => rollingBoulderBehavior)
  , ("SEEKING_EDGE_POWER", fun _ => HookBehavior.neutral)
  , ("SERRATED_ARROWS_POWER", serratedArrowsBehavior)
  , ("SWORD_SAGE_POWER", fun _ => HookBehavior.neutral)
  , ("THIEVERY_POWER", fun _ => HookBehavior.neutral)
  , ("YOU_ARE_MINE_POWER", fun _ => youAreMineBehavior)
  ]

def wave6CorePowerIds : List String :=
  [ "ACCELERANT_POWER", "AEONGLASS_DOMINION_POWER", "ARCHERY_POWER", "BIASED_COGNITION_POWER"
  , "BORROWED_TIME_POWER", "CALCIFY_POWER", "COLOSSUS_POWER", "CONSTRICT_POWER"
  , "CONSUMING_SHADOW_POWER", "COOLANT_POWER", "COUNTDOWN_POWER", "CRUELTY_POWER"
  , "DEBILITATE_POWER", "DEMISE_POWER", "DEMON_FORM_POWER", "EXPLOSIVE_POWER"
  , "FAN_OF_KNIVES_POWER", "FASTEN_POWER", "FRIENDSHIP_POWER", "FURNACE_POWER"
  , "GENESIS_POWER", "HAMMER_TIME_POWER", "HIDDEN_ROOTS_POWER", "INSATIABLE_DOMINION_POWER"
  , "LAGAVULIN_MATRIARCH_DOMINION_POWER", "LEADERSHIP_POWER", "MAGIC_BOMB_POWER"
  , "NEUROSURGE_POWER", "NO_BLOCK_POWER", "PARRY_POWER", "PREP_TIME_POWER"
  , "REGEN_POWER", "ROLLING_BOULDER_POWER", "SEEKING_EDGE_POWER", "SERRATED_ARROWS_POWER"
  , "SWORD_SAGE_POWER", "THIEVERY_POWER", "YOU_ARE_MINE_POWER" ]

theorem wave6CorePowerEntries_ids : wave6CorePowerEntries.map Prod.fst = wave6CorePowerIds := rfl

end Sts2Model.Content
