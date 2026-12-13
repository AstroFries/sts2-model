/- Glory monster powers. -/
import Sts2Model.Content.Powers.GloryCards

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

private def highVoltageBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ownerId with
      | some owner =>
          if participants.contains owner then
            [.applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") ctx.amount .buff true (some owner)]
          else []
      | none => [] }

/-- Extra player turns only run prepareSideTurn, skipping the normal side-start pass. -/
private def rampartBehavior : HookBehavior :=
  { afterSideTurnStart := fun ctx cs side _ =>
      if side != .player then [] else
      cs.enemies.filterMap fun c =>
        if c.modelId == ModelId.mkMonster "TURRET_OPERATOR" then
          some (.gainBlock c.id (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered)
        else none }

/-- Each power instance owns its own dictionary. Keys are creature IDs, so a
    blocked application or another monster's stat loss cannot inflate a refund. -/
def possessBehavior (stat : PowerInstance) : HookBehavior :=
  { afterPowerAmountChanged := fun ctx power amount target applier _ =>
      if applier.any (fun c => ctx.ownerId == some c.id) && target.isPlayer &&
          power.modelId == stat.modelId && amount.mantissa < 0 then
        let key := toString target.id
        let stolen := ((ctx.internalData.getDec? key).getD Dec.zero).sub amount
        [(key, some (.dec stolen))]
      else []
  , afterDeath := fun ctx cs dead prevented _ =>
      if prevented || ctx.ownerId != some dead.id then [] else
      cs.allies.filterMap fun c => do
        let lost ← ctx.internalData.getDec? (toString c.id)
        return .applyPower c.id stat lost none }

/-- StockPower.cs:17–34 creates a new Axebot, even when the new stock is zero. -/
private def stockBehavior : HookBehavior :=
  { shouldStopCombatFromEnding := fun _ => true
  , afterDeath := fun ctx _ dead prevented _ =>
      match ctx.ref, dead.monster with
      | .power owner iid _, some m =>
          if prevented || owner != dead.id || ctx.amount ≤ 0 then [] else
          let remaining := ctx.amount.toNat - 1
          let hp := 70 + 10 * (2 - remaining)
          let spec : SpawnMonsterSpec :=
            { modelId := dead.modelId, slotName := m.slotName, initialMoveId := "BOOT_UP_MOVE"
            , minHpBase := hp, maxHpBase := hp, minHpAsc := hp + 10, maxHpAsc := hp + 10 }
          let power := if remaining == 0 then none else
            some (mkGenPower "STOCK_POWER" .buff .counter .none false, remaining)
          [.spawnRolled spec (Dec.ofScaled 12 1) power, .removePower owner iid]
      | _, _ => [] }

def adaptableBehavior : HookBehavior :=
  { shouldStopCombatFromEnding := fun _ => true
  , shouldCreatureBeRemovedFromCombatAfterDeath := fun ctx c => ctx.ownerId != some c.id
  , shouldPowerBeRemovedOnDeath := fun _ _ => false
  , shouldAllowHitting := fun ctx c =>
      !(ctx.ownerId == some c.id && ctx.internalData.getBoolD InternalKey.adaptableReviving)
  , afterDeath := fun ctx _ dead prevented _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if !prevented && owner == dead.id && dead.modelId == ModelId.mkMonster "TEST_SUBJECT" then
            [.updatePowerData owner iid [(InternalKey.adaptableReviving, some (.bool true))],
             .setMonsterMove owner "RESPAWN_MOVE"]
          else []
      | _ => [] }

/-- Nemesis alternates on participation, independently of any other source of Intangible. -/
private def nemesisBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if !participants.contains owner then [] else
          let enable := !ctx.internalData.getBoolD InternalKey.nemesisIntangible
          let mid := ModelId.mkPower "INTANGIBLE_POWER"
          .updatePowerData owner iid [(InternalKey.nemesisIntangible, some (.bool enable))] ::
            (if enable then [.applyPowerById owner mid 1] else
              match (cs.findCreature owner).bind (·.getPower mid) with
              | some p => [.removePower owner p.instanceId]
              | none => [])
      | _ => [] }

def paperCutsBehavior : HookBehavior :=
  { afterDamageGiven := fun ctx cs result dealer _ =>
      if dealer.isSome && dealer == ctx.ownerId && result.props.isPoweredAttack &&
          result.unblockedDamage > 0 && (cs.findCreature result.receiverId).any Creature.isPlayer then
        some (.loseMaxHp ctx.amount.toNat)
      else none }

private def soarBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props _ _ =>
      if target.any (fun t => ctx.ownerId == some t.id) && props.isPoweredAttack then
        Dec.ofScaled 5 1
      else Dec.one }

/-- `BattlewornDummyTimeLimitPower.cs:13–36`: decrements at end of owner's side turn while `> 1`,
    then escapes the dummy on the final tick (`RanOutOfTime`). -/
private def battlewornDummyTimeLimitBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if !participants.contains owner then []
          else if ctx.amount > 1 then [.decrementPower owner iid]
          else [.escapeCreature owner]
      | _ => [] }

def gloryPowerEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("ADAPTABLE_POWER", fun _ => adaptableBehavior)
  , ("BATTLEWORN_DUMMY_TIME_LIMIT_POWER", fun _ => battlewornDummyTimeLimitBehavior)
  , ("HIGH_VOLTAGE_POWER", fun _ => highVoltageBehavior)
  , ("NEMESIS_POWER", fun _ => nemesisBehavior)
  , ("PAPER_CUTS_POWER", fun _ => paperCutsBehavior)
  , ("POSSESS_SPEED_POWER", fun _ => possessBehavior (mkDexterityPower 1))
  , ("POSSESS_STRENGTH_POWER", fun _ => possessBehavior (mkStrengthPower 1))
  , ("RAMPART_POWER", fun _ => rampartBehavior)
  , ("SOAR_POWER", fun _ => soarBehavior)
  , ("STOCK_POWER", fun _ => stockBehavior) ] ++ gloryCardPowerEntries

end Sts2Model.Content
