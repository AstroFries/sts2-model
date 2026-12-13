/- Combat hooks for resolved event and ancient relic pickups. -/
import Sts2Model.Content.Relics.Opening

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

private def bathRobes : HookBehavior :=
  { beforeCombatStart := fun ctx cs =>
      match ctx.playerId, ctx.ownerId.bind cs.findCreature with
      | some pid, some owner =>
          if cs.roomType == .boss && ctx.amount == 0 && owner.isAlive then
            [.heal owner.id (Dec.ofNat (owner.maxHp - owner.currentHp)), .setRelicCounter pid ctx.ref.modelId 1]
          else []
      | _, _ => [] }

private def boneTea : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ p => pure <|
      if ctx.playerId == some p.playerId && ctx.amount > 0 && p.combatState.any (·.turnNumber ≤ 1) then
        [.upgradeHandCards p.playerId, .setRelicCounter p.playerId ctx.ref.modelId (ctx.amount - 1)]
      else [] }

private def emberTea : HookBehavior :=
  { afterCombatRoomEntered := fun ctx _ =>
      match ctx.playerId, ctx.ownerId with
      | some pid, some owner =>
          if ctx.amount > 0 then
            [.applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") 2 .buff true none,
             .setRelicCounter pid ctx.ref.modelId (ctx.amount - 1)]
          else []
      | _, _ => [] }

/-- `IronClub.cs:83–96`: the play count persists across fights, including the
    final play. Only the draw requires combat to still be in progress. -/
private def ironClub : HookBehavior :=
  { afterCardPlayedPile := fun ctx cs card _ =>
      if ctx.playerId != some card.ownerId then []
      else
        let n := ctx.amount + 1
        let tick : CardPileHookStep := .run (.setRelicCounter card.ownerId ctx.ref.modelId n)
        if cs.isInProgress && n % 4 == 0 then [tick, .draw card.ownerId 1] else [tick] }

private def mrStruggles : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ p => pure <|
      if ctx.playerId == some p.playerId then
        p.combatState.elim [] fun pcs =>
          [.damageEnemies p.creatureId (Dec.ofNat pcs.turnNumber) DamageProps.nonCardUnpowered]
      else [] }

def eventAncientRelicEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("BATH_ROBES", fun _ => bathRobes)
  , ("BIG_MUSHROOM", fun _ =>
      { modifyHandDraw := fun ctx p count =>
          if ctx.playerId == some p.playerId && p.combatState.any (·.turnNumber == 1)
          then count.sub (Dec.ofNat 2) else count })
  , ("BONE_TEA", fun _ => boneTea)
  , ("CHOSEN_CHEESE", fun _ =>
      { afterCombatEnd := fun ctx _ => ctx.ownerId.elim [] fun owner => [.gainMaxHp owner Dec.one] })
  , ("DAUGHTER_OF_THE_WIND", fun _ =>
      { afterCardPlayed := fun ctx _ card _ =>
          if ctx.playerId == some card.ownerId && card.cardType == .attack then
            ctx.ownerId.elim [] fun owner => [.gainBlock owner Dec.one BlockProps.nonCardUnpowered]
          else [] })
  , ("EMBER_TEA", fun _ => emberTea)
  , ("IRON_CLUB", fun _ => ironClub)
  , ("LOST_WISP", fun _ =>
      { afterCardPlayed := fun ctx cs card _ =>
          if cs.isInProgress && ctx.playerId == some card.ownerId && card.cardType == .power then
            ctx.ownerId.elim [] fun owner => [.damageEnemies owner (Dec.ofNat 8) DamageProps.nonCardUnpowered]
          else [] })
  , ("MR_STRUGGLES", fun _ => mrStruggles)
  , ("ROYAL_POISON", fun _ =>
      { afterPlayerTurnStart := fun ctx _ p => pure <|
          if ctx.playerId == some p.playerId && p.combatState.any (·.turnNumber ≤ 1) then
            [.dealDamage none p.creatureId (Dec.ofNat 4) DamageProps.nonCardHpLoss]
          else [] })
  , ("SWORD_OF_JADE", fun _ =>
      { afterCombatRoomEntered := fun ctx _ => ctx.ownerId.elim [] fun owner =>
          [.applyPowerById owner (ModelId.mkPower "STRENGTH_POWER") 3 .buff true none] })
  , ("TORMENTOUS_COLLAR", fun cs =>
      if cs.roomType == .elite then openingEnemyDebuffRelic (ModelId.mkPower "WEAK_POWER") 2 else {})
  ]

end Sts2Model.Content
