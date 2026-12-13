/- Combat hooks for resolved event and ancient relic pickups. -/
import Sts2Model.Content.Relics.Opening
import Sts2Model.Command.OstyCmd
import Sts2Model.Content.Types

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

/-- `PaelsTears.cs:34–60`: sample before the owner's turn ends, not after energy resets. -/
private def paelsTears : HookBehavior :=
  { beforeSideTurnEnd := fun ctx cs _ participants =>
      match ctx.playerId.bind cs.findPlayer with
      | some p =>
          if participants.contains p.creatureId then
            let leftover := p.combatState.any (·.energy > 0)
            [.setRelicCounter p.playerId ctx.ref.modelId (if leftover then 1 else 0)]
          else []
      | none => []
    afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.playerId, ctx.ownerId with
      | some pid, some owner =>
          if participants.contains owner && ctx.amount > 0 then [.gainEnergy pid 2] else []
      | _, _ => []
    afterCombatEnd := fun ctx _ =>
      ctx.playerId.elim [] fun pid => [.setRelicCounter pid ctx.ref.modelId 0] }

/-- `SealOfGold.cs:17–32`: check affordability before gaining energy, then pay. -/
private def sealOfGold : HookBehavior :=
  { afterSideTurnStart := fun ctx cs _ participants =>
      match ctx.playerId.bind cs.findPlayer with
      | some p =>
          if participants.contains p.creatureId && p.gold ≥ 3 then
            [.gainEnergy p.playerId 1, .loseGold p.playerId 3]
          else []
      | none => [] }

/-- `PollinousCore.cs:39–43,59–71,88–121`: TurnsSeen survives combat; only
    a successful draw modification clears it. -/
private def pollinousCore : HookBehavior :=
  { beforeHandDraw := fun ctx _ p =>
      if ctx.playerId == some p.playerId then
        [.run (.setRelicCounter p.playerId ctx.ref.modelId (ctx.amount + 1))]
      else []
    modifyHandDraw := fun ctx p count =>
      if ctx.playerId == some p.playerId && ctx.amount ≥ 4 then count.add (Dec.ofNat 2) else count
    afterModifyingHandDraw := fun ctx _ =>
      ctx.playerId.elim [] fun pid => [.setRelicCounter pid ctx.ref.modelId 0] }

/-- `TheBoot.cs:26–48`: compare nullable dealer and Osty identities, then
    raise only positive powered attack HP loss in the late post-Osty pass. -/
private def theBoot (cs : CombatState) : HookBehavior :=
  { modifyHpLostAfterOstyLate := fun ctx target amount props dealer _ =>
      let source := dealer.map (·.id)
      if ctx.ownerId != some target.id && props.isPoweredAttack &&
          amount ≥ Dec.one && amount < Dec.ofNat 5 &&
          (source == ctx.ownerId || source == (ctx.playerId.bind (Command.findOsty cs)).map (·.id)) then
        Dec.ofNat 5
      else amount }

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
  , ("PAELS_TEARS", fun _ => paelsTears)
  , ("SEAL_OF_GOLD", fun _ => sealOfGold)
  , ("POLLINOUS_CORE", fun _ => pollinousCore)
  , ("THE_BOOT", theBoot)
  , ("FUR_COAT", fun _ =>
      { beforeCombatStart := fun ctx cs =>
          if ctx.amount == 1 then cs.hittableEnemies.map (fun c => .setHpToOne c.id) else []
        afterCreatureAddedToCombat := fun ctx _ c =>
          if ctx.amount == 1 && c.side == .enemy then [.setHpToOne c.id] else [] })
  , ("DIVINE_DESTINY", fun _ =>
      { afterSideTurnStart := fun ctx cs _ participants =>
          match ctx.playerId.bind cs.findPlayer with
          | some p => if participants.contains p.creatureId && p.combatState.any (·.turnNumber ≤ 1)
                      then [.gainStars p.playerId 7] else []
          | none => [] })
  , ("MIGHTY_WINGS", fun _ =>
      { afterDamageGiven := fun ctx cs result dealer _ => do
          let owner ← ctx.ownerId
          let source ← dealer
          guard (result.props.isPoweredAttack && result.totalDamage ≥ 30)
          guard (source == owner || (ctx.playerId.bind (Command.findOsty cs)).any (·.id == source))
          return .applyPower owner (mkStrengthPower 2) (Dec.ofNat 2) })
  , ("STORYTELLER", fun _ =>
      { combatRoomPowerRelic (ModelId.mkPower "AIM_POWER") (amount := 12) with
        beforeSideTurnEnd := fun ctx _ _ participants =>
          ctx.ownerId.elim [] fun owner =>
            if participants.contains owner then
              [.applyPowerById owner (ModelId.mkPower "AIM_POWER") 3 .buff false (some owner)]
            else [] })
  , ("PUMPKIN_CANDLE", fun _ =>
      { modifyMaxEnergy := fun ctx player amount =>
          if ctx.playerId == some player.playerId && ctx.amount > 0 then
            amount.add Dec.one
          else amount
        afterCombatEnd := fun ctx _ =>
          if ctx.amount > 0 then
            ctx.playerId.elim [] fun pid => [.setRelicCounter pid ctx.ref.modelId (ctx.amount - 1)]
          else [] })
  , ("PHILOSOPHERS_STONE", fun _ =>
      { modifyMaxEnergy := fun ctx player amount =>
          if ctx.playerId == some player.playerId then amount.add Dec.one else amount
        afterCombatRoomEntered := fun _ cs =>
          cs.enemies.filterMap fun e =>
            if e.isAlive then
              some (.applyPowerById e.id (ModelId.mkPower "STRENGTH_POWER") 1 .buff true none)
            else none
        afterCreatureAddedToCombat := fun _ _ creature =>
          if creature.side == .enemy then [.applyPower creature.id (mkStrengthPower 1) Dec.one none] else [] })
  , ("BRILLIANT_SCARF", fun cs =>
      let shouldModify (ctx : ListenerCtx) (card : CardInstance) : Bool :=
        cs.isInProgress && ctx.playerId == some card.ownerId && ctx.amount == 5 &&
          ((cs.findPlayer card.ownerId).bind (·.combatState)).any fun pcs =>
            pcs.piles.hand.any (·.instanceId == card.instanceId) ||
            pcs.piles.play.any (·.instanceId == card.instanceId)
      { modifyEnergyCostInCombatLate := fun ctx card c =>
          if shouldModify ctx card then Dec.zero else c
        modifyStarCost := fun ctx card c =>
          if shouldModify ctx card then Dec.zero else c
        beforeSideTurnStart := fun ctx _ _ participants =>
          if ctx.ownerId.any participants.contains then
            ctx.playerId.elim [] fun pid => [.setRelicCounter pid ctx.ref.modelId 0]
          else []
        afterCardPlayed := fun ctx s card play =>
          if s.isInProgress && !play.isAutoPlay && ctx.playerId == some card.ownerId then
            [.setRelicCounter card.ownerId ctx.ref.modelId (ctx.amount + 1)]
          else []
        afterCombatEnd := fun ctx _ =>
          ctx.playerId.elim [] fun pid => [.setRelicCounter pid ctx.ref.modelId 0] })
  , ("MUSIC_BOX", fun _ =>
      { beforeCardPlayed := fun ctx _ card _ =>
          if ctx.playerId == some card.ownerId && card.cardType == .attack &&
              !ctx.internalData.getBoolD InternalKey.musicBoxUsed &&
              (ctx.internalData.getNat? InternalKey.musicBoxCardId).isNone then
            [.updateRelicData card.ownerId ctx.ref.modelId
              [(InternalKey.musicBoxCardId, some (.nat card.instanceId))]]
          else []
        afterCardPlayedPile := fun ctx _ card _ =>
          if ctx.playerId == some card.ownerId &&
              ctx.internalData.getNat? InternalKey.musicBoxCardId == some card.instanceId then
            [ .cloneToHand card [.ethereal]
            , .run (.updateRelicData card.ownerId ctx.ref.modelId
                [(InternalKey.musicBoxUsed, some (.bool true)), (InternalKey.musicBoxCardId, none)]) ]
          else []
        beforeSideTurnStart := fun ctx _ _ participants =>
          if ctx.ownerId.any participants.contains then
            ctx.playerId.elim [] fun pid =>
              [.updateRelicData pid ctx.ref.modelId
                [(InternalKey.musicBoxUsed, none), (InternalKey.musicBoxCardId, none)]]
          else []
        afterCombatEnd := fun ctx _ =>
          ctx.playerId.elim [] fun pid =>
            [.updateRelicData pid ctx.ref.modelId
              [(InternalKey.musicBoxUsed, none), (InternalKey.musicBoxCardId, none)]] })
  , ("JEWELED_MASK", fun _ =>
      { beforeHandDraw := fun ctx _ player =>
          if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber ≤ 1) then
            [.drawFreePower player.playerId]
          else [] })
  , ("TEA_OF_DISCOURTESY", fun _ =>
      { beforeCombatStartPile := fun ctx _ =>
          match ctx.playerId with
          | some pid =>
              if ctx.amount > 0 then
                [ .generateCards pid "DAZED" .draw .random 2 (some pid)
                , .run (.setRelicCounter pid ctx.ref.modelId (ctx.amount - 1)) ]
              else []
          | none => [] })
  -- `ToastyMittens.cs:31–42`: apply Strength after the selection, even with an empty hand.
  , ("TOASTY_MITTENS", fun _ =>
      { afterPlayerTurnStartChoice := fun ctx _ p =>
          if ctx.playerId == some p.playerId then
            [.exhaustHandThen p.playerId 1
              (.applyPowerById p.creatureId (ModelId.mkPower "STRENGTH_POWER") 1 .buff true (some p.creatureId))]
          else [] })
  -- `ChoicesParadox.cs:27–49`: Retain is applied before the mandatory grid choice.
  , ("CHOICES_PARADOX", fun _ =>
      { afterPlayerTurnStartChoice := fun ctx _ p =>
          if ctx.playerId == some p.playerId && p.combatState.any (·.turnNumber == 1) then
            [.chooseDistinctCharacterCard p.playerId 5 .retain]
          else [] })
  -- `PaelsFlesh.cs:37–48`, `PrismaticGem.cs:19–26`.
  , ("PAELS_FLESH", fun _ =>
      { modifyMaxEnergy := fun ctx p amount =>
          if ctx.playerId == some p.playerId && p.combatState.any (·.turnNumber ≥ 3) then
            amount.add Dec.one
          else amount })
  , ("PRISMATIC_GEM", fun _ =>
      { modifyMaxEnergy := fun ctx p amount =>
          if ctx.playerId == some p.playerId then amount.add Dec.one else amount })
  ]

end Sts2Model.Content
