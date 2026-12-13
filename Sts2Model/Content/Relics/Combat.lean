/-
  Damage, block, draw, resource, orb, and turn-lifecycle Relic behaviors.
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Relics/*.cs`
-/
import Sts2Model.Content.Powers.Core
import Sts2Model.Catalog.TemporaryPowers

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

def resetRelicCount (ctx : ListenerCtx) : List HookEffect :=
  ctx.playerId.elim [] fun pid => [.setRelicCounter pid ctx.ref.modelId 0]

def resetParticipatingRelicCount (ctx : ListenerCtx) (participants : List CreatureId) :
    List HookEffect :=
  if ctx.ownerId.any participants.contains then resetRelicCount ctx else []

def resetTurnRelic (ctx : ListenerCtx) : List HookEffect :=
  match ctx.ref with
  | .relic pid mid => if ctx.amount > 0 then [.setRelicCounter pid mid 0] else []
  | _ => []

def turnLimitedRelic : HookBehavior :=
  { beforeSideTurnStart := fun ctx _ _ participants =>
      if ctx.ownerId.any participants.contains then resetTurnRelic ctx else []
  , afterCombatEnd := fun ctx _ => resetTurnRelic ctx }

private def selfFormingClayBehavior : HookBehavior :=
  { afterDamageReceived := fun ctx cs result _ _ =>
      if cs.isInProgress && ctx.ownerId == some result.receiverId && result.unblockedDamage > 0 then
        [.applyBuff (ModelId.mkPower "SELF_FORMING_CLAY_POWER") (Dec.ofNat 3)]
      else [] }

/-- Within combat, only the owner's actual, blockable HP loss spoils the reward. -/
private def lavaLampBehavior : HookBehavior :=
  { afterCombatRoomEntered := fun ctx _ => resetRelicCount ctx
    afterDamageReceived := fun ctx _ result _ _ =>
      if ctx.ownerId == some result.receiverId && result.unblockedDamage > 0 &&
          !result.props.unblockable && ctx.amount != 1 then
        ctx.playerId.elim [] (fun pid => [.setRelicCounter pid ctx.ref.modelId 1])
      else [] }

private def demonTongueBehavior : HookBehavior :=
  { beforeSideTurnStart := fun ctx _ _ participants => resetParticipatingRelicCount ctx participants
    afterDamageReceived := fun ctx cs result _ _ =>
      if ctx.amount ≤ 0 && result.unblockedDamage > 0 && ctx.ownerId == some result.receiverId &&
          (cs.findCreature result.receiverId).any (·.side == cs.currentSide) then
        ctx.playerId.elim [] fun pid =>
          [.setRelicCounter pid ctx.ref.modelId 1, .healReceiver result.unblockedDamage]
      else [] }

private def beatingRemnantBehavior : HookBehavior :=
  { beforeSideTurnStart := fun ctx _ _ participants => resetParticipatingRelicCount ctx participants
    modifyHpLostAfterOsty := fun ctx cs target amount _ _ _ =>
      if cs.isInProgress && ctx.ownerId == some target.id then
        Dec.min amount (Dec.sub (Dec.ofNat 20) (Dec.ofNat ctx.amount.toNat))
      else amount
    afterDamageReceived := fun ctx cs result _ _ =>
      if cs.isInProgress && ctx.ownerId == some result.receiverId && result.unblockedDamage > 0 then
        ctx.playerId.elim [] fun pid =>
          [.setRelicCounter pid ctx.ref.modelId (Int.ofNat (ctx.amount.toNat + result.unblockedDamage))]
      else [] }

private def emotionChipBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx cs player => do
      if ctx.playerId != some player.playerId ||
          !player.combatState.any (fun pcs => !pcs.orbQueue.orbs.isEmpty) then return []
      let some trigger := cs.receivedNonFullyBlockedDamageLastTurn player |
        throw s!"missing previous player turn damage history for Emotion Chip (player {player.playerId})"
      return if trigger then [.activateCountedOrbQueue player.playerId] else [] }

private def handDrillBehavior : HookBehavior :=
  { afterBlockBroken := fun ctx target breaker => do
      let owner ← ctx.ownerId
      let dealer ← breaker
      if !target.isPlayer && (dealer.id == owner || (ctx.playerId.isSome && dealer.petOwnerId == ctx.playerId)) then
        some (.applyDebuff (ModelId.mkPower "VULNERABLE_POWER") (Dec.ofNat 2) owner)
      else none }

private def twineBehavior : HookBehavior :=
  { afterArrowDislodged := fun ctx shooter _ _ =>
      if ctx.playerId == some shooter.playerId then
        some (.gainBlock shooter.creatureId (Dec.ofNat 4)) else none }

private def sturdyClampBehavior : HookBehavior :=
  { barricadeBehavior with
    afterPreventingBlockClear := fun ctx creature =>
      if ctx.ownerId == some creature.id && creature.block > 10 then some (creature.block - 10)
      else none }

private def sneckoSkullBehavior : HookBehavior :=
  { modifyPowerAmountGivenAdditive := fun ctx power giver _ _ =>
      if power.modelId == ModelId.mkPower "POISON_POWER" && giver.any (fun c => ctx.ownerId == some c.id)
      then Dec.one else Dec.zero }

/-- The two Orichalcums sample Block before Plating, then consume that sample in the normal phase. -/
def orichalcumBehavior (block : Nat) : HookBehavior :=
  { beforeSideTurnEndVeryEarly := fun ctx cs _ participants =>
      match ctx.playerId, ctx.ownerId.bind cs.findCreature with
      | some pid, some owner =>
          if participants.contains owner.id && owner.block == 0 then [.setRelicCounter pid ctx.ref.modelId 1] else []
      | _, _ => []
    beforeSideTurnEnd := fun ctx _ _ _ =>
      match ctx.playerId, ctx.ownerId with
      | some pid, some owner =>
          if ctx.amount == 1 then
            [.setRelicCounter pid ctx.ref.modelId 0, .gainBlock owner (Dec.ofNat block) BlockProps.nonCardUnpowered]
          else []
      | _, _ => []
    beforeSideTurnStart := fun ctx _ _ participants =>
      match ctx.playerId, ctx.ownerId with
      | some pid, some owner =>
          if ctx.amount == 1 && participants.contains owner then [.setRelicCounter pid ctx.ref.modelId 0] else []
      | _, _ => [] }

private def relicHandDrawBonus (bonus : Int) (maxTurn : Option Nat := none) : HookBehavior :=
  { modifyHandDraw := fun ctx player count =>
      if ctx.playerId == some player.playerId &&
          (match maxTurn with
           | none => true
           | some n => player.combatState.any (·.turnNumber ≤ n)) then
        count.add (Dec.ofInt bonus)
      else count }

private def sneckoEyeBehavior (bonus : Int) : HookBehavior :=
  { relicHandDrawBonus bonus with
    beforeCombatStart := fun ctx _ =>
      ctx.ownerId.elim [] fun owner =>
        [.applyPowerById owner (ModelId.mkPower "CONFUSED_POWER") 1 .debuff (stackType := .single)] }

private def endHandRelic (effect : CreatureId → Nat → List HookEffect) : HookBehavior :=
  { beforeSideTurnEnd := fun ctx cs _ participants =>
      match ctx.playerId.bind cs.findPlayer with
      | some owner =>
          if participants.contains owner.creatureId then
            owner.combatState.elim [] (fun pcs => effect owner.creatureId pcs.piles.hand.length)
          else []
      | none => [] }

private def lunarPastryBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.playerId, ctx.ownerId with
      | some pid, some owner => if participants.contains owner then [.gainStars pid 1] else []
      | _, _ => [] }

private def parryingShieldBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ownerId.bind cs.findCreature with
      | some owner =>
          if participants.contains owner.id && owner.block ≥ 10 then
            [.damageRandomEnemy (some owner.id) (Dec.ofNat 6) DamageProps.nonCardUnpowered]
          else []
      | none => [] }

private def strikeDummyBehavior (damage : Dec) : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props dealer source _ =>
      if props.isPoweredAttack && source.any (fun card => card.hasTag .strike &&
          (ctx.playerId == some card.ownerId || dealer.any (fun d => ctx.ownerId == some d.id))) then
        damage
      else Dec.zero }

private def vitruvianMinionBehavior : HookBehavior :=
  let multiplier := fun (ctx : ListenerCtx) (source : Option CardInstance) =>
    if source.any (fun card => ctx.playerId == some card.ownerId && card.hasTag .minion) then Dec.ofNat 2
    else Dec.one
  { modifyDamageMultiplicative := fun ctx _ _ _ _ source => multiplier ctx source
    modifyBlockMultiplicative := fun ctx _ _ _ source _ => multiplier ctx source }

/-- `RingOfTheSnake` and `BagOfPreparation` both modify only their owner's first hand draw. -/
def openingHandRelicBehavior : HookBehavior :=
  relicHandDrawBonus 2 (some 1)

/-- The owner cannot draw from ordinary effects on their own side's turn. -/
def fiddleBehavior (cs : CombatState) : HookBehavior :=
  { relicHandDrawBonus 2 with
    shouldDraw := fun ctx player fromHandDraw =>
      fromHandDraw || ctx.playerId != some player.playerId ||
        !(cs.findCreature player.creatureId).any (·.side == cs.currentSide) }

private def chemicalXBehavior : HookBehavior :=
  { modifyXValue := fun ctx card value =>
      if ctx.playerId == some card.ownerId then value + 2 else value }

def iceCreamBehavior : HookBehavior :=
  { shouldPlayerResetEnergy := fun ctx player =>
      ctx.playerId != some player.playerId ||
        !player.combatState.any (·.turnNumber != 1) }

def runicPyramidBehavior : HookBehavior :=
  { shouldFlush := fun ctx player => ctx.playerId != some player.playerId }

private def goldPlatedCablesBehavior : HookBehavior :=
  { modifyOrbPassiveTriggerCount := fun ctx player orb count =>
      if ctx.playerId == some player.playerId &&
          player.combatState.any (fun pcs => pcs.orbQueue.orbs.head?.any (·.instanceId == orb.instanceId)) then count + 1
      else count }

private def reptileTrinketBehavior : HookBehavior :=
  { afterPotionUsed := fun ctx cs drinker _ _ =>
      if cs.isInProgress && ctx.playerId == some drinker then
        ctx.ownerId.elim [] fun owner => [.applyPowerById owner (ModelId.mkPower "REPTILE_TRINKET_POWER") 3]
      else [] }

private def tungstenRodBehavior : HookBehavior :=
  { modifyHpLostAfterOsty := fun ctx _ target amount _ _ _ =>
      if ctx.ownerId == some target.id then Dec.maxZero (Dec.sub amount Dec.one) else amount }

private def metronomeBehavior : HookBehavior :=
  let reset := fun (ctx : ListenerCtx) =>
    match ctx.ref with
    | .relic pid mid => if ctx.amount != 0 then [.setRelicCounter pid mid 0] else []
    | _ => []
  { afterCombatRoomEntered := fun ctx _ => reset ctx
  , afterCombatEnd := fun ctx _ => reset ctx
  , afterOrbChanneledRelic := fun ctx _ pid _ =>
      if ctx.playerId != some pid then none
      else
        let counter := max ctx.amount 0 + 1
        some (counter, if counter == 7 then Dec.ofNat 30 else Dec.zero) }

private def thumbscrewBehavior : HookBehavior :=
  { modifyAttackHitCount := fun ctx source count =>
      if count > 1 && source.any (fun card => card.cardType == .attack && ctx.playerId == some card.ownerId)
      then count + 1 else count }

private def pocketwatchBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx cs card _ =>
      if cs.isInProgress && ctx.playerId == some card.ownerId then
        [.setRelicCounter card.ownerId ctx.ref.modelId (ctx.amount.toNat + 1)]
      else []
    beforeSideTurnStart := fun ctx _ _ participants =>
      if ctx.ownerId.any participants.contains then
        ctx.playerId.elim [] fun pid =>
          let lastTurn := ctx.amount.toNat
          [ .setRelicCounter pid ctx.ref.modelId 0
          , .updateRelicData pid ctx.ref.modelId
              [(InternalKey.pocketwatchPlayedLastTurn, if lastTurn == 0 then none else some (.nat lastTurn))] ]
      else []
    modifyHandDraw := fun ctx player count =>
      if ctx.playerId == some player.playerId &&
          ctx.internalData.getNatD InternalKey.pocketwatchPlayedLastTurn 0 ≤ 3 &&
          player.combatState.any (·.turnNumber > 1) then count.add (Dec.ofNat 3)
      else count
    afterCombatEnd := fun ctx _ =>
      ctx.playerId.elim [] fun pid =>
        [ .setRelicCounter pid ctx.ref.modelId 0
        , .updateRelicData pid ctx.ref.modelId [(InternalKey.pocketwatchPlayedLastTurn, none)] ] }

def brimstoneBehavior : HookBehavior :=
  { afterSideTurnStart := fun ctx cs _ participants =>
      match ctx.ownerId.bind cs.findCreature with
      | some owner =>
          if participants.contains owner.id then
            [.applyPowerById owner.id (ModelId.mkPower "STRENGTH_POWER") 2 .buff true (some owner.id)] ++
              ((cs.getOpponentsOf owner.side).filter Creature.isAlive).map fun opp =>
                .applyPowerById opp.id (ModelId.mkPower "STRENGTH_POWER") 1 .buff true none
          else []
      | none => [] }

private def redSkullDelta (ctx : ListenerCtx) (cs : CombatState) :
    Option (CreatureId × PlayerId × Int × Option InternalVal) := do
  let oid ← ctx.ownerId
  let pid ← ctx.playerId
  let owner ← cs.findCreature oid
  let aboveHalf := Dec.mul (Dec.ofNat owner.maxHp) (Dec.ofScaled 5 1) < Dec.ofNat owner.currentHp
  let applied := ctx.internalData.getBoolD InternalKey.redSkullStrengthApplied false
  if aboveHalf && applied then
    some (oid, pid, -3, none)
  else if !aboveHalf && !applied then
    some (oid, pid, 3, some (.bool true))
  else none

def redSkullBehavior : HookBehavior :=
  let strId := ModelId.mkPower "STRENGTH_POWER"
  { afterCombatRoomEntered := fun ctx cs =>
      match redSkullDelta ctx cs with
      | some (oid, pid, amt, nextVal) =>
          [ .applyPowerById oid strId amt .buff true (some oid)
          , .updateRelicData pid ctx.ref.modelId [(InternalKey.redSkullStrengthApplied, nextVal)] ]
      | none => []
    afterCurrentHpChanged := fun ctx cs _ _ =>
      if !cs.isInProgress then []
      else match redSkullDelta ctx cs with
      | some (oid, pid, amt, nextVal) =>
          [ .applyPowerById oid strId amt .buff true (some oid)
          , .updateRelicData pid ctx.ref.modelId [(InternalKey.redSkullStrengthApplied, nextVal)] ]
      | none => []
    afterCombatEnd := fun ctx _ =>
      if ctx.internalData.getBoolD InternalKey.redSkullStrengthApplied false then
        ctx.playerId.elim [] fun pid =>
          [.updateRelicData pid ctx.ref.modelId [(InternalKey.redSkullStrengthApplied, none)]]
      else [] }

def ruinedHelmetBehavior : HookBehavior :=
  { tryModifyPowerAmountReceived := fun ctx pow target amt _ =>
      if pow.modelId == ModelId.mkPower "STRENGTH_POWER" && ctx.ownerId == some target.id &&
          Dec.zero < amt && !ctx.internalData.getBoolD InternalKey.ruinedHelmetUsed false then
        (true, Dec.mul amt (Dec.ofNat 2))
      else (false, amt)
    afterModifyingPowerAmountReceived := fun ctx _ =>
      ctx.playerId.map fun pid =>
        .updateRelicData pid ctx.ref.modelId [(InternalKey.ruinedHelmetUsed, some (.bool true))]
    afterCombatEnd := fun ctx _ =>
      if ctx.internalData.getBoolD InternalKey.ruinedHelmetUsed false then
        ctx.playerId.elim [] fun pid =>
          [.updateRelicData pid ctx.ref.modelId [(InternalKey.ruinedHelmetUsed, none)]]
      else [] }

def bookRepairKnifeBehavior : HookBehavior :=
  { afterDiedToDoom := fun ctx _ creatures =>
      let count := creatures.countP fun (c, fatal) => c.side == .enemy && fatal
      if count == 0 then []
      else ctx.ownerId.elim [] fun owner => [.heal owner (Dec.ofNat (3 * count))] }

def undyingSigilBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props dealer _ =>
      match ctx.ownerId, target, dealer with
      | some owner, some t, some d =>
          if props.isPoweredAttack && t.id == owner && d.id != owner &&
              (d.currentHp : Int) ≤ d.getPowerAmount (ModelId.mkPower "DOOM_POWER") then
            Dec.ofScaled 5 1
          else Dec.one
      | _, _, _ => Dec.one }

private def happyFlowerBehavior (period : Nat) : HookBehavior :=
  { afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ownerId, ctx.playerId with
      | some owner, some pid =>
          if !participants.contains owner then []
          else
            let next := (ctx.amount.toNat + 1) % period
            if next == 0 then
              [.setRelicCounter pid ctx.ref.modelId 0, .gainEnergy pid 1]
            else [.setRelicCounter pid ctx.ref.modelId next]
      | _, _ => [] }

def lizardTailBehavior : HookBehavior :=
  { shouldDieLate := fun ctx c =>
      if ctx.ownerId == some c.id && !ctx.internalData.getBoolD InternalKey.lizardTailUsed false then
        false
      else true
    afterPreventingDeath := fun ctx _ c =>
      if ctx.ownerId == some c.id && !ctx.internalData.getBoolD InternalKey.lizardTailUsed false then
        ctx.playerId.map fun pid =>
          .markRelicUsedAndHealMaxHpPercent pid ctx.ref.modelId InternalKey.lizardTailUsed (Dec.ofNat 50) Dec.one
      else none }

private def centennialPuzzleBehavior : HookBehavior :=
  { afterDamageReceived := fun ctx cs result _ _ =>
      if cs.isInProgress && ctx.ownerId == some result.receiverId && result.unblockedDamage > 0 &&
          !ctx.internalData.getBoolD InternalKey.centennialPuzzleUsed false then
        ctx.playerId.elim [] fun pid =>
          [ .updateRelicData pid ctx.ref.modelId [(InternalKey.centennialPuzzleUsed, some (.bool true))]
          , .drawCards pid 3 ]
      else []
    afterCombatEnd := fun ctx _ =>
      ctx.playerId.elim [] fun pid =>
        [.updateRelicData pid ctx.ref.modelId [(InternalKey.centennialPuzzleUsed, none)]] }

private def gremlinHornBehavior : HookBehavior :=
  { afterDeath := fun ctx cs dead _ _ =>
      if (ctx.ownerId.bind cs.findCreature).any (fun owner => dead.side != owner.side) then
        ctx.playerId.elim [] fun pid => [.gainEnergy pid 1, .drawCards pid 1]
      else [] }

def miniatureCannonBehavior : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props dealer cardSource _ =>
      if !props.isPoweredAttack then Dec.zero
      else match cardSource with
      | none => Dec.zero
      | some card =>
          if card.upgradeLevel > 0 &&
              (dealer.any (fun d => ctx.ownerId == some d.id) || ctx.playerId == some card.ownerId) then
            Dec.ofNat 3
          else Dec.zero }

def mysticLighterBehavior : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props _ cardSource _ =>
      if !props.isPoweredAttack then Dec.zero
      else match cardSource with
      | none => Dec.zero
      | some card =>
          if card.enchantment.isSome && ctx.playerId == some card.ownerId then Dec.ofNat 9 else Dec.zero }

def unsettlingLampBehavior : HookBehavior :=
  let reset (ctx : ListenerCtx) : List HookEffect :=
    ctx.playerId.elim [] fun pid =>
      [.updateRelicData pid ctx.ref.modelId
        [ (InternalKey.unsettlingLampCardId, none)
        , (InternalKey.unsettlingLampDoubledPowers, none)
        , (InternalKey.unsettlingLampFinished, none) ]]
  { beforeCombatStart := fun ctx _ => reset ctx
    afterCombatEnd := fun ctx _ => reset ctx
    beforePowerAmountChanged := fun ctx power amount target applier cardSource =>
      if (ctx.internalData.getNat? InternalKey.unsettlingLampCardId).isSome ||
          ctx.internalData.getBoolD InternalKey.unsettlingLampFinished false then []
      else match cardSource with
      | none => []
      | some card =>
          if !applier.any (fun a => ctx.ownerId == some a.id) ||
              applier.any (fun a => target.side == a.side) ||
              power.getTypeForAmount amount.truncate != .debuff ||
              target.hasPower (ModelId.mkPower "ARTIFACT_POWER") then []
          else
            let doubled := ctx.internalData.getStrListD InternalKey.unsettlingLampDoubledPowers []
            [ (InternalKey.unsettlingLampCardId, some (.nat card.instanceId))
            , (InternalKey.unsettlingLampDoubledPowers, some (.strList (doubled ++ [power.modelId.entry]))) ]
    modifyPowerAmountGivenMultiplicative := fun ctx power _ amount _ cardSource =>
      match ctx.internalData.getNat? InternalKey.unsettlingLampCardId with
      | none => Dec.one
      | some cid =>
          if cardSource.map (·.instanceId) != some cid ||
              ctx.internalData.getBoolD InternalKey.unsettlingLampFinished false ||
              power.getTypeForAmount amount.truncate != .debuff then Dec.one
          else
            let doubled := ctx.internalData.getStrListD InternalKey.unsettlingLampDoubledPowers []
            let linkedToDoubled := doubled.any fun src =>
              match Sts2Model.Catalog.temporaryPowerLink src with
              | some (linked, _) => linked == power.modelId.entry
              | none => false
            if linkedToDoubled then Dec.one else Dec.ofNat 2
    afterCardPlayed := fun ctx _ card _ =>
      if ctx.internalData.getNat? InternalKey.unsettlingLampCardId == some card.instanceId &&
          !ctx.internalData.getBoolD InternalKey.unsettlingLampFinished false then
        ctx.playerId.elim [] fun pid =>
          [.updateRelicData pid ctx.ref.modelId [(InternalKey.unsettlingLampFinished, some (.bool true))]]
      else [] }

def vambraceBehavior : HookBehavior :=
  let reset (ctx : ListenerCtx) : List HookEffect :=
    ctx.playerId.elim [] fun pid =>
      [.updateRelicData pid ctx.ref.modelId
        [(InternalKey.vambraceCardId, none), (InternalKey.vambraceUsed, none)]]
  { beforeCombatStart := fun ctx _ => reset ctx
    afterCombatEnd := fun ctx _ => reset ctx
    modifyBlockMultiplicative := fun ctx _ _ props cardSource _ =>
      if !props.isCardOrMonsterMove then Dec.one
      else match cardSource with
      | none => Dec.one
      | some card =>
          let matchesCard := match ctx.internalData.getNat? InternalKey.vambraceCardId with
            | none => true
            | some cid => cid == card.instanceId
          if ctx.playerId == some card.ownerId &&
              !ctx.internalData.getBoolD InternalKey.vambraceUsed false &&
              matchesCard then
            Dec.ofNat 2
          else Dec.one
    afterModifyingBlockAmount := fun _ modifiedAmount cardSource _ =>
      if !(Dec.zero < modifiedAmount) then []
      else match cardSource with
      | none => []
      | some card => [(InternalKey.vambraceCardId, some (.nat card.instanceId))]
    afterCardPlayed := fun ctx _ card _ =>
      if ctx.playerId == some card.ownerId &&
          ctx.internalData.getNat? InternalKey.vambraceCardId == some card.instanceId &&
          !ctx.internalData.getBoolD InternalKey.vambraceUsed false then
        [.updateRelicData card.ownerId ctx.ref.modelId [(InternalKey.vambraceUsed, some (.bool true))]]
      else [] }

def beltBuckleHasNoPotions (cs : CombatState) (pid : PlayerId) : Bool :=
  (cs.findPlayer pid).any fun p => !p.potions.any Option.isSome

def beltBuckleBehavior : HookBehavior :=
  let applyDex (pid : PlayerId) (cid : CreatureId) (mid : ModelId) : List HookEffect :=
    [ .updateRelicData pid mid [(InternalKey.beltBuckleApplied, some (.bool true))]
    , .applyPowerById cid (ModelId.mkPower "DEXTERITY_POWER") 2 .buff true none ]
  let removeDex (pid : PlayerId) (cid : CreatureId) (mid : ModelId) : List HookEffect :=
    [ .updateRelicData pid mid [(InternalKey.beltBuckleApplied, none)]
    , .applyPowerById cid (ModelId.mkPower "DEXTERITY_POWER") (-2) .buff true none ]
  { beforeCombatStart := fun ctx cs =>
      match ctx.playerId, ctx.ownerId with
      | some pid, some cid =>
          if beltBuckleHasNoPotions cs pid then applyDex pid cid ctx.ref.modelId
          else [.updateRelicData pid ctx.ref.modelId [(InternalKey.beltBuckleApplied, none)]]
      | _, _ => []
    afterCombatVictory := fun ctx _ =>
      ctx.playerId.elim [] fun pid =>
        [.updateRelicData pid ctx.ref.modelId [(InternalKey.beltBuckleApplied, none)]]
    afterPotionProcured := fun ctx cs pid _ =>
      match ctx.playerId, ctx.ownerId with
      | some ownerPid, some cid =>
          if cs.isInProgress && pid == ownerPid && !beltBuckleHasNoPotions cs ownerPid &&
              ctx.internalData.getBoolD InternalKey.beltBuckleApplied false then
            removeDex ownerPid cid ctx.ref.modelId
          else []
      | _, _ => []
    afterPotionUsed := fun ctx cs pid _ _ =>
      match ctx.playerId, ctx.ownerId with
      | some ownerPid, some cid =>
          if cs.isInProgress && pid == ownerPid && beltBuckleHasNoPotions cs ownerPid &&
              !ctx.internalData.getBoolD InternalKey.beltBuckleApplied false then
            applyDex ownerPid cid ctx.ref.modelId
          else []
      | _, _ => []
    afterPotionDiscarded := fun ctx cs pid _ =>
      match ctx.playerId, ctx.ownerId with
      | some ownerPid, some cid =>
          if cs.isInProgress && pid == ownerPid && beltBuckleHasNoPotions cs ownerPid &&
              !ctx.internalData.getBoolD InternalKey.beltBuckleApplied false then
            applyDex ownerPid cid ctx.ref.modelId
          else []
      | _, _ => [] }

def stoneCalendarBehavior : HookBehavior :=
  { beforeSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ownerId, ctx.playerId.bind cs.findPlayer with
      | some cid, some p =>
          if participants.contains cid && p.combatState.any (·.turnNumber == 7) then
            [.damageEnemies cid (Dec.ofNat 52) DamageProps.nonCardUnpowered]
          else []
      | _, _ => [] }

def bowlerHatBehavior : HookBehavior :=
  { modifyGoldGained := fun ctx player amount =>
      if ctx.playerId == some player.playerId then amount.mul (Dec.ofScaled 125 2) else amount }

def dragonFruitBehavior : HookBehavior :=
  { afterGoldGained := fun ctx cs player =>
      if ctx.playerId == some player.playerId &&
          (cs.findCreature player.creatureId).any Creature.isAlive then
        [.gainMaxHp player.creatureId Dec.one]
      else [] }

private def ancientEnergyBonus : HookBehavior :=
  { modifyMaxEnergy := fun ctx player amount =>
      if ctx.playerId == some player.playerId then amount.add Dec.one else amount }

private def velvetChokerBehavior : HookBehavior :=
  { ancientEnergyBonus with
    shouldPlay := fun ctx cs card _ =>
      if !cs.isInProgress || ctx.playerId != some card.ownerId then true
      else
        let started := cs.history.countP fun
          | .cardPlayStarted turn play _ => play.playerId == card.ownerId && cs.matchesTurnStamp turn
          | _ => false
        started < 6 }

def combatRelicEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("SELF_FORMING_CLAY", fun _ => selfFormingClayBehavior)
  , ("LAVA_LAMP", fun _ => lavaLampBehavior)
  , ("DEMON_TONGUE", fun _ => demonTongueBehavior)
  , ("BEATING_REMNANT", fun _ => beatingRemnantBehavior)
  , ("EMOTION_CHIP", fun _ => emotionChipBehavior)
  , ("HAND_DRILL", fun _ => handDrillBehavior)
  , ("TWINE", fun _ => twineBehavior)
  , ("STURDY_CLAMP", fun _ => sturdyClampBehavior)
  , ("SNECKO_SKULL", fun _ => sneckoSkullBehavior)
  , ("ORICHALCUM", fun _ => orichalcumBehavior 6)
  , ("FAKE_ORICHALCUM", fun _ => orichalcumBehavior 3)
  , ("SNECKO_EYE", fun _ => sneckoEyeBehavior 2)
  , ("FAKE_SNECKO_EYE", fun _ => sneckoEyeBehavior 0)
  , ("CLOAK_CLASP", fun _ => endHandRelic fun owner count =>
      if count > 0 then [.gainBlock owner (Dec.ofNat count) BlockProps.nonCardUnpowered] else [])
  , ("SCREAMING_FLAGON", fun _ => endHandRelic fun owner count =>
      if count == 0 then [.damageEnemies owner (Dec.ofNat 20) DamageProps.nonCardUnpowered] else [])
  , ("OBSIDIAN_VICE", fun _ => endHandRelic fun owner count =>
      if count > 0 then [.damageRandomEnemy (some owner) (Dec.ofNat count) DamageProps.nonCardUnpowered] else [])
  , ("LUNAR_PASTRY", fun _ => lunarPastryBehavior)
  , ("PARRYING_SHIELD", fun _ => parryingShieldBehavior)
  , ("STRIKE_DUMMY", fun _ => strikeDummyBehavior (Dec.ofNat 3))
  , ("FAKE_STRIKE_DUMMY", fun _ => strikeDummyBehavior Dec.one)
  , ("VITRUVIAN_MINION", fun _ => vitruvianMinionBehavior)
  , ("RING_OF_THE_SNAKE", fun _ => openingHandRelicBehavior)
  , ("BAG_OF_PREPARATION", fun _ => openingHandRelicBehavior)
  , ("RING_OF_THE_DRAKE", fun _ => relicHandDrawBonus 2 (some 3))
  , ("PAELS_BLOOD", fun _ => relicHandDrawBonus 1)
  , ("FIDDLE", fiddleBehavior)
  , ("CHEMICAL_X", fun _ => chemicalXBehavior)
  , ("ICE_CREAM", fun _ => iceCreamBehavior)
  , ("RUNIC_PYRAMID", fun _ => runicPyramidBehavior)
  , ("GOLD_PLATED_CABLES", fun _ => goldPlatedCablesBehavior)
  , ("REPTILE_TRINKET", fun _ => reptileTrinketBehavior)
  , ("TUNGSTEN_ROD", fun _ => tungstenRodBehavior)
  , ("METRONOME", fun _ => metronomeBehavior)
  , ("THUMBSCREW", fun _ => thumbscrewBehavior)
  , ("POCKETWATCH", fun _ => pocketwatchBehavior)
  , ("BRIMSTONE", fun _ => brimstoneBehavior)
  , ("PAPER_PHROG", fun _ => HookBehavior.neutral) -- ModifyVulnerableMultiplier in Powers/Core.lean:vulnerableBehavior
  , ("PAPER_KRANE", fun _ => HookBehavior.neutral) -- ModifyWeakMultiplier in Powers/Core.lean:weakBehavior
  , ("RED_SKULL", fun _ => redSkullBehavior)
  , ("RUINED_HELMET", fun _ => ruinedHelmetBehavior)
  , ("BOOK_REPAIR_KNIFE", fun _ => bookRepairKnifeBehavior)
  , ("UNDYING_SIGIL", fun _ => undyingSigilBehavior)
  , ("HAPPY_FLOWER", fun _ => happyFlowerBehavior 3)
  , ("FAKE_HAPPY_FLOWER", fun _ => happyFlowerBehavior 5)
  , ("LIZARD_TAIL", fun _ => lizardTailBehavior)
  , ("CENTENNIAL_PUZZLE", fun _ => centennialPuzzleBehavior)
  , ("GREMLIN_HORN", fun _ => gremlinHornBehavior)
  , ("MINIATURE_CANNON", fun _ => miniatureCannonBehavior)
  , ("MYSTIC_LIGHTER", fun _ => mysticLighterBehavior)
  , ("UNSETTLING_LAMP", fun _ => unsettlingLampBehavior)
  , ("VAMBRACE", fun _ => vambraceBehavior)
  , ("BELT_BUCKLE", fun _ => beltBuckleBehavior)
  , ("STONE_CALENDAR", fun _ => stoneCalendarBehavior)
  , ("BOWLER_HAT", fun _ => bowlerHatBehavior)
  , ("DRAGON_FRUIT", fun _ => dragonFruitBehavior)
  , ("ECTOPLASM", fun _ =>
      { ancientEnergyBonus with
        modifyGoldGained := fun ctx player amount =>
          if ctx.playerId == some player.playerId then Dec.zero else amount })
  , ("SPIKED_GAUNTLETS", fun _ =>
      { ancientEnergyBonus with
        modifyEnergyCostInCombat := fun ctx card amount =>
          if ctx.playerId == some card.ownerId && card.cardType == .power then amount.add Dec.one else amount })
  , ("VELVET_CHOKER", fun _ => velvetChokerBehavior)
  , ("BLOOD_SOAKED_ROSE", fun _ => ancientEnergyBonus)
  , ("SOZU", fun _ =>
      { ancientEnergyBonus with shouldProcurePotion := fun ctx _ _ p => ctx.playerId != some p.playerId })
  ]

end Sts2Model.Content
