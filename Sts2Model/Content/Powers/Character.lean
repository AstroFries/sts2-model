/-
  Character-specific and mechanic-coupled Power behaviors
  (Necrobinder Osty/Soul, Regent Stars, Fool Arrows/Melody/Stretch).
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/*.cs`
-/
import Sts2Model.Content.Powers.Combat
import Sts2Model.Mechanics.Necrobinder
import Sts2Model.Mechanics.Fool
import Sts2Model.Mechanics.Melody

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Mechanics

/-- `NecroMasteryPower.AfterCurrentHpChanged`: only its owner's Osty, including lethal damage. -/
def necroMasteryBehavior : HookBehavior :=
  { afterHpLostDamageEnemies := fun ctx cs pet lost => do
      if lost == 0 || pet.modelId != ostyMonsterModelId || ctx.amount <= 0 then none else do
        let owner ← ctx.ownerId
        let player ← pet.petOwnerId.bind cs.findPlayer
        if player.creatureId == owner then some (owner, (Dec.ofNat lost).mul (Dec.ofInt ctx.amount))
        else none }

def sicEmBehavior : HookBehavior :=
  { afterDamageGiven := fun ctx cs result dealer _ => do
      let .power owner iid _ := ctx.ref | none
      if result.receiverId != owner then none else do
        let osty ← dealer.bind cs.findCreature
        if osty.modelId != ostyMonsterModelId then none else do
          let player ← osty.petOwnerId.bind cs.findPlayer
          let target ← cs.findCreature owner
          let power ← target.powers.find? (·.instanceId == iid)
          if power.applierId == some player.creatureId then
            some (.summonExistingPet osty.id (Dec.ofInt power.amount))
          else none
    afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
      | _ => [] }

/-- `DieForYouPower`: redirects powered hits to living Osty. Its registered
    `ShouldAllowHitting` also rejects a dead target, even one other than Osty. -/
def dieForYouBehavior (cs : CombatState) : HookBehavior :=
  { modifyUnblockedDamageTarget := fun ctx curTarget _amt props _dealer =>
      match ctx.ownerId |>.bind cs.findCreature with
      | none => curTarget
      | some osty =>
          match osty.petOwnerId |>.bind cs.findPlayer with
          | none => curTarget
          | some petOwner =>
              if curTarget != petOwner.creatureId then curTarget
              else if osty.isDead then curTarget
              else if !props.isPoweredAttack then curTarget
              else osty.id
  , shouldAllowHitting := fun _ target => target.isAlive
  , shouldPowerBeRemovedOnDeath := fun _ _ => false }

private def afterOwnerSoul (effect : ListenerCtx → PlayerId → HookEffect) : HookBehavior :=
  { afterCardPlayed := fun ctx cs card _ =>
      if card.modelId == ModelId.mkCard "SOUL" &&
          (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then
        [effect ctx card.ownerId]
      else [] }

private def childOfTheStarsBehavior : HookBehavior :=
  { afterStarsSpent := fun ctx player amount =>
      if amount > 0 && ctx.ownerId == some player.creatureId then
        [.gainBlock player.creatureId (Dec.ofInt (ctx.amount * Int.ofNat amount)) BlockProps.nonCardUnpowered]
      else [] }

def stretchPowerId : ModelId := ModelId.mkPower "STRETCH_POWER"

def stretchMatchesPlay (bound : StretchPlay) (play : CardPlay) : Bool :=
  bound.cardId == play.cardId && bound.playIndex == play.playIndex

private def qualifiesForStretch (card : CardInstance) : Bool :=
  card.gainsBlock || card.enchantment.any (·.onPlayBlock.isSome)

def stretchBehavior (cs : CombatState) : HookBehavior :=
  { beforeCardPlayed := fun ctx state card play =>
      match ctx.ref with
      | .power owner id _ =>
          if (StretchPlay.fromData ctx.internalData).isNone && qualifiesForStretch card &&
              (state.findPlayer play.playerId).any (·.creatureId == owner) then
            [.updatePowerData owner id (StretchPlay.toPatches (some ⟨play.cardId, play.playIndex, ctx.amount, false⟩))]
          else []
      | _ => []
    modifyBlockAdditive := fun ctx _ _ props source play =>
      if !props.isPoweredCardOrMonsterMoveBlock then Dec.zero else
      match source with
      | none => Dec.zero
      | some card =>
          let owner := (cs.findPlayer card.ownerId).map (·.creatureId)
          if owner != ctx.ownerId then Dec.zero else
          let eligible := match play, StretchPlay.fromData ctx.internalData with
            | none, none => qualifiesForStretch card
            | some active, some bound => stretchMatchesPlay bound active && active.playerId == card.ownerId
            | _, _ => false
          if eligible then Dec.ofInt ctx.amount else Dec.zero
    afterModifyBlockForPlay := fun ctx play =>
      match StretchPlay.fromData ctx.internalData with
      | some bound =>
          if stretchMatchesPlay bound play && !bound.used then
            StretchPlay.toPatches (some { bound with used := true })
          else []
      | none => []
    afterCardPlayed := fun ctx _ _ play =>
      match ctx.ref, StretchPlay.fromData ctx.internalData with
      | .power owner id _, some bound =>
          if !stretchMatchesPlay bound play then [] else
          let clear := HookEffect.updatePowerData owner id (StretchPlay.toPatches none)
          if bound.used then [clear, .modifyPowerAmount owner id (-bound.startedAmount)] else [clear]
      | _, _ => [] }

private def impaledBehavior : HookBehavior :=
  { afterDamageReceived := fun ctx cs result dealer _ =>
      let effect : Option DamageReceivedEffect := do
        if !result.props.isPoweredAttack then none else
        let .power target id _ := ctx.ref | none
        if target != result.receiverId then none else
        let applier ← dealer
        let power ← (cs.findCreature target).bind (fun c => c.powers.find? (·.instanceId == id))
        if power.applierId == some applier then some (.impaledHit id) else none
      effect.toList }

private def coveringFireBehavior : HookBehavior :=
  { afterArrowShot := fun ctx cs shooter _ source =>
      if source.isNone || ctx.ownerId != some shooter.creatureId then []
      else match cs.findCreature shooter.creatureId with
        | none => []
        | some owner =>
            (cs.getTeammatesOf owner.side).filterMap fun ally =>
              if ally.isAlive && ally.isPlayer && ally.id != owner.id then
                some (.gainBlock ally.id (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered)
              else none }

private def explosiveArrowsBehavior : HookBehavior :=
  { afterArrowImpaled := fun ctx shooter =>
      if ctx.ownerId == some shooter.creatureId then
        [.damageEnemies shooter.creatureId (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered] else [] }

private def yahBehavior : HookBehavior :=
  { afterArrowDislodged := fun ctx shooter _ _ =>
      match ctx.ref with
      | .power owner id _ =>
          if owner == shooter.creatureId then some (.triggerYah owner id shooter.playerId (Dec.ofInt ctx.amount))
          else none
      | _ => none
  , beforeSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner id _ =>
          if participants.contains owner then [.updatePowerData owner id [(InternalKey.yahTriggered, none)]] else []
      | _ => [] }

private def aimBehavior : HookBehavior :=
  { modifyDamageAdditive := fun ctx _ _ props dealer source _ =>
      if props.isPoweredAttack && props.fromArrow && dealer.any (fun c => ctx.ownerId == some c.id) &&
          matchesAttackSource ctx source then
        Dec.ofInt (if source.any (fun c => c.modelId == ModelId.mkCard "HEAVY_SHOT") then 2 * ctx.amount else ctx.amount)
      else Dec.zero }

private def quietusBehavior : HookBehavior :=
  { afterArrowShot := fun ctx _ shooter slot source =>
      if ctx.ownerId != some shooter.creatureId || source.isNone then []
      else slot.elim [] (fun idx => [.markArrowForDestruction shooter.playerId idx])
  , modifyDamageMultiplicative := fun ctx _ _ props dealer source =>
      if props.isPoweredAttack && props.fromArrow && dealer.any (fun c => ctx.ownerId == some c.id) &&
          matchesAttackSource ctx source then
        Dec.ofInt ctx.amount
      else Dec.one
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner id _ => if participants.contains owner then [.removePower owner id] else []
      | _ => [] }

private def arrowPercentDamageBehavior (atTarget : Bool) : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props dealer _ =>
      let creature := if atTarget then target else dealer
      if props.isPoweredAttack && props.fromArrow && creature.any (fun c => ctx.ownerId == some c.id) then
        Dec.ofScaled (100 + ctx.amount) 2
      else Dec.one
  , afterSideTurnEnd := fun ctx _ side _ =>
      match ctx.ref with
      | .power owner id _ => if atTarget && side == .player then [.removePower owner id] else []
      | _ => [] }

private def freeCardApplies (onlyType : Option CardType) (cs : CombatState) (ctx : ListenerCtx)
    (card : CardInstance) : Bool :=
  onlyType.all (· == card.cardType) &&
  (cs.findPlayer card.ownerId).any fun p =>
    ctx.ownerId == some p.creatureId && p.combatState.any fun pcs =>
      pcs.piles.hand.any (·.instanceId == card.instanceId) ||
        pcs.piles.play.any (·.instanceId == card.instanceId)

private def freeCardBehavior (onlyType : Option CardType := none) (cs : CombatState) : HookBehavior :=
  { modifyEnergyCostInCombatLate := fun ctx card amount =>
      if freeCardApplies onlyType cs ctx card then Dec.zero else amount
    beforeCardPlayed := fun ctx state card _ =>
      match ctx.ref with
      | .power owner id _ =>
          if freeCardApplies onlyType state ctx card then [.modifyPowerAmount owner id (-1)] else []
      | _ => [] }

private def removeAtOwnerTurnEnd (ctx : ListenerCtx) (participants : List CreatureId) : List HookEffect :=
  match ctx.ref with
  | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
  | _ => []

private def capturePlayAmountBehavior
    (shouldCapture : ListenerCtx → CombatState → CardInstance → Bool)
    (onTriggered : CreatureId → Int → HookEffect) : HookBehavior :=
  { captureBeforeCardPlayed := fun ctx cs card =>
      if shouldCapture ctx cs card then some ctx.amount else none
  , afterCardPlayed := fun ctx _ _ play =>
      match ctx.ref with
      | .power owner id _ =>
          match play.capturedPowerAmounts.find? (·.1 == id) with
          | some (_, amount) => if amount > 0 then [onTriggered owner amount] else []
          | none => []
      | _ => [] }

private def nightmareBehavior : HookBehavior :=
  { beforeHandDraw := fun ctx _ player =>
      if ctx.ownerId != some player.creatureId then []
      else match ctx.ref with
        | .power owner iid _ =>
            match ctx.storedCard with
            | some stored => [.cloneStoredCard stored ctx.amount.toNat .hand .bottom, .removePower owner iid]
            | none => [.removePower owner iid]
        | _ => [] }

private def flankingBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props dealer _ =>
      if target.any (fun t => ctx.ownerId == some t.id) && props.isPoweredAttack &&
          dealer.map (·.id) != ctx.applierId then
        Dec.ofInt ctx.amount
      else Dec.one
  , afterSideTurnEnd := fun ctx _ _ participants => removeAtOwnerTurnEnd ctx participants }

private def infiniteBladesBehavior : HookBehavior :=
  { beforeHandDraw := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.generateBatch [("SHIV", ctx.amount.toNat)] .hand .bottom true]
      else [] }

private def phantomBladesBehavior (cs : CombatState) : HookBehavior :=
  { tryModifyKeywordsInCombat := fun ctx state card =>
      if card.hasTag .shiv &&
          (state.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then
        [.retain]
      else []
  , modifyDamageAdditive := fun ctx _ _ props dealer cardSource _ =>
      if !props.isPoweredAttack || !cardSource.any (·.hasTag .shiv) ||
          !dealer.any (fun d => ctx.ownerId == some d.id) then
        Dec.zero
      else
        let playedShiv := cs.history.any fun
          | .cardPlayFinished turn play tags _ _ =>
              (cs.findPlayer play.playerId).any (fun p => ctx.ownerId == some p.creatureId) &&
                tags.contains .shiv && cs.matchesTurnStamp turn
          | _ => false
        if playedShiv then Dec.zero else Dec.ofInt ctx.amount }

private def serpentFormBehavior : HookBehavior :=
  capturePlayAmountBehavior
    (fun ctx cs card => (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId))
    (fun owner amount => .damageRandomEnemy (some owner) (Dec.ofInt amount) DamageProps.nonCardUnpowered)

private def shadowmeldBehavior : HookBehavior :=
  { modifyBlockMultiplicative := fun ctx target _ _ _ _ =>
      if ctx.ownerId == some target.id && ctx.amount > 0 then Dec.ofNat (2 ^ ctx.amount.toNat) else Dec.one
  , afterSideTurnEnd := fun ctx _ _ participants => removeAtOwnerTurnEnd ctx participants }

private def strangleBehavior : HookBehavior :=
  let base := capturePlayAmountBehavior
    (fun ctx cs card => (cs.findPlayer card.ownerId).any (fun p => ctx.applierId == some p.creatureId))
    (fun owner amount => .dealDamage none owner (Dec.ofInt amount) DamageProps.nonCardHpLoss)
  { base with afterSideTurnEnd := fun ctx _ _ participants => removeAtOwnerTurnEnd ctx participants }

private def toolsOfTheTradeBehavior : HookBehavior :=
  { modifyHandDraw := fun ctx player count =>
      if ctx.ownerId == some player.creatureId then Dec.add count (Dec.ofInt ctx.amount) else count
  , afterPlayerTurnStart := fun ctx _ player =>
      if ctx.ownerId != some player.creatureId then pure []
      else
        let hand := (player.combatState.map (·.piles.hand)).getD []
        if hand.isEmpty then pure []
        else if hand.length ≤ ctx.amount.toNat && !hand.any (·.isSlyThisTurn) then
          pure [.discardHandCards player.playerId (hand.map (·.instanceId))]
        else
          .error "Tools of the Trade turn-start discard requires interactive card choice" }

private def trackingBehavior (cs : CombatState) : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props dealer cardSource =>
      let ownerMatches := dealer.any fun d =>
        ctx.ownerId == some d.id ||
          (d.petOwnerId.isSome && (ctx.ownerId.bind cs.findCreature).bind (·.playerId) == d.petOwnerId)
      if props.isPoweredAttack && cardSource.isSome && ownerMatches &&
          target.any (·.hasPower (ModelId.mkPower "WEAK_POWER")) then
        Dec.add Dec.one (Dec.ofScaled ctx.amount 2)
      else Dec.one }

private def wraithFormBehavior : HookBehavior :=
  { afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ownerId with
      | some owner =>
          if participants.contains owner then
            [.applyPowerById owner (ModelId.mkPower "DEXTERITY_POWER") (-ctx.amount) .buff true (some owner)]
          else []
      | none => [] }

private def tuneBehavior : HookBehavior :=
  { afterSideTurnEnd := fun ctx cs side _ =>
      if side == .enemy then [] else
      match ctx.ownerId.bind cs.findCreature with
      | some owner =>
          if owner.playerId.any (fun pid => playedTagThisTurn cs pid .ki) then
            [.applyPowerById owner.id freeCardPowerId ctx.amount]
          else []
      | none => [] }

def lostLuteBehavior : HookBehavior :=
  { afterCardPlayedAutoPlayTop := fun ctx cs card play => do
      if !card.tags.any isMelodyTag || (cs.findPlayer play.playerId).map (·.creatureId) != ctx.ownerId then
        return 0
      unless cs.historyComplete do throw s!"missing combat history for card: {card.modelId.entry}"
      return firstStartedMelodyCount cs play.playerId card.tags * ctx.amount.toNat }

def violentChordBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx cs card play =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) &&
              card.tags.contains .wah && isFirstMelodyPlayThisTurn cs play .wah then
            [.damageEnemies owner (Dec.ofInt ctx.amount) DamageProps.nonCardUnpowered]
          else []
      | none => [] }

def lullabyBehavior : HookBehavior :=
  { initPowerData := fun cs target d =>
      if target.playerId.any (completedMelody cs) then
        d.setBool InternalKey.lullabyTriggered true
      else d
    beforeSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner id _ =>
          if ctx.internalData.getBoolD InternalKey.lullabyTriggered false && participants.contains owner then
            [.updatePowerData owner id [(InternalKey.lullabyTriggered, none)]]
          else []
      | _ => []
    afterCardPlayed := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner id _ =>
          if cs.isInProgress && !ctx.internalData.getBoolD InternalKey.lullabyTriggered false &&
              (cs.findPlayer card.ownerId).any (·.creatureId == owner) && completedMelody cs card.ownerId then
            [ .updatePowerData owner id [(InternalKey.lullabyTriggered, some (.bool true))]
            , .gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered ]
          else []
      | _ => [] }

def hangBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ _ _ cardSource =>
      match ctx.ownerId with
      | some owner =>
          if target.any (·.id == owner) && cardSource.any (·.modelId == ModelId.mkCard "HANG") then
            Dec.ofInt ctx.amount
          else Dec.one
      | none => Dec.one }

private def ennuiBehavior : HookBehavior :=
  { modifyHandDraw := addPowerAmountForOwner
  , beforeHandDraw := fun ctx _ player =>
      if ctx.ownerId != some player.creatureId then []
      else
        let sadness := ctx.internalData.getNatD InternalKey.ennuiSadnessAmount 0
        if sadness > 0 then [.generateBatch [("SADNESS", sadness)] .hand .bottom false] else [] }

private def tarotCardEntries : List String :=
  [ "JUDGEMENT", "THE_FOOL", "THE_HIGH_PRIESTESS", "THE_EMPEROR", "THE_EMPRESS"
  , "THE_HANGED_MAN", "THE_HIEROPHANT", "THE_CHARIOT", "JUSTICE", "THE_MAGICIAN"
  , "THE_MOON", "THE_TOWER", "STRENGTH", "DEATH", "TEMPERANCE", "THE_DEVIL"
  , "THE_HERMIT", "THE_LOVERS", "THE_STAR", "THE_SUN", "THE_WORLD", "WHEEL_OF_FORTUNE" ]

private def mythicFormBehavior : HookBehavior :=
  { beforeHandDraw := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        let upgraded := ctx.internalData.getNatD InternalKey.mythicFormUpgraded 0
        [.generateRandomFromList tarotCardEntries ctx.amount.toNat upgraded .hand .bottom]
      else [] }

private def showOffBehavior : HookBehavior :=
  { afterDeath := fun ctx cs dead _ fatalEligible =>
      match ctx.ref with
      | .power owner iid _ =>
          if !fatalEligible then []
          else match cs.findCreature owner, ctx.internalData.getNat? InternalKey.showOffCardId with
            | some ownerCreature, some cid =>
                if ownerCreature.side != dead.side then
                  match ownerCreature.playerId with
                  | some pid =>
                      [ .increaseCardDataNatAndRemovePower pid cid
                          (ctx.internalData.getNat? InternalKey.showOffDeckVersionId)
                          InternalKey.showOffIncreasedAim ctx.amount.toNat owner iid ]
                  | none => []
                else []
            | _, _ => []
      | _ => []
  , afterSideTurnEnd := fun ctx _ _ participants => removeAtOwnerTurnEnd ctx participants }

def conductorsBatonPowerBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ props _ _ =>
      if props.isPoweredAttack && target.any (fun t => ctx.ownerId == some t.id) then
        Dec.ofScaled 75 2
      else Dec.one
    afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
      | _ => [] }

def characterPowerEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("DIE_FOR_YOU_POWER", dieForYouBehavior)
  , ("SIC_EM_POWER", fun _ => sicEmBehavior)
  , ("NECRO_MASTERY_POWER", fun _ => necroMasteryBehavior)
  , ("HAUNT_POWER", fun _ =>
      afterOwnerSoul fun ctx _ => .damageRandomEnemy none (Dec.ofInt ctx.amount) DamageProps.nonCardHpLoss)
  , ("DEVOUR_LIFE_POWER", fun _ =>
      afterOwnerSoul fun ctx pid => .summonOsty pid (Dec.ofInt ctx.amount))
  , ("HANG_POWER", fun _ => hangBehavior)
  , ("CHILD_OF_THE_STARS_POWER", fun _ => childOfTheStarsBehavior)
  , ("STRETCH_POWER", stretchBehavior)
  , ("IMPALED_POWER", fun _ => impaledBehavior)
  , ("COVERING_FIRE_POWER", fun _ => coveringFireBehavior)
  , ("EXPLOSIVE_ARROWS_POWER", fun _ => explosiveArrowsBehavior)
  , ("YAH_POWER", fun _ => yahBehavior)
  , ("AIM_POWER", fun _ => aimBehavior)
  , ("QUIETUS_POWER", fun _ => quietusBehavior)
  , ("HONING_POWER", fun _ => arrowPercentDamageBehavior false)
  , ("DISLIKE_YOU_POWER", fun _ => arrowPercentDamageBehavior true)
  , ("FREE_CARD_POWER", freeCardBehavior none)
  , ("FREE_SKILL_POWER", freeCardBehavior (some .skill))
  , ("NIGHTMARE_POWER", fun _ => nightmareBehavior)
  , ("THE_HUNT_POWER", fun _ => HookBehavior.neutral)
  , ("FLANKING_POWER", fun _ => flankingBehavior)
  , ("INFINITE_BLADES_POWER", fun _ => infiniteBladesBehavior)
  , ("PHANTOM_BLADES_POWER", phantomBladesBehavior)
  , ("SERPENT_FORM_POWER", fun _ => serpentFormBehavior)
  , ("SHADOWMELD_POWER", fun _ => shadowmeldBehavior)
  , ("STRANGLE_POWER", fun _ => strangleBehavior)
  , ("TOOLS_OF_THE_TRADE_POWER", fun _ => toolsOfTheTradeBehavior)
  , ("TRACKING_POWER", trackingBehavior)
  , ("WRAITH_FORM_POWER", fun _ => wraithFormBehavior)
  , ("TUNE_POWER", fun _ => tuneBehavior)
  , ("LOST_LUTE_POWER", fun _ => lostLuteBehavior)
  , ("VIOLENT_CHORD_POWER", fun _ => violentChordBehavior)
  , ("LULLABY_POWER", fun _ => lullabyBehavior)
  , ("ENNUI_POWER", fun _ => ennuiBehavior)
  , ("MYTHIC_FORM_POWER", fun _ => mythicFormBehavior)
  , ("SHOW_OFF_POWER", fun _ => showOffBehavior)
  , ("CONDUCTORS_BATON_POWER", fun _ => conductorsBatonPowerBehavior)
  ]

end Sts2Model.Content
