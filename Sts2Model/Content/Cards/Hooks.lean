/-
  Vanilla Card-instance hook behaviors (cost modifiers, turn-end hand triggers,
  return-to-hand/draw triggers, and card-listener combat reactions).
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Cards/*.cs`
-/
import Sts2Model.Hook.Behavior
import Sts2Model.Mechanics.Melody
import Sts2Model.Mechanics.Necrobinder

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Mechanics

def mkMelodyDiscountBehavior (discount : MelodyDiscount) (cs : CombatState) : HookBehavior :=
  { modifyEnergyCostInCombat := fun ctx card amount =>
      match ctx.ref with
      | .card owner id _ =>
          if id == card.instanceId && card.ownerId == owner && Dec.zero < amount then
            Dec.maxZero (Dec.sub amount (Dec.ofNat (discount.amount cs owner)))
          else amount
      | _ => amount }

def powerScaledCardTarget (powerEntry : String) : HookBehavior :=
  let power := ModelId.mkPower powerEntry
  { cardTargetType := fun cs card =>
      let owner := (cs.findPlayer card.ownerId).bind (fun p => cs.findCreature p.creatureId)
      if !card.isCanonical && owner.any (·.hasPower power) then .allEnemies else .anyEnemy }

def returnFromDefaultDiscard (pile : PileType) (position : CardPilePosition) : HookBehavior :=
  { getCardPlayResultLocation := fun cs play =>
      if play.resultPile == .discard then (cs, { play with resultPile := pile, resultPosition := position })
      else (cs, play) }

def trickShotBehavior : HookBehavior :=
  { getCardPlayResultLocation := fun cs play =>
      if play.resultPile == .discard &&
          ((cs.findPlayer play.playerId).bind (·.combatState)).any (·.arrows.any ArrowSlot.isAvailable) then
        (cs, { play with resultPile := .hand })
      else (cs, play) }

def voidCardBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx _ card _ =>
      match ctx.ref with
      | .card owner id _ =>
          if owner == card.ownerId && id == card.instanceId then [.loseEnergy owner 1] else []
      | _ => [] }

def handEndSelfDamage (damage : CardInstance → Dec) (props : ValueProp) : HookBehavior :=
  { hasTurnEndInHandEffect := true
    onTurnEndInHand := fun cs card =>
      match cs.findPlayer card.ownerId with
      | none => []
      | some p => [.dealDamage (some p.creatureId) p.creatureId (damage card) props] }

def handEndDebuff (powerId : ModelId) : HookBehavior :=
  { hasTurnEndInHandEffect := true
    onTurnEndInHand := fun cs card =>
      match cs.findPlayer card.ownerId with
      | none => []
      | some p => [.applyPowerById p.creatureId powerId 1 .debuff false none true] }

def whistlingArrowsBehavior : HookBehavior :=
  { afterArrowShot := fun ctx _ shooter slot _ =>
      match ctx.ref with
      | .card pid id _ => if pid == shooter.playerId && slot.isSome then [.moveDiscardCardToHand pid id] else []
      | _ => [] }

def epicRetrievalBehavior : HookBehavior :=
  { afterArrowDislodged := fun ctx shooter applier source =>
      match ctx.ref, source with
      | .card pid id _, some card =>
          if pid == shooter.playerId && id == card.instanceId && applier == some shooter.creatureId then
            some (.gainEnergy pid (Dec.ofNat (if card.upgradeLevel > 0 then 4 else 3)))
          else none
      | _, _ => none }

private def flattenCost (pid : PlayerId) (cid : CardInstanceId) : HookEffect :=
  .modifyCardEnergyCost pid cid ⟨0, .absolute, .onlyEndOfTurn, false⟩

def flattenBehavior : HookBehavior :=
  { afterAttack := fun ctx cs attack =>
      match ctx.ref with
      | .card pid cid _ =>
          if (findOsty cs pid).any (·.id == attack.attacker) then [.run (flattenCost pid cid)] else []
      | _ => []
    afterCardEnteredCombat := fun ctx cs entered _ =>
      match ctx.ref with
      | .card pid cid _ =>
          if entered.ownerId != pid || entered.instanceId != cid then []
          else
            let attacked := (findOsty cs pid).any fun osty => cs.history.any fun
              | .creatureAttacked turn attacker => attacker == osty.id && cs.matchesTurnStamp turn
              | _ => false
            if attacked then [flattenCost pid cid] else []
      | _ => [] }

def rightHandHandBehavior : HookBehavior :=
  { afterCardPlayedLate := fun ctx _ _ play =>
      match ctx.ref with
      | .card pid cid _ =>
          if play.playerId == pid && play.energyValue.getD play.energySpent >= 2 then
            [.moveDiscardCardToHand pid cid] else []
      | _ => [] }

def kinglyKickBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx _ drawn _ =>
      match ctx.ref with
      | .card pid cid _ =>
          if drawn.ownerId == pid && drawn.instanceId == cid then
            [.modifyCardEnergyCost pid cid ⟨-1, .relative, .endOfCombat, false⟩]
          else []
      | _ => [] }

def pinpointBehavior : HookBehavior :=
  { afterCardEnteredCombat := fun ctx cs entered isClone =>
      match ctx.ref with
      | .card pid cid _ =>
          if entered.ownerId != pid || entered.instanceId != cid || isClone then []
          else
            let amount := cs.history.countP fun
              | .cardPlayFinished turn play _ kind _ =>
                  play.playerId == pid && kind == .skill && cs.matchesTurnStamp turn
              | _ => false
            if amount > 0 then [.modifyCardEnergyCost pid cid ⟨-(amount : Int), .relative, .onlyEndOfTurn, false⟩] else []
      | _ => []
    afterCardPlayed := fun ctx _ card play =>
      match ctx.ref with
      | .card pid cid _ =>
          if play.playerId == pid && card.cardType == .skill then
            [.modifyCardEnergyCost pid cid ⟨-1, .relative, .onlyEndOfTurn, false⟩]
          else []
      | _ => [] }

def grandFinaleBehavior : HookBehavior :=
  { cardIsPlayable := fun cs card =>
      ((cs.findPlayer card.ownerId).bind (·.combatState)).any (·.piles.draw.isEmpty) }

def wahHammerBehavior : HookBehavior :=
  { modifyDamageMultiplicative := fun ctx target _ _ _ cardSource =>
      match ctx.ref with
      | .card pid cid _ =>
          if cardSource.any (fun c => c.ownerId == pid && c.instanceId == cid) &&
              target.any (·.hasPower (ModelId.mkPower "IMPALED_POWER")) then
            Dec.ofInt 2
          else Dec.one
      | _ => Dec.one }

def kinglyPunchBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx _ drawn _ =>
      match ctx.ref with
      | .card pid cid _ =>
          if drawn.ownerId == pid && drawn.instanceId == cid then
            let increase := Dec.ofNat (if drawn.upgradeLevel > 0 then 6 else 4)
            [.addCombatCardDamage pid cid increase]
          else []
      | _ => [] }

def stompBehavior : HookBehavior :=
  { afterCardEnteredCombat := fun ctx cs entered isClone =>
      match ctx.ref with
      | .card pid cid _ =>
          if entered.ownerId != pid || entered.instanceId != cid || isClone then []
          else
            let amount := cs.history.countP fun
              | .cardPlayFinished turn play _ kind _ =>
                  play.playerId == pid && kind == .attack && cs.matchesTurnStamp turn
              | _ => false
            if amount > 0 then [.modifyCardEnergyCost pid cid ⟨-(amount : Int), .relative, .onlyEndOfTurn, false⟩] else []
      | _ => []
    beforeCardPlayed := fun ctx _ card play =>
      match ctx.ref with
      | .card pid cid _ =>
          if play.playerId == pid && card.cardType == .attack then
            [.modifyCardEnergyCost pid cid ⟨-1, .relative, .onlyEndOfTurn, false⟩]
          else []
      | _ => [] }

def midnightBehavior : HookBehavior :=
  { afterCardEnteredCombat := fun ctx cs entered isClone =>
      match ctx.ref with
      | .card pid cid _ =>
          if entered.ownerId != pid || entered.instanceId != cid || isClone then []
          else
            let amount := cs.history.countP fun
              | .cardExhausted .. => true
              | _ => false
            if amount > 0 then [.modifyCardEnergyCost pid cid ⟨-(amount : Int), .relative, .endOfCombat, false⟩] else []
      | _ => []
    afterCardExhausted := fun ctx _ _ _ =>
      match ctx.ref with
      | .card pid cid _ =>
          [.modifyCardEnergyCost pid cid ⟨-1, .relative, .endOfCombat, false⟩]
      | _ => [] }

def bansheesCryBehavior : HookBehavior :=
  { afterCardEnteredCombat := fun ctx cs entered isClone =>
      match ctx.ref with
      | .card pid cid _ =>
          if entered.ownerId != pid || entered.instanceId != cid || isClone then []
          else
            let num := cs.history.countP fun
              | .cardPlayFinished _ play _ _ wasEthereal => wasEthereal && play.playerId == pid
              | _ => false
            if num > 0 then [.modifyCardEnergyCost pid cid ⟨-(2 * (num : Int)), .relative, .endOfCombat, false⟩] else []
      | _ => []
    afterCardPlayed := fun ctx _ card play =>
      match ctx.ref with
      | .card pid cid _ =>
          if play.playerId == pid && card.hasKeyword .ethereal then
            [.modifyCardEnergyCost pid cid ⟨-2, .relative, .endOfCombat, false⟩]
          else []
      | _ => [] }

def rocketPunchBehavior : HookBehavior :=
  { afterCardGenerated := fun ctx generated creator =>
      match ctx.ref, creator with
      | .card pid cid _, some c =>
          if c.playerId == pid && generated.ownerId == pid && generated.cardType == .status then
            [.modifyCardEnergyCost pid cid ⟨-1, .relative, .onlyWhenPlayed, false⟩]
          else []
      | _, _ => [] }

def melancholyBehavior : HookBehavior :=
  { afterDeath := fun ctx cs _ wasRemovalPrevented _ =>
      match ctx.ref with
      | .card pid cid _ =>
          if wasRemovalPrevented then []
          else
            let inCombatPile := ((cs.findPlayer pid).bind (·.combatState)).any fun pcs =>
              (pcs.piles.findPileOf cid).isSome
            if inCombatPile then
              [.modifyCardEnergyCost pid cid ⟨-1, .relative, .endOfCombat, false⟩]
            else []
      | _ => [] }

def makeItSoBehavior : HookBehavior :=
  { afterCardPlayedLate := fun ctx cs card play =>
      match ctx.ref with
      | .card pid cid _ =>
          let notInHand := ((cs.findPlayer pid).bind (·.combatState)).any fun pcs =>
            (pcs.piles.findPileOf cid).any (· != .hand)
          if play.playerId == pid && card.cardType == .skill && notInHand then
            let num := cs.history.countP fun
              | .cardPlayFinished turn p _ kind _ =>
                  cs.matchesTurnStamp turn && kind == .skill && p.playerId == pid
              | _ => false
            if num > 0 && num % 3 == 0 then [.moveCombatCardToHand pid cid] else []
          else []
      | _ => [] }

def returnCardIfPlayedLastTurn : HookBehavior :=
  { beforeHandDraw := fun ctx cs player =>
      match ctx.ref with
      | .card pid cid _ =>
          if player.playerId != pid then []
          else
            let inHand := (player.combatState.bind (·.piles.findPileOf cid)).any (· == .hand)
            if inHand then []
            else
              let turn := (player.combatState.map (·.turnNumber)).getD 1
              let playedLastTurn := cs.history.any fun
                | .cardPlayFinished stamp play _ _ _ =>
                    play.cardId == cid && stamp.happenedLastPlayerTurn pid turn
                | _ => false
              if playedLastTurn then [.moveCardToHand pid cid] else []
      | _ => [] }

def drumOfBattleBehavior : HookBehavior :=
  { afterCardExhaustedPile := fun ctx _ exhausted _ =>
      match ctx.ref with
      | .card pid cid _ =>
          if exhausted.ownerId == pid && exhausted.instanceId == cid then
            [.gainEnergyByPlayCount pid cid (if exhausted.upgradeLevel > 0 then 3 else 2)]
          else []
      | _ => [] }

def debtBehavior : HookBehavior :=
  { hasTurnEndInHandEffect := true
    onTurnEndInHand := fun cs card =>
      match cs.findPlayer card.ownerId with
      | none => []
      | some p => [.loseGold p.playerId (min 10 p.gold)] }

def enthralledBehavior : HookBehavior :=
  { shouldPlay := fun ctx cs card autoPlay =>
      match ctx.ref with
      | .card pid cid _ =>
          let inHand := ((cs.findPlayer pid).bind (·.combatState)).any fun pcs =>
            pcs.piles.findPileOf cid == some .hand
          if card.ownerId == pid && inHand && card.modelId != ModelId.mkCard "ENTHRALLED" &&
              autoPlay == .none then
            false
          else true
      | _ => true }

def normalityBehavior : HookBehavior :=
  { shouldPlay := fun ctx cs card _ =>
      match ctx.ref with
      | .card pid cid _ =>
          let inHand := ((cs.findPlayer pid).bind (·.combatState)).any fun pcs =>
            pcs.piles.findPileOf cid == some .hand
          if card.ownerId == pid && inHand then
            let startedCount := cs.history.countP fun
              | .cardPlayStarted turn play _ => play.playerId == pid && cs.matchesTurnStamp turn
              | _ => false
            startedCount < 3
          else true
      | _ => true }

def regretBehavior : HookBehavior :=
  { beforeSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ref with
      | .card pid cid _ =>
          match cs.findPlayer pid with
          | none => []
          | some p =>
              if !participants.contains p.creatureId then []
              else match p.combatState with
                | none => []
                | some pcs =>
                    if pcs.piles.hand.any (·.instanceId == cid) then
                      [.patchCardData pid cid [(InternalKey.regretHandCount, some (.nat pcs.piles.hand.length))]]
                    else []
      | _ => []
    hasTurnEndInHandEffect := true
    onTurnEndInHand := fun cs card =>
      match cs.findPlayer card.ownerId with
      | none => []
      | some p =>
          let amt := card.internalData.getNatD InternalKey.regretHandCount 0
          [ .dealDamage (some p.creatureId) p.creatureId (Dec.ofNat amt) DamageProps.cardHpLoss
          , .patchCardData card.ownerId card.instanceId [(InternalKey.regretHandCount, none)] ] }

def bombardmentBehavior : HookBehavior :=
  { afterAutoPrePlayEarly := fun ctx _ player =>
      match ctx.ref with
      | .card pid cid _ =>
          if pid == player.playerId && player.combatState.any (fun pcs => pcs.piles.exhaust.any (·.instanceId == cid)) then
            [.autoPlayCard pid cid]
          else []
      | _ => [] }

def howlFromBeyondBehavior : HookBehavior :=
  { afterAutoPostPlay := fun ctx _ player =>
      match ctx.ref with
      | .card pid cid _ =>
          if pid == player.playerId && player.combatState.any (fun pcs => pcs.piles.exhaust.any (·.instanceId == cid)) then
            [.autoPlayCard pid cid]
          else []
      | _ => [] }

def iAmInvincibleBehavior : HookBehavior :=
  { afterAutoPostPlay := fun ctx _ player =>
      match ctx.ref with
      | .card pid cid _ =>
          if pid == player.playerId &&
              player.combatState.any (fun pcs => pcs.piles.draw.head?.any (·.instanceId == cid)) then
            [.autoPlayDrawTop pid 1]
          else []
      | _ => [] }

def theBallBehavior : HookBehavior :=
  { getCardPlayResultLocation := fun cs play =>
      let ownerSide := (cs.findPlayer play.playerId).bind (fun p => cs.findCreature p.creatureId) |>.map (·.side) |>.getD .player
      let allies := (cs.getTeammatesOf ownerSide).filterMap fun c =>
        if c.isAlive && c.isPlayer && c.playerId != some play.playerId then c.playerId else none
      if allies.isEmpty then (cs, play)
      else
        let (idx, rng') := cs.rng.nextInt allies.length
        match allies[idx]? with
        | none => (cs, play)
        | some targetPid =>
            let play' :=
              if play.resultPile == .discard then
                { play with resultPlayer := some targetPid, resultPile := .draw, resultPosition := .random }
              else { play with resultPlayer := some targetPid }
            ({ cs with rng := rng' }, play') }

def madScienceBehavior : HookBehavior :=
  { cardTargetType := fun _ card =>
      if card.cardType == .attack then .anyEnemy else .self }

def cardHookEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("CODA", mkMelodyDiscountBehavior .distinct)
  , ("CHO_LIMBS", mkMelodyDiscountBehavior .wahOrKi)
  , ("SOVEREIGN_BLADE", fun _ => powerScaledCardTarget "SEEKING_EDGE_POWER")
  , ("SHIV", fun _ => powerScaledCardTarget "FAN_OF_KNIVES_POWER")
  , ("PARTICLE_WALL", fun _ => returnFromDefaultDiscard .hand .bottom)
  , ("SHINING_STRIKE", fun _ => returnFromDefaultDiscard .draw .top)
  , ("TRICK_SHOT", fun _ => trickShotBehavior)
  , ("VOID", fun _ => voidCardBehavior)
  , ("BURN", fun _ => handEndSelfDamage (fun _ => Dec.ofNat 2) DamageProps.cardUnpowered)
  , ("DECAY", fun _ => handEndSelfDamage (fun _ => Dec.ofNat 2) DamageProps.cardUnpowered)
  , ("INFECTION", fun _ => handEndSelfDamage (fun _ => Dec.ofNat 3) DamageProps.cardUnpowered)
  , ("WITHER", fun _ => handEndSelfDamage (·.baseDamage) DamageProps.cardUnpowered)
  , ("TOXIC", fun _ => handEndSelfDamage (fun _ => Dec.ofNat 5) DamageProps.cardUnpowered)
  , ("BECKON", fun _ => handEndSelfDamage (fun _ => Dec.ofNat 6) DamageProps.cardHpLoss)
  , ("BAD_LUCK", fun _ => handEndSelfDamage (fun _ => Dec.ofNat 13) DamageProps.cardHpLoss)
  , ("DOUBT", fun _ => handEndDebuff (ModelId.mkPower "WEAK_POWER"))
  , ("SHAME", fun _ => handEndDebuff (ModelId.mkPower "FRAIL_POWER"))
  , ("GUILTY", fun _ =>
      { afterCombatEnd := fun ctx cs =>
          match ctx.ref with
          | .card pid cid _ =>
              if containsRunDeckListener cs ctx.ref then [.tickDeckCard pid cid InternalKey.guiltyCombats 5]
              else []
          | _ => [] })
  , ("WHISTLING_ARROWS", fun _ => whistlingArrowsBehavior)
  , ("EPIC_RETRIEVAL", fun _ => epicRetrievalBehavior)
  , ("FLATTEN", fun _ => flattenBehavior)
  , ("RIGHT_HAND_HAND", fun _ => rightHandHandBehavior)
  , ("KINGLY_KICK", fun _ => kinglyKickBehavior)
  , ("PINPOINT", fun _ => pinpointBehavior)
  , ("GRAND_FINALE", fun _ => grandFinaleBehavior)
  , ("WAH_HAMMER", fun _ => wahHammerBehavior)
  , ("KINGLY_PUNCH", fun _ => kinglyPunchBehavior)
  , ("STOMP", fun _ => stompBehavior)
  , ("MIDNIGHT", fun _ => midnightBehavior)
  , ("BANSHEES_CRY", fun _ => bansheesCryBehavior)
  , ("ROCKET_PUNCH", fun _ => rocketPunchBehavior)
  , ("MELANCHOLY", fun _ => melancholyBehavior)
  , ("MAKE_IT_SO", fun _ => makeItSoBehavior)
  , ("BOLAS", fun _ => returnCardIfPlayedLastTurn)
  , ("THRUMMING_HATCHET", fun _ => returnCardIfPlayedLastTurn)
  , ("BOUNCE", fun _ => returnCardIfPlayedLastTurn)
  , ("DRUM_OF_BATTLE", fun _ => drumOfBattleBehavior)
  , ("MOURNING_BLOW", fun _ => returnFromDefaultDiscard .hand .bottom)
  , ("DEBT", fun _ => debtBehavior)
  , ("ENTHRALLED", fun _ => enthralledBehavior)
  , ("NORMALITY", fun _ => normalityBehavior)
  , ("REGRET", fun _ => regretBehavior)
  , ("BOMBARDMENT", fun _ => bombardmentBehavior)
  , ("HOWL_FROM_BEYOND", fun _ => howlFromBeyondBehavior)
  , ("I_AM_INVINCIBLE", fun _ => iAmInvincibleBehavior)
  , ("THE_BALL", fun _ => theBallBehavior)
  , ("MAD_SCIENCE", fun _ => madScienceBehavior)
  ]

end Sts2Model.Content
