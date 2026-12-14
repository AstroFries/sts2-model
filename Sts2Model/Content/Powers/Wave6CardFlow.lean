/-
  Wave 6C card-play, cost-modification, draw-reaction, energy-threshold, and
  card-location Power behaviors (24 powers).
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/*.cs`
-/
import Sts2Model.Content.Powers.Core

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def playResolvedEnergy (play : CardPlay) : Nat :=
  if play.isAutoPlay then play.energyValue.getD 0 else play.energySpent

private def inHandOrPlay (cs : CombatState) (card : CardInstance) : Bool :=
  (cs.findPlayer card.ownerId).any fun p =>
    p.combatState.any fun pcs =>
      pcs.piles.hand.any (·.instanceId == card.instanceId) ||
        pcs.piles.play.any (·.instanceId == card.instanceId)

private def removeFirstNat (target : Nat) : List Nat → Bool × List Nat
  | [] => (false, [])
  | x :: xs =>
      if x == target then (true, xs)
      else
        let (found, rest) := removeFirstNat target xs
        (found, x :: rest)

private def isInfiniteHpEnemy (c : Creature) : Bool :=
  c.powers.any (fun p =>
    p.modelId == ModelId.mkPower "HARDENED_SHELL_POWER" &&
      Int.ofNat (p.internalData.getNatD "damageReceivedThisTurn" 0) ≥ p.amount) ||
  (c.modelId == ModelId.mkMonster "WATERFALL_GIANT" &&
    c.monster.any (·.nextMoveId == "ABOUT_TO_BLOW_MOVE"))

private def danseMacabreBehavior : HookBehavior :=
  { beforeCardPlayed := fun ctx cs card play =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) && playResolvedEnergy play ≥ 2 then
            [.gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | none => [] }

private def encoreBehavior : HookBehavior :=
  { beforeCardPlayed := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) then
            let cur := ctx.internalData.getNatListD InternalKey.encoreBeingPlayed []
            [.updatePowerData owner iid [(InternalKey.encoreBeingPlayed, some (.natList (cur ++ [card.instanceId])))]]
          else []
      | _ => []
  , shouldPlay := fun ctx cs card _ =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then
        let played := ctx.internalData.getNatD InternalKey.encoreCardsPlayed 0
        let playing := (ctx.internalData.getNatListD InternalKey.encoreBeingPlayed []).length
        Int.ofNat (played + playing) < ctx.amount
      else true
  , afterCardPlayed := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) then
            let (removed, rest) := removeFirstNat card.instanceId
              (ctx.internalData.getNatListD InternalKey.encoreBeingPlayed [])
            if removed then
              let played := ctx.internalData.getNatD InternalKey.encoreCardsPlayed 0 + 1
              [.updatePowerData owner iid
                [ (InternalKey.encoreBeingPlayed, some (.natList rest))
                , (InternalKey.encoreCardsPlayed, some (.nat played)) ]]
            else []
          else []
      | _ => []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
      | _ => [] }

private def ensembleBehavior (cs : CombatState) : HookBehavior :=
  { modifyEnergyCostInCombatLate := fun ctx card amount =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId != some p.creatureId) &&
          inHandOrPlay cs card then
        Dec.zero
      else amount
  , afterCardPlayed := fun ctx state _ play =>
      match ctx.ref with
      | .power owner iid _ =>
          if (state.findPlayer play.playerId).any (·.creatureId != owner) then
            [.decrementPower owner iid]
          else []
      | _ => [] }

private def feralBehavior : HookBehavior :=
  { initPowerData := fun cs owner d =>
      match owner.playerId with
      | some pid => d.set InternalKey.feralZeroAttacks (.nat (cs.countStartedZeroCostAttacksThisTurn pid))
      | none => d
  , modifyCardPlayResultLocation := fun ctx player card play =>
      if ctx.ownerId == some player.creatureId && card.cardType == .attack &&
          playResolvedEnergy play == 0 && !card.isDupe &&
          Int.ofNat (ctx.internalData.getNatD InternalKey.feralZeroAttacks 0) < ctx.amount then
        (.hand, .top)
      else (play.resultPile, play.resultPosition)
  , afterModifyingCardPlayResultLocation := fun ctx =>
      match ctx.ref with
      | .power owner iid _ =>
          let prev := ctx.internalData.getNatD InternalKey.feralZeroAttacks 0
          [.updatePowerData owner iid [(InternalKey.feralZeroAttacks, some (.nat (prev + 1)))]]
      | _ => []
  , afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner then
            [.updatePowerData owner iid [(InternalKey.feralZeroAttacks, some (.nat 0))]]
          else []
      | _ => [] }

private def ownerFreeCardBehavior (pred : CardInstance → Bool) (cs : CombatState) : HookBehavior :=
  let applies (state : CombatState) (ctx : ListenerCtx) (card : CardInstance) : Bool :=
    pred card && (state.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) &&
      inHandOrPlay state card
  { modifyEnergyCostInCombatLate := fun ctx card amount =>
      if applies cs ctx card then Dec.zero else amount
  , beforeCardPlayed := fun ctx state card _ =>
      match ctx.ref with
      | .power owner iid _ => if applies state ctx card then [.decrementPower owner iid] else []
      | _ => [] }

private def gravityBehavior : HookBehavior :=
  { captureBeforeCardPlayed := fun ctx cs card =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then some ctx.amount else none
  , afterCardPlayed := fun ctx _ _ play =>
      match ctx.ref with
      | .power owner iid _ =>
          match play.capturedPowerAmounts.find? (·.1 == iid) with
          | some (_, val) => if val > 0 then [.damageEnemies owner (Dec.ofInt val) DamageProps.nonCardUnpowered] else []
          | none => []
      | _ => []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
      | _ => [] }

private def hellraiserBehavior : HookBehavior :=
  { hasInteractiveDrawHook := true
  , afterCardDrawnEarlyAutoPlay := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if !(cs.findPlayer card.ownerId).any (·.creatureId == owner) || !card.hasTag .strike then none
          else
            let allInfinite := !cs.hittableEnemies.isEmpty && cs.hittableEnemies.all isInfiniteHpEnemy
            if allInfinite then
              let count := ctx.internalData.getNatD InternalKey.hellraiserInfinitePlays 0
              let allow := count < 9
              some (owner, iid, [(InternalKey.hellraiserInfinitePlays, some (.nat (count + 1)))], allow)
            else
              some (owner, iid, [(InternalKey.hellraiserInfinitePlays, some (.nat 0))], true)
      | _ => none
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner then
            [.updatePowerData owner iid [(InternalKey.hellraiserInfinitePlays, some (.nat 0))]]
          else []
      | _ => [] }

private def iterationBehavior : HookBehavior :=
  { afterCardDrawnPile := fun ctx cs card _ =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) && card.cardType == .status &&
              cs.countStatusCardsDrawnThisTurn card.ownerId ≤ 1 && ctx.amount > 0 then
            [.draw card.ownerId ctx.amount.toNat]
          else []
      | none => [] }

private def jugglingBehavior : HookBehavior :=
  { initPowerData := fun cs owner d =>
      match owner.playerId with
      | some pid => d.set InternalKey.jugglingAttacks (.nat (cs.countStartedAttacksThisTurn pid))
      | none => d
  , beforeCardPlayed := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) && card.cardType == .attack then
            let next := ctx.internalData.getNatD InternalKey.jugglingAttacks 0 + 1
            let base := [(InternalKey.jugglingAttacks, some (.nat next))]
            let patches := if next == 3 then base ++ [(InternalKey.jugglingCardToClone, some (.nat card.instanceId))] else base
            [.updatePowerData owner iid patches]
          else []
      | _ => []
  , afterCardPlayedPile := fun ctx _ card _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if ctx.internalData.getNat? InternalKey.jugglingCardToClone == some card.instanceId then
            .run (.updatePowerData owner iid [(InternalKey.jugglingCardToClone, none)]) ::
              List.replicate ctx.amount.toNat (.cloneToHand card)
          else []
      | _ => []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner then
            [.updatePowerData owner iid [(InternalKey.jugglingAttacks, some (.nat 0))]]
          else []
      | _ => [] }

private def motifBehavior : HookBehavior :=
  { afterCardPlayedPile := fun ctx cs card _ =>
      match ctx.ownerId with
      | some owner =>
          if !(cs.findPlayer card.ownerId).any (·.creatureId == owner) || ctx.amount ≤ 0 then []
          else
            let n1 := if card.hasTag .wah && cs.countStartedTagThisTurn card.ownerId .wah == 1 then 1 else 0
            let n2 := if card.hasTag .cho && cs.countStartedTagThisTurn card.ownerId .cho == 1 then 1 else 0
            let n3 := if card.hasTag .ki && cs.countStartedTagThisTurn card.ownerId .ki == 1 then 1 else 0
            let total := (n1 + n2 + n3) * ctx.amount.toNat
            if total > 0 then [.draw card.ownerId total] else []
      | none => [] }

private def nostalgiaBehavior (cs : CombatState) : HookBehavior :=
  { modifyCardPlayResultLocation := fun ctx player card play =>
      if ctx.ownerId == some player.creatureId &&
          (card.cardType == .attack || card.cardType == .skill) &&
          play.resultPile == .discard &&
          Int.ofNat (cs.countStartedAttackOrSkillThisTurn player.playerId) < ctx.amount then
        (.draw, .top)
      else (play.resultPile, play.resultPosition) }

private def oblivionBehavior : HookBehavior :=
  { captureBeforeCardPlayed := fun ctx cs card =>
      if (ctx.applierId.bind cs.findCreature).any (·.playerId == some card.ownerId) then some ctx.amount else none
  , afterCardPlayed := fun ctx _ _ play =>
      match ctx.ref with
      | .power owner iid _ =>
          match play.capturedPowerAmounts.find? (·.1 == iid) with
          | some (_, val) =>
              [.applyPowerById owner (ModelId.mkPower "DOOM_POWER") val .debuff false ctx.applierId]
          | none => []
      | _ => []
  , afterSideTurnEnd := fun ctx _ side _ =>
      match ctx.ref with
      | .power owner iid _ => if side == .player then [.removePower owner iid] else []
      | _ => [] }

private def orbitBehavior : HookBehavior :=
  { afterEnergySpent := fun ctx cs card amount =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) && amount > 0 then
            let spent := ctx.internalData.getNatD InternalKey.orbitEnergySpent 0 + amount
            let prevTriggers := ctx.internalData.getNatD InternalKey.orbitTriggerCount 0
            let newTriggers := spent / 4 - prevTriggers
            let nextTriggers := prevTriggers + newTriggers
            let patch := HookEffect.updatePowerData owner iid
              [ (InternalKey.orbitEnergySpent, some (.nat spent))
              , (InternalKey.orbitTriggerCount, some (.nat nextTriggers)) ]
            if newTriggers > 0 && ctx.amount > 0 then
              [patch, .gainEnergy card.ownerId (ctx.amount.toNat * newTriggers)]
            else [patch]
          else []
      | _ => [] }

private def pagestormBehavior : HookBehavior :=
  { afterCardDrawnPile := fun ctx cs card _ =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) &&
              card.hasKeyword .ethereal && ctx.amount > 0 then
            [.draw card.ownerId ctx.amount.toNat]
          else []
      | none => [] }

private def paleBlueDotBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) &&
              !ctx.internalData.getBoolD InternalKey.paleBlueDotActivated false &&
              cs.countFinishedPlaysThisTurn card.ownerId ≥ 5 then
            [ .updatePowerData owner iid [(InternalKey.paleBlueDotActivated, some (.bool true))]
            , .applyPowerById owner (ModelId.mkPower "DRAW_CARDS_NEXT_TURN_POWER") ctx.amount .buff false (some owner) ]
          else []
      | _ => []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ =>
          if participants.contains owner then
            [.updatePowerData owner iid [(InternalKey.paleBlueDotActivated, some (.bool false))]]
          else []
      | _ => [] }

private def rageBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx cs card _ =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) && card.cardType == .attack then
            [.gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | none => []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
      | _ => [] }

private def songPathBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx cs card _ =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) &&
              card.hasTag .cho && cs.countStartedTagThisTurn card.ownerId .cho == 1 then
            [.gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | none => [] }

private def spiritOfAshBehavior : HookBehavior :=
  { beforeCardPlayed := fun ctx cs card _ =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) && card.hasKeyword .ethereal then
            [.gainBlock owner (Dec.ofInt ctx.amount) BlockProps.nonCardUnpowered]
          else []
      | none => [] }

private def stormBehavior : HookBehavior :=
  { captureBeforeCardPlayed := fun ctx cs card =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) &&
          card.cardType == .power then some ctx.amount else none
  , afterCardPlayed := fun ctx cs card play =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) then
            match play.capturedPowerAmounts.find? (·.1 == iid) with
            | some (_, n) => if n > 0 then [.channelOrb card.ownerId .lightning n.toNat] else []
            | none => []
          else []
      | _ => [] }

private def subroutineBehavior : HookBehavior :=
  { captureBeforeCardPlayed := fun ctx cs card =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) &&
          card.cardType == .power then some ctx.amount else none
  , afterCardPlayed := fun ctx cs card play =>
      match ctx.ref with
      | .power owner iid _ =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) then
            match play.capturedPowerAmounts.find? (·.1 == iid) with
            | some (_, n) => if n > 0 then List.replicate n.toNat (.gainEnergy card.ownerId 1) else []
            | none => []
          else []
      | _ => [] }

private def entangledAffliction : AfflictionInstance :=
  { modelId := ModelId.mkAffliction "ENTANGLED" }

private def tangledBehavior (cs : CombatState) : HookBehavior :=
  { initPowerData := fun _ _ d => d.set InternalKey.clearAfflictionOnRemove (.str "ENTANGLED")
  , afterPowerAppliedEffects := fun ctx state =>
      match (ctx.ownerId.bind state.findCreature).bind (·.playerId) with
      | some pid => [.afflictMatchingCards pid .attack entangledAffliction]
      | none => []
  , afterCardEnteredCombat := fun ctx state card _ =>
      if (state.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) &&
          card.affliction.isNone && card.cardType == .attack then
        [.afflictCard card.ownerId card.instanceId entangledAffliction]
      else []
  , afterSideTurnEnd := fun ctx _ _ participants =>
      match ctx.ref with
      | .power owner iid _ => if participants.contains owner then [.removePower owner iid] else []
      | _ => []
  , modifyEnergyCostInCombat := fun ctx card originalCost =>
      if card.affliction.any (·.modelId == entangledAffliction.modelId) &&
          (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then
        originalCost.add (Dec.ofInt ctx.amount)
      else originalCost }

private def theSealedThroneBehavior : HookBehavior :=
  { beforeCardPlayed := fun ctx cs card _ =>
      match ctx.ownerId with
      | some owner =>
          if (cs.findPlayer card.ownerId).any (·.creatureId == owner) && ctx.amount > 0 then
            [.gainStars card.ownerId ctx.amount.toNat]
          else []
      | none => [] }

def wave6CardFlowPowerEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("DANSE_MACABRE_POWER", fun _ => danseMacabreBehavior)
  , ("ENCORE_POWER", fun _ => encoreBehavior)
  , ("ENSEMBLE_POWER", ensembleBehavior)
  , ("FERAL_POWER", fun _ => feralBehavior)
  , ("FREE_ATTACK_POWER", ownerFreeCardBehavior (·.cardType == .attack))
  , ("FREE_POWER_POWER", ownerFreeCardBehavior (·.cardType == .power))
  , ("GRAVITY_POWER", fun _ => gravityBehavior)
  , ("HELLRAISER_POWER", fun _ => hellraiserBehavior)
  , ("ITERATION_POWER", fun _ => iterationBehavior)
  , ("JUGGLING_POWER", fun _ => jugglingBehavior)
  , ("MOTIF_POWER", fun _ => motifBehavior)
  , ("NOSTALGIA_POWER", nostalgiaBehavior)
  , ("OBLIVION_POWER", fun _ => oblivionBehavior)
  , ("ORBIT_POWER", fun _ => orbitBehavior)
  , ("PAGESTORM_POWER", fun _ => pagestormBehavior)
  , ("PALE_BLUE_DOT_POWER", fun _ => paleBlueDotBehavior)
  , ("RAGE_POWER", fun _ => rageBehavior)
  , ("SONG_PATH_POWER", fun _ => songPathBehavior)
  , ("SPIRIT_OF_ASH_POWER", fun _ => spiritOfAshBehavior)
  , ("STORM_POWER", fun _ => stormBehavior)
  , ("SUBROUTINE_POWER", fun _ => subroutineBehavior)
  , ("TANGLED_POWER", tangledBehavior)
  , ("THE_SEALED_THRONE_POWER", fun _ => theSealedThroneBehavior)
  , ("VEILPIERCER_POWER", ownerFreeCardBehavior (·.hasKeyword .ethereal))
  ]

def wave6CardFlowPowerIds : List String :=
  [ "DANSE_MACABRE_POWER", "ENCORE_POWER", "ENSEMBLE_POWER", "FERAL_POWER"
  , "FREE_ATTACK_POWER", "FREE_POWER_POWER", "GRAVITY_POWER", "HELLRAISER_POWER"
  , "ITERATION_POWER", "JUGGLING_POWER", "MOTIF_POWER", "NOSTALGIA_POWER"
  , "OBLIVION_POWER", "ORBIT_POWER", "PAGESTORM_POWER", "PALE_BLUE_DOT_POWER"
  , "RAGE_POWER", "SONG_PATH_POWER", "SPIRIT_OF_ASH_POWER", "STORM_POWER"
  , "SUBROUTINE_POWER", "TANGLED_POWER", "THE_SEALED_THRONE_POWER", "VEILPIERCER_POWER" ]

theorem wave6CardFlowPowerEntries_ids : wave6CardFlowPowerEntries.map Prod.fst = wave6CardFlowPowerIds := rfl

end Sts2Model.Content
