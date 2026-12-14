/-
  Wave 6D pool-generation, transform, interactive choice, and card-generation
  Power behaviors (final 13 powers -> 304/304 = 100% vanilla Powers modeled).
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/*.cs`
-/
import Sts2Model.Content.Powers.Core
import Sts2Model.Content.CombatPools

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def aggressionBehavior : HookBehavior :=
  { beforeSideTurnStartPile := fun ctx cs _ participants =>
      match ctx.ownerId with
      | some owner =>
          if participants.contains owner && ctx.amount > 0 then
            match (cs.findCreature owner).bind (·.playerId) with
            | some pid => [.pullAndUpgradeRandomDiscardAttacks pid ctx.amount.toNat]
            | none => []
          else []
      | none => [] }

private def calamityBehavior (lookupCard : String → Option CardDef) : HookBehavior :=
  { captureBeforeCardPlayed := fun ctx cs card =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) &&
          card.cardType == .attack then some ctx.amount else none
  , afterCardPlayedPile := fun ctx cs _ play =>
      match ctx.ref with
      | .power owner iid _ =>
          match play.capturedPowerAmounts.find? (·.1 == iid), (cs.findCreature owner).bind (·.playerId) with
          | some _, some pid =>
              if ctx.amount ≤ 0 then []
              else match cs.findPlayer pid with
                | some p =>
                    let attacks := vanillaCombatCardPool lookupCard .character p (cs.players.length > 1) (.cardType .attack)
                    if attacks.isEmpty then []
                    else [.generateDistinctFromList pid attacks ctx.amount.toNat .hand .bottom false true]
                | none => []
          | _, _ => []
      | _ => [] }

private def callOfTheVoidBehavior (lookupCard : String → Option CardDef) : HookBehavior :=
  { beforeHandDraw := fun ctx cs player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        let entries := vanillaCombatCardPool lookupCard .character player (cs.players.length > 1) .all
        if entries.isEmpty then []
        else [.generateRepeatedDistinctFromList entries ctx.amount.toNat (some .ethereal) .hand .bottom]
      else [] }

private def creativeAiBehavior (lookupCard : String → Option CardDef) : HookBehavior :=
  { beforeHandDraw := fun ctx cs player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        let entries := vanillaCombatCardPool lookupCard .character player (cs.players.length > 1) (.cardType .power)
        if entries.isEmpty then []
        else [.generateRepeatedDistinctFromList entries ctx.amount.toNat none .hand .bottom]
      else [] }

private def ecstasyBehavior : HookBehavior :=
  { afterPlayerTurnStartPile := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.transformRandomHandCards player.playerId "SADNESS" "JOY" ctx.amount.toNat]
      else [] }

private def entropyBehavior : HookBehavior :=
  { afterPlayerTurnStartChoice := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.transformHandRandom player.playerId ctx.amount.toNat]
      else [] }

private def foregoneConclusionBehavior : HookBehavior :=
  { beforeHandDraw := fun ctx _ player =>
      match ctx.ref with
      | .power owner iid _ =>
          if owner == player.creatureId then
            [.chooseDrawToHandAndRemovePower player.playerId ctx.amount.toNat owner iid]
          else []
      | _ => [] }

private def helloWorldBehavior (lookupCard : String → Option CardDef) : HookBehavior :=
  { beforeHandDraw := fun ctx cs player =>
      if ctx.ownerId == some player.creatureId && ctx.amountOnTurnStart ≥ 1 then
        let entries := (vanillaCombatCardPool lookupCard .character player (cs.players.length > 1) .all).filter fun e =>
          (lookupCard e).any (·.rarity == .common)
        if entries.isEmpty then []
        else [.generateDistinctFromList entries ctx.amountOnTurnStart.toNat .hand .bottom]
      else [] }

private def soulboundBehavior : HookBehavior :=
  { afterCardGeneratedPile := fun ctx cs card creator =>
      match ctx.ref, creator with
      | .power owner iid _, some creatorP =>
          if ctx.applierId == some creatorP.creatureId &&
              card.modelId == ModelId.mkCard "SOUL" &&
              !ctx.internalData.getBoolD InternalKey.soulboundAdding false &&
              ctx.amount > 0 then
            match (cs.findCreature owner).bind (·.playerId) with
            | some ownerPid =>
                [.generateGuarded owner iid InternalKey.soulboundAdding ownerPid "SOUL" .draw .random ctx.amount.toNat (some ownerPid)]
            | none => []
          else []
      | _, _ => [] }

private def spectrumShiftBehavior (lookupCard : String → Option CardDef) : HookBehavior :=
  { beforeHandDraw := fun ctx cs player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        let entries := vanillaCombatCardPool lookupCard .colorless player (cs.players.length > 1) .all
        if entries.isEmpty then []
        else [.generateDistinctFromList entries ctx.amount.toNat .hand .bottom]
      else [] }

private def stratagemBehavior : HookBehavior :=
  { hasInteractiveShuffleHook := true
  , afterShuffle := fun ctx player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.chooseDrawToHand player.playerId ctx.amount.toNat]
      else [] }

private def trashToTreasureBehavior : HookBehavior :=
  { afterCardGenerated := fun ctx card creator =>
      match creator with
      | some creatorP =>
          if card.cardType == .status && ctx.ownerId == some creatorP.creatureId && ctx.amount > 0 then
            [.channelRandomOrb creatorP.playerId ctx.amount.toNat]
          else []
      | none => [] }

private def tyrannyBehavior : HookBehavior :=
  { modifyHandDraw := addPowerAmountForOwner
  , afterPlayerTurnStartChoice := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId && ctx.amount > 0 then
        [.exhaustHandThen player.playerId ctx.amount.toNat (.gainEnergy player.playerId 0)]
      else [] }

def wave6PoolPowerEntries (lookupCard : String → Option CardDef) : List (String × (CombatState → HookBehavior)) :=
  [ ("AGGRESSION_POWER", fun _ => aggressionBehavior)
  , ("CALAMITY_POWER", fun _ => calamityBehavior lookupCard)
  , ("CALL_OF_THE_VOID_POWER", fun _ => callOfTheVoidBehavior lookupCard)
  , ("CREATIVE_AI_POWER", fun _ => creativeAiBehavior lookupCard)
  , ("ECSTASY_POWER", fun _ => ecstasyBehavior)
  , ("ENTROPY_POWER", fun _ => entropyBehavior)
  , ("FOREGONE_CONCLUSION_POWER", fun _ => foregoneConclusionBehavior)
  , ("HELLO_WORLD_POWER", fun _ => helloWorldBehavior lookupCard)
  , ("SOULBOUND_POWER", fun _ => soulboundBehavior)
  , ("SPECTRUM_SHIFT_POWER", fun _ => spectrumShiftBehavior lookupCard)
  , ("STRATAGEM_POWER", fun _ => stratagemBehavior)
  , ("TRASH_TO_TREASURE_POWER", fun _ => trashToTreasureBehavior)
  , ("TYRANNY_POWER", fun _ => tyrannyBehavior)
  ]

def wave6PoolPowerIds : List String :=
  [ "AGGRESSION_POWER", "CALAMITY_POWER", "CALL_OF_THE_VOID_POWER", "CREATIVE_AI_POWER"
  , "ECSTASY_POWER", "ENTROPY_POWER", "FOREGONE_CONCLUSION_POWER", "HELLO_WORLD_POWER"
  , "SOULBOUND_POWER", "SPECTRUM_SHIFT_POWER", "STRATAGEM_POWER", "TRASH_TO_TREASURE_POWER"
  , "TYRANNY_POWER" ]

theorem wave6PoolPowerEntries_ids (lookupCard : String → Option CardDef) :
    (wave6PoolPowerEntries lookupCard).map Prod.fst = wave6PoolPowerIds := rfl

end Sts2Model.Content
