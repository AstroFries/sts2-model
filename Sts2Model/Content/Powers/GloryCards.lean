/-
  Glory card-oriented powers and their afflictions.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/GalvanicPower.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/DampenPower.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/HexPower.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/ChainsOfBindingPower.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Afflictions/{Galvanized,Hexed,Bound}.cs`
-/
import Sts2Model.Content.Types

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def galvanizedAffliction : AfflictionInstance := { modelId := ModelId.mkAffliction "GALVANIZED" }
private def boundAffliction : AfflictionInstance := { modelId := ModelId.mkAffliction "BOUND" }
private def hexedId : ModelId := ModelId.mkAffliction "HEXED"

private def combatCards (cs : CombatState) (owner : Option Creature) : List CardInstance :=
  let player := (owner.bind (·.playerId)).bind cs.findPlayer
  (player.bind (·.combatState)).elim [] (·.piles.allCards)

/-- `GalvanicPower` (`GalvanicPower.cs:27-62`): afflicts every Power card at combat
    start and on entry, then damages the card's owner when a `GALVANIZED` card is played. -/
private def galvanicBehavior : HookBehavior :=
  { beforeCombatStart := fun _ cs =>
      cs.allies.flatMap fun ally =>
        (combatCards cs (some ally)).filterMap fun card =>
          if card.cardType == .power then
            some (.afflictCard card.ownerId card.instanceId galvanizedAffliction)
          else none
  , afterCardEnteredCombat := fun _ _ card _ =>
      if card.affliction.isNone && card.cardType == .power then
        [.afflictCard card.ownerId card.instanceId galvanizedAffliction]
      else []
  , afterCardPlayed := fun ctx cs card _ =>
      if card.affliction.any (·.modelId == galvanizedAffliction.modelId) then
        (cs.findPlayer card.ownerId).elim [] fun player =>
          [.dealDamage none player.creatureId (Dec.ofInt ctx.amount) DamageProps.cardUnpowered]
      else [] }

/-- `DampenPower.cs:12–79`: keep the saved levels on the power, keyed by original
    instance. Clones made during suppression must not inherit a right to restoration. -/
private def dampenLevel (card : CardInstance) := s!"dampen.level.{card.instanceId}"

private def dampenBehavior : HookBehavior :=
  { initPowerData := fun cs owner data =>
      (combatCards cs (some owner)).foldl (fun d card =>
        if card.upgradeLevel == 0 then d else d.set (dampenLevel card) (.nat card.upgradeLevel)) data
  , afterPowerApplied := fun ctx cs =>
      (combatCards cs (ctx.ownerId.bind cs.findCreature)).filterMap fun card =>
        if card.upgradeLevel > 0 then some (.downgrade card) else none
  , afterDeath := fun ctx _ dead prevented _ =>
      match ctx.ref with
      | .power owner instId _ =>
          let casters := ctx.internalData.getNatListD InternalKey.dampenCasters
          if prevented || !casters.contains dead.id then []
          else
            let rest := casters.erase dead.id
            if rest.isEmpty then [.removePower owner instId]
            else [.updatePowerData owner instId [(InternalKey.dampenCasters, some (.natList rest))]]
      | _ => []
  , afterPowerRemoved := fun ctx cs =>
      (combatCards cs (ctx.ownerId.bind cs.findCreature)).filterMap fun card =>
        (ctx.internalData.getNat? (dampenLevel card)).map (.upgrade card ·) }

/-- `HexPower` (`HexPower.cs:11-76`): every owner card is Hexed on application and entry;
    Hexed cards gain Ethereal dynamically; the power is removed when its applier dies and
    clearing it removes Hexed from every card. -/
private def hexBehavior : HookBehavior :=
  { initPowerData := fun _ _ d => d.set InternalKey.clearAfflictionOnRemove (.str "HEXED")
  , onPowerAppliedAfflictAll := some { modelId := hexedId }
  , tryModifyKeywordsInCombat := fun ctx cs card =>
      if !(cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) then []
      else if card.affliction.any (·.modelId == hexedId) then [.ethereal]
      else []
  , afterCardEnteredCombat := fun ctx cs card _ =>
      if (cs.findPlayer card.ownerId).any (fun p => ctx.ownerId == some p.creatureId) &&
          card.affliction.isNone then
        [.afflictCard card.ownerId card.instanceId { modelId := hexedId }]
      else []
  , afterDeath := fun ctx _ dead prevented _ =>
      match ctx.ref with
      | .power owner instId _ =>
          if !prevented && ctx.applierId == some dead.id then [.removePower owner instId] else []
      | _ => [] }

/-- `ChainsOfBindingPower` (`ChainsOfBindingPower.cs:20-119`): at most `Amount` cards
    drawn by the owner on its own side turn become Bound; the first Bound play consumes
    the permission, and the owner's side-turn end resets it and clears Bound. -/
private def boundCardsThisTurnKey : String := "chains.cardsThisTurn"
private def boundCardPlayedKey : String := "chains.boundCardPlayed"

private def chainsOfBindingBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner instId _ =>
          match cs.findCreature owner with
          | none => []
          | some ownerCreature =>
              let count := ctx.internalData.getNatD boundCardsThisTurnKey 0
              if ownerCreature.playerId == some card.ownerId && cs.currentSide == ownerCreature.side &&
                  (count : Int) < ctx.amount && card.affliction.isNone then
                [ .afflictCard card.ownerId card.instanceId boundAffliction
                , .updatePowerData owner instId
                    [(boundCardsThisTurnKey, some (.nat (count + 1)))] ]
              else []
      | _ => []
  , beforeCardPlayed := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner instId _ =>
          if !card.isDupe &&
              (cs.findPlayer card.ownerId).any (·.creatureId == owner) &&
              card.affliction.any (·.modelId == boundAffliction.modelId) then
            [.updatePowerData owner instId [(boundCardPlayedKey, some (.bool true))]]
          else []
      | _ => []
  , shouldPlay := fun ctx cs card _ =>
      match ctx.ref with
      | .power owner _ _ =>
          if !(cs.findPlayer card.ownerId).any (·.creatureId == owner) then true
          else if !card.affliction.any (·.modelId == boundAffliction.modelId) then true
          else !ctx.internalData.getBoolD boundCardPlayedKey false
      | _ => true
  , beforeSideTurnEnd := fun ctx cs _ participants =>
      match ctx.ref with
      | .power owner instId _ =>
          if participants.contains owner then
            match (cs.findCreature owner).bind (·.playerId) with
            | none => []
            | some pid =>
                [ .updatePowerData owner instId
                    [(boundCardPlayedKey, none), (boundCardsThisTurnKey, none)]
                , .clearPlayerAffliction pid boundAffliction.modelId ]
          else []
      | _ => [] }

def gloryCardPowerEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("CHAINS_OF_BINDING_POWER", fun _ => chainsOfBindingBehavior)
  , ("DAMPEN_POWER", fun _ => dampenBehavior)
  , ("GALVANIC_POWER", fun _ => galvanicBehavior)
  , ("HEX_POWER", fun _ => hexBehavior) ]

end Sts2Model.Content
