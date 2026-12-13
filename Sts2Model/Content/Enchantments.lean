/-
  Enchantment hook behaviors (Glam, Vigorous, Swift, Sown, Goopy, Slumbering Essence).
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Enchantments/*.cs`
-/
import Sts2Model.Hook.Behavior

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def disableOnPlayBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx _ card _ =>
      match ctx.ref with
      | .enchantment pid cid _ =>
          if card.instanceId == cid && card.ownerId == pid && card.enchantment.any (!·.disabled) then
            [.disableCardEnchantment pid cid] else []
      | _ => [] }

private def goopyBehavior : HookBehavior :=
  { afterCardPlayed := fun ctx _ card _ =>
      match ctx.ref with
      | .enchantment pid cid _ =>
          if card.instanceId == cid && card.ownerId == pid then
            [.advanceGoopy pid cid card.deckVersionId] else []
      | _ => [] }

private def slumberingEssenceBehavior : HookBehavior :=
  { beforeFlush := fun ctx _ player =>
      match ctx.ref with
      | .enchantment pid cid _ =>
          if pid == player.playerId && player.combatState.any (fun pcs =>
              pcs.piles.hand.any (·.instanceId == cid)) then
            [.modifyCardEnergyCost pid cid ⟨-1, .relative, .onlyWhenPlayed, false⟩]
          else []
      | _ => [] }

private def imbuedBehavior : HookBehavior :=
  { afterAutoPrePlay := fun ctx _ player =>
      match ctx.ref with
      | .enchantment pid cid _ =>
          if pid == player.playerId && player.combatState.any (·.turnNumber ≤ 1) then
            [.autoPlayCard pid cid]
          else []
      | _ => [] }

private def slitherBehavior : HookBehavior :=
  { afterCardDrawn := fun ctx cs card _ =>
      match ctx.ref with
      | .enchantment pid cid _ =>
          if card.instanceId == cid && card.ownerId == pid &&
              (cs.findPlayer pid).any (fun p => p.combatState.any fun pcs =>
                pcs.piles.hand.any (·.instanceId == cid)) then
            [.randomizeDrawnCardCost pid cid]
          else []
      | _ => [] }

def enchantmentEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("GLAM", fun _ => disableOnPlayBehavior)
  , ("VIGOROUS", fun _ => disableOnPlayBehavior)
  , ("SWIFT", fun _ => disableOnPlayBehavior)
  , ("SOWN", fun _ => disableOnPlayBehavior)
  , ("GOOPY", fun _ => goopyBehavior)
  , ("SLUMBERING_ESSENCE", fun _ => slumberingEssenceBehavior)
  , ("IMBUED", fun _ => imbuedBehavior)
  , ("SLITHER", fun _ => slitherBehavior)
  ]

end Sts2Model.Content
