/-
  Monster-listener hook behaviors.
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Monsters/*.cs`
-/
import Sts2Model.Hook.Behavior

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def aeonglassBehavior : HookBehavior :=
  { afterCardGenerated := fun ctx card _ =>
      if card.modelId == ModelId.mkCard "WITHER" && ctx.escalation > 0 then
        [.addCombatCardDamage card.ownerId card.instanceId (Dec.ofNat (3 * ctx.escalation))]
      else [] }

/-- Queen.cs:240–256 only interrupts the support intent, not the opening debuffs. -/
private def queenBehavior : HookBehavior :=
  { afterDeath := fun ctx cs dead _ _ =>
      match ctx.ownerId.bind cs.findCreature with
      | some queen =>
          if queen.isAlive && dead.modelId == ModelId.mkMonster "TORCH_HEAD_AMALGAM" &&
              queen.monster.any (·.nextMoveId == "BURN_BRIGHT_FOR_ME_MOVE") then
            [.setMonsterMove queen.id "ENRAGE_MOVE"]
          else []
      | none => [] }

def monsterHookEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("AEONGLASS", fun _ => aeonglassBehavior)
  , ("QUEEN", fun _ => queenBehavior) ]

end Sts2Model.Content
