/-
  Multi-hit AttackCommand builder modeling `Core.Commands.Builders/AttackCommand.cs`.
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Commands.Builders/AttackCommand.cs`
-/
import Sts2Model.Core.Dec
import Sts2Model.Core.Enums
import Sts2Model.Model.State
import Sts2Model.Command.CardCmd
import Sts2Model.Model.History

namespace Sts2Model.Command

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

/-- Fluent attack command builder. Ref: `Core.Commands.Builders/AttackCommand.cs`. -/
structure AttackCommand where
  damagePerHit : Dec
  hitCount     : Nat := 1
  props        : ValueProp := DamageProps.card
  dealerId     : Option CreatureId := none
  cardSource   : Option CardInstance := none
  targetIds    : List CreatureId := []
  deriving Repr, DecidableEq

namespace AttackCommand

def attack (damagePerHit : Dec) : AttackCommand :=
  { damagePerHit := damagePerHit }

def fromCard (cmd : AttackCommand) (card : CardInstance) (dealerCid : CreatureId) : AttackCommand :=
  { cmd with cardSource := some card, dealerId := some dealerCid, props := DamageProps.card }

def fromMonster (cmd : AttackCommand) (dealerCid : CreatureId) : AttackCommand :=
  { cmd with dealerId := some dealerCid, props := DamageProps.monsterMove }

def withHitCount (cmd : AttackCommand) (n : Nat) : AttackCommand :=
  { cmd with hitCount := n }

def targeting (cmd : AttackCommand) (tids : List CreatureId) : AttackCommand :=
  { cmd with targetIds := tids }

/-- `AttackCommand.Execute` tests the end/death guard before starting the command. -/
def canExecute (cs : CombatState) (reg : BehaviorRegistry) (dealer : Option CreatureId)
    (modSubscribers : List (ModId × ModelId) := []) : Bool :=
  cs.isInProgress && !cs.isEnding && !isCombatEnding cs reg modSubscribers &&
    (dealer.bind cs.findCreature).any Creature.isAlive

abbrev AttackClaims := List (PowerInstanceId × List HookEffect)

/-- Bind the powers that observe this command and capture their starting amounts.
    The returned claims belong to this command only; damage modifiers read live amounts. -/
def begin (cs : CombatState) (attacker : CreatureId) (props : ValueProp)
    (source : Option CardInstance) : CombatState × AttackClaims := Id.run do
  if !props.isPoweredAttack then return (cs, [])
  let cardOwner := (source.filter (·.cardType == .attack)).bind fun card =>
    (cs.findPlayer card.ownerId).map (·.creatureId)
  let claim := fun ((state, claims) : CombatState × AttackClaims) (owner : CreatureId) =>
    match state.findCreature owner with
    | none => (state, claims)
    | some creature =>
      let fresh := creature.powers.filterMap fun p =>
        if (p.internalData.getOptOptNat InternalKey.boundAttackSource).isSome then none else
        let effects : List HookEffect := match p.modelId.entry with
          | "VIGOR_POWER" =>
              if owner == attacker then [.modifyPowerAmount owner p.instanceId (-p.amount)] else []
          | "AIM_POWER" =>
              if owner == attacker && props.fromArrow then [.modifyPowerAmount owner p.instanceId (-p.amount)] else []
          | "QUIETUS_POWER" =>
              if owner == attacker && props.fromArrow then [.removePower owner p.instanceId] else []
          | "GIGANTIFICATION_POWER" =>
              if cardOwner == some owner then
                [ .updatePowerData owner p.instanceId [(InternalKey.boundAttackSource, none)]
                , .modifyPowerAmount owner p.instanceId (-1) ]
              else []
          | _ => []
        if effects.isEmpty then none else some (p.instanceId, effects)
      if fresh.isEmpty then (state, claims) else
        let bound := creature.powers.map fun p =>
          if fresh.any (·.1 == p.instanceId) then
            { p with internalData := p.internalData.setOptOptNat InternalKey.boundAttackSource (some (source.map (·.instanceId))) }
          else p
        (state.updateCreature owner fun c => { c with powers := bound }, fresh ++ claims)
  let started := claim (cs, []) attacker
  return if cardOwner == some attacker then started else cardOwner.elim started (claim started)

structure Completion where
  combat : CombatState
  attack : AttackResolution
  history : List CombatHistoryEntryEx := []

/-- Dispatch attack-completion hooks without claiming an `AttackCommand` history entry.
    Receipt changes are visible only to later observers, not to the past damage/history. -/
def dispatchAfterAttack (cs : CombatState) (reg : BehaviorRegistry) (attack : AttackResolution)
    (modSubscribers : List (ModId × ModelId) := [])
    (claims : AttackClaims := []) : Completion :=
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg modSubscribers ||
      (!cs.players.isEmpty && cs.players.all (fun p => !(cs.findCreature p.creatureId).any Creature.isAlive))
  then ⟨cs, attack, []⟩ else
    let next := (snapshotCombatListeners cs modSubscribers).foldl (fun (active : Completion) ref =>
      let s := active.combat
      if !containsListener s ref then active else
      let effects := (reg ref.modelId).afterAttack (resolveListenerCtx s ref) s active.attack
      let next := effects.foldl (fun (current : Completion) effect =>
        match effect with
        | .run cmd =>
            { current with combat := executeHookEffects current.combat reg [cmd] modSubscribers }
        | .replaceReceiptGroups groups =>
            { current with attack := { current.attack with receiptGroups := groups } }
        | .generate pid model count pile =>
            if !((current.combat.findPlayer pid).bind (fun p =>
                current.combat.findCreature p.creatureId)).any Creature.isAlive then current
            else count.fold (fun _ _ (acc : Completion) =>
              let state := acc.combat
              if !state.isInProgress then acc else
              match makeCardFromReg reg model pid state.nextInstanceId with
              | none => acc
              | some card =>
                  let next := finishGeneratedCard (fun _ => reg) state.allocInstanceId.2 card
                    none pile .bottom modSubscribers
                  { acc with combat := next
                           , history := .cardGenerated state.roundNumber state.currentSide pid card.instanceId none ::
                               acc.history }) current) active
      match ref with
      | .power _ id _ =>
          (claims.find? (·.1 == id)).elim next fun (_, captured) =>
            { next with combat := executeHookEffects next.combat reg captured modSubscribers }
      | _ => next) ⟨cs, attack, []⟩
    { next with history := next.history.reverse }

/-- Complete an ordinary `AttackCommand` and record it before invoking AfterAttack. -/
def finish (cs : CombatState) (reg : BehaviorRegistry) (attack : AttackResolution)
    (modSubscribers : List (ModId × ModelId) := [])
    (claims : AttackClaims := []) : Completion :=
  dispatchAfterAttack (cs.recordHistory (.creatureAttacked cs.turnStamp attack.attacker))
    reg attack modSubscribers claims

/-- Execute `hitCount` successive strikes across `targetIds`. -/
def execute (cmd : AttackCommand) (cs : CombatState) (reg : BehaviorRegistry)
    (modSubscribers : List (ModId × ModelId) := []) :
    CombatState × List DamageResult :=
  if !canExecute cs reg cmd.dealerId modSubscribers then (cs, [])
  else match cmd.dealerId with
    | none => (cs, [])
    | some attacker =>
        let rec loop (n : Nat) (state : CombatState) (groups : List (List DamageResult)) :
            CombatState × List (List DamageResult) :=
          match n with
          | 0 => (state, groups.reverse)
          | k + 1 =>
              if !(state.findCreature attacker).any Creature.isAlive then (state, groups.reverse)
              else
                let (rawNext, results) :=
                  damage state reg cmd.targetIds cmd.damagePerHit cmd.props cmd.dealerId cmd.cardSource .all modSubscribers
                    (onDraw := some (fun s pid n => (drawCards s reg pid n false modSubscribers).1))
                    (onGenerate := some (fun s pid entry pile pos n => addGeneratedCardsFull (fun _ => reg) s pid entry pile pos n modSubscribers))
                let next := drainPowerReactions rawNext reg modSubscribers
                  (some fun s pid n => (drawCards s reg pid n false modSubscribers).1)
                if results.isEmpty then (next, groups.reverse)
                else loop k next (results :: groups)
        let (started, claims) := begin cs attacker cmd.props cmd.cardSource
        let hits := modifyAttackHitCount started reg cmd.cardSource cmd.hitCount modSubscribers
        let (settled, groups) := loop hits started []
        let side := (cmd.targetIds.head?.bind cs.findCreature).map (·.side)
        let done := finish settled reg ⟨attacker, cmd.props, cmd.cardSource, side, groups⟩ modSubscribers claims
        (done.combat, done.attack.results)

end AttackCommand
end Sts2Model.Command
