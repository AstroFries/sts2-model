/-
  Orb channeling, evoking, capacity management, and passive triggering.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Commands/OrbCmd.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models/OrbModel.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/FocusPower.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Powers/HibernatePower.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Orbs/*.cs`

  After-channel callbacks are outside the modeled hook coverage here.
-/
import Sts2Model.Core.Dec
import Sts2Model.Model.State
import Sts2Model.Command.CreatureCmd
import Sts2Model.Command.PlayerCmd

namespace Sts2Model.Command

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

/-- Add orb slots up to `OrbQueue.maxCapacity = 10`. Ref: `OrbCmd.AddSlots`. -/
def addOrbSlots (cs : CombatState) (pid : PlayerId) (amount : Nat) : CombatState :=
  if cs.isEnding then cs
  else cs.updatePlayer pid fun p =>
    match p.combatState with
    | none => p
    | some pcs => { p with combatState := some { pcs with orbQueue := pcs.orbQueue.addCapacity amount } }

/-- Remove orb slots from the back. Ref: `OrbCmd.RemoveSlots`. -/
def removeOrbSlots (cs : CombatState) (pid : PlayerId) (amount : Nat) : CombatState :=
  if cs.isEnding then cs
  else cs.updatePlayer pid fun p =>
    match p.combatState with
    | none => p
    | some pcs => { p with combatState := some { pcs with orbQueue := pcs.orbQueue.removeCapacity amount } }

private def hibernatePowerModelId : ModelId := ModelId.mkPower "HIBERNATE_POWER"

/-- Focus adds its signed amount, floored at zero. Plasma bypasses `ModifyOrbValue`. -/
def modifyOrbValue (focus : Int) (kind : OrbKind) (baseVal : Dec) : Dec :=
  match kind with
  | .plasma => baseVal
  | _ => focusOrbValue focus baseVal

def effectivePassiveVal (focus : Int) (orb : OrbInstance) : Dec :=
  modifyOrbValue focus orb.kind orb.basePassive

/-- Dark stores its evoke value (already charged by Focus-aware passives); Glass evokes
    for twice its current effective passive value. -/
def effectiveEvokeVal (focus : Int) (orb : OrbInstance) : Dec :=
  match orb.kind with
  | .dark | .plasma => orb.baseEvoke
  | .glass => Dec.mul (effectivePassiveVal focus orb) (Dec.ofInt 2)
  | kind => modifyOrbValue focus kind orb.baseEvoke

private def orbEffectsStopped (cs : CombatState) (reg : BehaviorRegistry)
    (modSubscribers : List (ModId × ModelId)) : Bool :=
  cs.isEnding || !cs.isInProgress || isCombatEnding cs reg modSubscribers

/-- Apply one `OrbModel.Passive`, without modifying its trigger count.
    This bypasses `OrbCmd.Passive`'s dynamic end guard; after a lethal early orb a
    later Glass orb can still decay its stored value. -/
def triggerOrbPassive (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (orb : OrbInstance) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if !cs.isInProgress || cs.isEnding then cs
  else match cs.findPlayer pid with
    | none => cs
    | some player =>
        let pVal := match orb.kind with
          | .plasma => orb.basePassive
          | _ => modifyCombatOrbValue cs reg player orb.kind orb.basePassive modSubscribers
        match orb.kind with
        | .lightning => (lightningDamage cs reg player.creatureId pVal modSubscribers).1
        | .frost => frostBlock cs reg player pVal modSubscribers
        | .dark =>
            cs.updatePlayer pid fun p =>
              match p.combatState with
              | none => p
              | some pcs =>
                  let orbs' := pcs.orbQueue.orbs.map fun o =>
                    if o.instanceId == orb.instanceId then { o with baseEvoke := Dec.add o.baseEvoke pVal }
                    else o
                  { p with combatState := some { pcs with orbQueue := { pcs.orbQueue with orbs := orbs' } } }
        | .plasma => gainPlayerEnergy cs reg pid pVal modSubscribers
        | .glass =>
            if pVal ≤ Dec.zero then cs
            else
              let targets := cs.hittableEnemies.map (·.id)
              let csDecayed := cs.updatePlayer pid fun p =>
                match p.combatState with
                | none => p
                | some pcs =>
                    let orbs' := pcs.orbQueue.orbs.map fun o =>
                      if o.instanceId == orb.instanceId then
                        { o with basePassive := Dec.maxZero (Dec.sub o.basePassive Dec.one) }
                      else o
                    { p with combatState := some { pcs with orbQueue := { pcs.orbQueue with orbs := orbs' } } }
              (damage csDecayed reg targets pVal DamageProps.nonCardUnpowered (some player.creatureId) none .all modSubscribers).1
        | .custom _ => cs
where
  lightningDamage (cs : CombatState) (reg : BehaviorRegistry) (owner : CreatureId)
      (amount : Dec) (modSubscribers : List (ModId × ModelId)) : CombatState × Option CreatureId :=
    match cs.hittableEnemies with
    | [] => (cs, none)
    | first :: rest =>
        -- `Rng.NextItem` draws `NextInt(0, count)` even when there is just one target.
        let roll := cs.rng.nextInt (rest.length + 1)
        let target := (first :: rest)[roll.1]'(Rng.nextInt_lt cs.rng (Nat.zero_lt_succ rest.length))
        let (next, _) := damageSingleTarget { cs with rng := roll.2 } reg target.id amount
          DamageProps.nonCardUnpowered (some owner) none .all modSubscribers
        (next, some target.id)

  frostBlock (cs : CombatState) (reg : BehaviorRegistry) (player : Player)
      (amount : Dec) (modSubscribers : List (ModId × ModelId)) : CombatState :=
    let cs' := (gainBlock cs reg player.creatureId amount BlockProps.nonCardUnpowered none modSubscribers).1
    if (cs'.findCreature player.creatureId).any (·.hasPower hibernatePowerModelId) then
      cs'.players.foldl (fun acc pl =>
        if pl.playerId == player.playerId then acc
        else (gainBlock acc reg pl.creatureId amount BlockProps.nonCardUnpowered none modSubscribers).1) cs'
    else cs'

/-- `OrbCmd.Passive` checks the live combat before each call, without the turn-trigger multiplier.
    A named Lightning target does not consume the random target stream or retarget on death. -/
def activateOrbPassive (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (orb : OrbInstance) (target : Option CreatureId := none)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if orbEffectsStopped cs reg modSubscribers then cs
  else match target with
    | none => triggerOrbPassive cs reg pid orb modSubscribers
    | some cid =>
        if orb.kind != .lightning || !cs.enemies.any (fun c => c.isAlive && c.isHittableFlag) then cs
        else match cs.findPlayer pid with
          | none => cs
          | some player =>
              let value := modifyCombatOrbValue cs reg player .lightning orb.basePassive modSubscribers
              (damageSingleTarget cs reg cid value DamageProps.nonCardUnpowered
                (some player.creatureId) none .all modSubscribers).1

/-- `LoopPower` reads slot zero again for each call and does not apply passive-count modifiers. -/
def activateFirstOrbPassives (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId)) : Nat → CombatState → CombatState
  | 0, cs => cs
  | n + 1, cs =>
      if orbEffectsStopped cs reg modSubscribers then cs
      else
        let orb := ((cs.findPlayer pid).bind (·.combatState)).bind (·.orbQueue.orbs.head?)
        match orb with
        | none => cs
        | some first => activateFirstOrbPassives reg pid modSubscribers n (triggerOrbPassive cs reg pid first modSubscribers)

/-- Repeat a passive with the current value of the same orb instance (e.g. decaying Glass). -/
def repeatOrbPassive (reg : BehaviorRegistry) (pid : PlayerId) (iid : OrbInstanceId)
    (modSubscribers : List (ModId × ModelId)) : Nat → CombatState → CombatState
  | 0, cs => cs
  | n + 1, cs =>
      let current := (cs.findPlayer pid).bind (·.combatState) |>.bind
        (fun pcs => pcs.orbQueue.orbs.find? (·.instanceId == iid))
      match current with
      | none => cs
      | some orb => repeatOrbPassive reg pid iid modSubscribers n (triggerOrbPassive cs reg pid orb modSubscribers)

/-- `OrbModel.TriggerPassive` computes a count once before any activation. -/
def triggerOrbPassives (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (orb : OrbInstance) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if !cs.isInProgress || cs.isEnding then cs
  else (cs.findPlayer pid).elim cs fun player =>
    repeatOrbPassive reg pid orb.instanceId modSubscribers
      (modifyOrbPassiveTriggerCount cs reg player orb modSubscribers) cs

/-- A counted `OrbCmd.Passive` call for each slot in order, with its own combat-end check. -/
def activateCountedOrbQueue (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  match (cs.findPlayer pid).bind (·.combatState) with
  | none => cs
  | some pcs => pcs.orbQueue.orbs.foldl (fun s orb =>
      if orbEffectsStopped s reg modSubscribers then s
      else triggerOrbPassives s reg pid orb modSubscribers) cs

private def applyOrbEvokeCore (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (orb : OrbInstance) (modSubscribers : List (ModId × ModelId)) : CombatState × List CreatureId :=
  match cs.findPlayer pid with
  | none => (cs, [])
  | some player =>
      let eVal := match orb.kind with
        | .dark | .plasma => orb.baseEvoke
        | .glass => Dec.mul (modifyCombatOrbValue cs reg player .glass orb.basePassive modSubscribers) (Dec.ofInt 2)
        | kind => modifyCombatOrbValue cs reg player kind orb.baseEvoke modSubscribers
      match orb.kind with
      | .lightning =>
          let (next, target) := triggerOrbPassive.lightningDamage cs reg player.creatureId eVal modSubscribers
          (next, target.toList)
      | .frost =>
          let next := triggerOrbPassive.frostBlock cs reg player eVal modSubscribers
          let targets := if (next.findCreature player.creatureId).any (·.hasPower hibernatePowerModelId) then
            next.players.map (·.creatureId) else [player.creatureId]
          (next, targets)
      | .dark =>
          let lowestEnemy := cs.hittableEnemies.foldl (fun best cur =>
            match best with
            | none => some cur
            | some b => if cur.currentHp < b.currentHp then some cur else some b) none
          match lowestEnemy with
          | none => (cs, [])
          | some target =>
              let next := (damageSingleTarget cs reg target.id eVal DamageProps.nonCardUnpowered
                (some player.creatureId) none .all modSubscribers).1
              (next, [target.id])
      | .plasma => (gainPlayerEnergy cs reg pid eVal modSubscribers, [player.creatureId])
      | .glass =>
          if eVal ≤ Dec.zero then (cs, [])
          else
            let targets := cs.hittableEnemies.map (·.id)
            let next := (damage cs reg targets eVal DamageProps.nonCardUnpowered
              (some player.creatureId) none .all modSubscribers).1
            (next, targets)
      | .custom _ => (cs, [])

private def evokeWithCallbacks (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (orb : OrbInstance) (modSubscribers : List (ModId × ModelId)) : CombatState :=
  let (evoked, targets) := applyOrbEvokeCore cs reg pid orb modSubscribers
  runSnapshotHooks (snapshotCombatListeners evoked modSubscribers) evoked fun s ref =>
    match s.findPlayer pid with
    | none => s
    | some player =>
        match (reg ref.modelId).afterOrbEvokedDamage (resolveListenerCtx s ref) s player orb targets with
        | none => s
        | some (dealer, victims, amount) =>
            (damage s reg victims amount DamageProps.nonCardUnpowered (some dealer) none .all modSubscribers).1

/-- Apply an orb's evoke effect without changing the queue. -/
def applyOrbEvoke (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (orb : OrbInstance) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if orbEffectsStopped cs reg modSubscribers then cs
  else evokeWithCallbacks cs reg pid orb modSubscribers

/-- Evoke the front orb, removing it before applying its effect when requested.
    Ref: `OrbCmd.EvokeNext`. The callback observes the original evoke targets. -/
def evokeNextOrb (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (dequeue : Bool := true) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if orbEffectsStopped cs reg modSubscribers then cs
  else match cs.findPlayer pid |>.bind (·.combatState) with
    | none => cs
    | some pcs =>
        match pcs.orbQueue.orbs.head? with
        | none => cs
        | some frontOrb =>
            let cs1 :=
              if dequeue then
                cs.updatePlayer pid fun p =>
                  match p.combatState with
                  | none => p
                  | some st =>
                      let (q', _) := st.orbQueue.dequeueFront
                      { p with combatState := some { st with orbQueue := q' } }
              else cs
            evokeWithCallbacks cs1 reg pid frontOrb modSubscribers

private def dispatchOrbChanneled (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (orb : OrbInstance) (subs : List (ModId × ModelId)) : CombatState :=
  runSnapshotHooks (snapshotCombatListeners cs subs) cs fun s ref =>
    match ref with
    | .relic owner mid =>
      let ctx := resolveListenerCtx s ref
      match (reg mid).afterOrbChanneledRelic ctx s pid orb with
      | none => s
      | some (counter, amount) =>
        let next := s.setRelicCounter owner mid counter
        if amount ≤ Dec.zero then next
        else (damage next reg (next.hittableEnemies.map (·.id)) amount DamageProps.nonCardUnpowered
          ctx.ownerId none .all subs).1
    | _ => s

/-- Channel an orb, evoking the front orb first if `OrbQueue` is full.
    A successful enqueue records history before running `Hook.AfterOrbChanneled`. -/
def channelOrb (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (kind : OrbKind) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if orbEffectsStopped cs reg modSubscribers then cs
  else match cs.findPlayer pid with
    | none => cs
    | some player =>
        match player.combatState with
        | none => cs
        | some pcs =>
            let cs0 :=
              if player.baseOrbSlots == 0 && pcs.orbQueue.capacity == 0 then
                addOrbSlots cs pid 1
              else cs
            let cs1 :=
              match cs0.findPlayer pid |>.bind (·.combatState) with
              | some pcsNow =>
                  if pcsNow.orbQueue.isFull then evokeNextOrb cs0 reg pid true modSubscribers
                  else cs0
              | none => cs0
            -- A channel that began before combat ended still attempts the enqueue,
            -- including when the overflow evoke killed the last primary enemy.
            match cs1.findPlayer pid |>.bind (·.combatState) with
            | none => cs1
            | some st =>
                let orb := OrbInstance.mkDefault cs1.nextInstanceId kind
                let (q', enqueued) := st.orbQueue.tryEnqueue orb
                if !enqueued then cs1
                else
                  let (_, cs2) := cs1.allocInstanceId
                  let cs3 := cs2.updatePlayer pid fun p => { p with combatState := some { st with orbQueue := q' } }
                  let recorded := cs3.recordHistory (.orbChanneled cs3.roundNumber cs3.currentSide pid kind)
                  dispatchOrbChanneled recorded reg pid orb modSubscribers

/-- Evoke the back (most recently channeled) orb. Ref: `OrbCmd.EvokeLast`. -/
def evokeLastOrb (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (dequeue : Bool := true) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if orbEffectsStopped cs reg modSubscribers then cs
  else match cs.findPlayer pid |>.bind (·.combatState) with
    | none => cs
    | some pcs =>
        match pcs.orbQueue.popLast with
        | (_, none) => cs
        | (q', some lastOrb) =>
            let cs1 :=
              if dequeue then
                cs.updatePlayer pid fun p =>
                  match p.combatState with
                  | none => p
                  | some st => { p with combatState := some { st with orbQueue := q' } }
              else cs
            evokeWithCallbacks cs1 reg pid lastOrb modSubscribers

private def validRandomOrbs : List OrbKind :=
  [.lightning, .frost, .dark, .plasma, .glass]

/-- Channel a random orb using `combatOrbsRng` (matching `OrbModel.GetRandomOrb`). -/
def channelRandomOrb (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if orbEffectsStopped cs reg modSubscribers then cs
  else
    let rng0 := cs.combatOrbsRng.getD cs.rng
    let (idx, rng1) := rng0.nextInt validRandomOrbs.length
    let withRng := if cs.combatOrbsRng.isSome then { cs with combatOrbsRng := some rng1 } else { cs with rng := rng1 }
    match validRandomOrbs[idx]? with
    | none => withRng
    | some kind => channelOrb withRng reg pid kind modSubscribers

end Sts2Model.Command
