/-
  CombatManager turn state machine: turn setup, two-phase player turn end,
  hand flush & Retain, Ethereal exhaust, enemy turn execution, extra turns,
  and PendingLoss / ShouldStopCombatFromEnding win-condition checks.
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Combat/CombatManager.cs`
-/
import Sts2Model.Core.Enums
import Sts2Model.Model.State
import Sts2Model.Hook.Pipeline
import Sts2Model.Command.CreatureCmd
import Sts2Model.Command.CardCmd
import Sts2Model.Command.PowerCmd
import Sts2Model.Command.OrbCmd
import Sts2Model.Combat.GameAction
import Sts2Model.Mechanics.Orbs
import Sts2Model.Mechanics.Necrobinder
import Sts2Model.Mechanics.Regent

namespace Sts2Model.Combat

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Mechanics

/-- Outcome of checking win/loss condition in `CombatManager.CheckWinCondition`. -/
inductive CombatOutcome where
  | ongoing
  | victory
  | defeat
  deriving Repr, DecidableEq, Inhabited

/-- Set `PlayerTurnPhase` for every player in combat. Ref: `CombatManager.SetPhaseForAllPlayers`. -/
def setPhaseForAllPlayers (cs : CombatState) (phase : PlayerTurnPhase) : CombatState :=
  { cs with
    players := cs.players.map fun p =>
      match p.combatState with
      | none     => p
      | some pcs => { p with combatState := some { pcs with phase := phase } } }

def setPlayerPhase (cs : CombatState) (pid : PlayerId) (phase : PlayerTurnPhase) : CombatState :=
  cs.updatePlayer pid fun p =>
    match p.combatState with
    | none     => p
    | some pcs => { p with combatState := some { pcs with phase := phase } }

private def runCombatClosePhase (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List (ModId × ModelId)) (combatListeners : Bool)
    (hook : HookBehavior → ListenerCtx → CombatState → List HookEffect) : CombatState :=
  let run : RunState :=
    { players := cs.players, modifiers := cs.modifiers, badges := cs.badges, runModels := cs.runModels
    , dominion := cs.dominion }
  let refs := if combatListeners then snapshotRunListeners run (some cs) [] mods
    else snapshotRunListeners run none mods
  refs.foldl (fun s ref =>
    if containsRunDeckListener s ref || containsListener s ref then
      executeHookEffects s reg (hook (reg ref.modelId) (resolveListenerCtx s ref) s) mods
    else s) cs

/-- Ref: `CombatManager.CheckWinCondition(CombatTurnState)`.
    Loss (`pendingLoss`) always takes priority over victory; `ShouldStopCombatFromEnding` can block victory. -/
def checkWinCondition (cs : CombatState) (reg : BehaviorRegistry)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState × CombatOutcome :=
  if !cs.isInProgress then (cs, .ongoing)
  else if cs.pendingLoss.isSome then
    let cs' := { cs with
      isInProgress := false
      isEnding := true
      pendingLoss := none }
    (setPhaseForAllPlayers cs' .none, .defeat)
  else if isCombatEnding cs reg modSubscribers then
    let cs' := { cs with
      isInProgress := false
      isEnding := true }
    let ready := setPhaseForAllPlayers cs' .none
    let revived := ready.players.foldl (fun s player =>
      match s.findCreature player.creatureId with
      | some c =>
          if c.isDead && c.maxHp > 0 then
            (heal s c.id Dec.one).updatePlayer player.playerId fun p => { p with isActiveForHooks := true }
          else s
      | none => s) ready
    let ended := runCombatClosePhase revived reg modSubscribers true HookBehavior.afterCombatEnd
    -- Ended timelines retain the final combat projection; victory hooks see run listeners,
    -- not the temporary piles and powers that the live game clears before this stage.
    let early := runCombatClosePhase ended reg modSubscribers false HookBehavior.afterCombatVictoryEarly
    let victory := runCombatClosePhase early reg modSubscribers false HookBehavior.afterCombatVictory
    (victory, .victory)
  else
    (cs, .ongoing)

/-- Check if all players are dead and mark `pendingLoss` if so. -/
def checkAllPlayersDead (cs : CombatState) : CombatState :=
  if cs.isInProgress && cs.players.all (fun p =>
      match cs.findCreature p.creatureId with
      | some c => c.isDead
      | none   => true) then
    { cs with pendingLoss := cs.pendingLoss.orElse (fun _ => some ⟨0⟩) }
  else cs

/-- `Creature.BeforeTurnStart`: snapshot the powers already present on participants. -/
def snapshotTurnStartPowers (cs : CombatState) (side : CombatSide)
    (only : Option (List CreatureId) := none) : CombatState :=
  let record (c : Creature) : Creature :=
    if only.all (·.contains c.id) then
      { c with powers := c.powers.map fun p => { p with amountOnTurnStart := p.amount } }
    else c
  match side with
  | .player => { cs with allies := cs.allies.map record }
  | .enemy => { cs with enemies := cs.enemies.map record }
  | .none => cs

/-- Start-of-turn block clear respecting `ShouldClearBlock` (skipped on Player Turn 1).
    Ref: `Creature.AfterTurnStart(CombatSide)` (`Creature.cs` lines 685-696). -/
def clearTurnStartBlock (cs : CombatState) (reg : BehaviorRegistry) (side : CombatSide)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  (cs.getTeammatesOf side).foldl (fun (acc : CombatState) (c : Creature) =>
    clearCreatureTurnStartBlock acc reg side c modSubscribers) cs
where
  clearCreatureTurnStartBlock (acc : CombatState) (reg : BehaviorRegistry)
      (side : CombatSide) (c : Creature) (modSubscribers : List (ModId × ModelId)) : CombatState :=
    let isPlayerTurn1 : Bool :=
      match (c.playerId.bind acc.findPlayer).bind (·.combatState) with
      | some pcs => side == .player && pcs.turnNumber == 1
      | none     => false
    if isPlayerTurn1 = true then acc
    else
      match shouldClearBlock acc reg c modSubscribers with
      | (true, _) => acc.updateCreature c.id (fun cr => { cr with block := 0 })
      | (false, some preventer) =>
          if !containsListener acc preventer then acc
          else
            match (reg preventer.modelId).afterPreventingBlockClear (resolveListenerCtx acc preventer) c with
            | none => acc
            | some amount => loseBlock acc reg c.id (Dec.ofNat amount) none modSubscribers
      | (false, none) => acc

/-- The first three side-start phases: snapshot power amounts, run
    `BeforeSideTurnStart`, clear all participants' block, then dispatch `AfterBlockCleared`. -/
def prepareSideTurn (cs : CombatState) (reg : BehaviorRegistry) (side : CombatSide)
    (modSubscribers : List (ModId × ModelId) := []) (only : Option (List CreatureId) := none) : CombatState :=
  if !cs.isInProgress then cs
  else
    let prepared := snapshotTurnStartPowers cs side only
    let participants := match only with
      | some ids => ids
      | none => (cs.getTeammatesOf side).map (·.id)
    let before := runSnapshotHooks (snapshotCombatListeners prepared modSubscribers) prepared fun s ref =>
      let ctx := resolveListenerCtx s ref
      let hook := reg ref.modelId
      let next := executeHookEffects s reg (hook.beforeSideTurnStart ctx s side participants) modSubscribers
      executeCardPileHookSteps next reg (hook.beforeSideTurnStartPile ctx next side participants) modSubscribers
    let cleared := participants.foldl (fun s cid =>
      (s.findCreature cid).elim s fun c =>
        clearTurnStartBlock.clearCreatureTurnStartBlock s reg side c modSubscribers) before
    participants.foldl (fun state cid =>
      runSnapshotHooks (snapshotCombatListeners state modSubscribers) state fun s ref =>
        match s.findCreature cid with
        | none => s
        | some creature =>
            let effects := (reg ref.modelId).afterBlockCleared (resolveListenerCtx s ref) s creature
            executeHookEffects s reg effects modSubscribers) cleared

/-- After room entry, run each creature's setup before the two `BeforeCombatStart` phases. -/
def runCombatOpeningHooks (cs : CombatState) (rs : RunState) (registry : CombatState → BehaviorRegistry)
    (afterCreatureAdded : CombatState → CombatState := id) : CombatState :=
  let runPhase (state : CombatState) (includeCombat : Bool)
      (f : HookBehavior → ListenerCtx → CombatState → List HookEffect)
      (pileF : Option (HookBehavior → ListenerCtx → CombatState → List CardPileHookStep) := none) :=
    let snapshot := snapshotRunListeners { rs with players := state.players }
      (if includeCombat then some state else none)
    snapshot.foldl (fun s ref =>
      if containsRunDeckListener s ref || containsListener s ref then
        let reg := registry s
        let next := executeHookEffects s reg (f (reg ref.modelId) (resolveListenerCtx s ref) s)
        match pileF with
        | none => next
        | some pf =>
            let reg' := registry next
            executeCardPileHookSteps next reg' (pf (reg' ref.modelId) (resolveListenerCtx next ref) next)
      else s) state
  let entered := runPhase cs false HookBehavior.afterCombatRoomEntered
  let normal := runPhase (afterCreatureAdded entered) true HookBehavior.beforeCombatStart
    (some HookBehavior.beforeCombatStartPile)
  runPhase normal true HookBehavior.beforeCombatStartLate

/-- Opening draw order: Imbued goes to the bottom in original order and takes
    precedence over Innate. Repeated moves to the top reverse the remaining Innates. -/
def prepareOpeningDraw (draw : List CardInstance) (count : Dec) : List CardInstance × Dec :=
  let goesLast := fun (c : CardInstance) => c.enchantment.any (·.modelId == ModelId.mkEnchantment "IMBUED")
  let adjust (n : Nat) :=
    Dec.min (Dec.ofNat PlayerPiles.maxCardsInHand) (Dec.max count (Dec.ofNat n))
  if draw.any (fun c => c.hasKeyword .innate || goesLast c) then
    let (bottom, ordinary) := draw.partition goesLast
    let (innate, middle) := ordinary.partition (·.hasKeyword .innate)
    (innate.reverse ++ (middle ++ bottom), adjust innate.length)
  else (draw, adjust 0)

def afterModifyingHandDraw (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List ListenerRef) (modSubscribers : List (ModId × ModelId)) : CombatState :=
  if mods.isEmpty then cs
  else
    let snapshot := (snapshotCombatListeners cs modSubscribers).filter mods.contains
    runSnapshotHooks snapshot cs fun acc ref =>
      let effects := (reg ref.modelId).afterModifyingHandDraw (resolveListenerCtx acc ref) acc
      executeHookEffects acc reg effects modSubscribers

def afterEnergyReset (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId)) : CombatState :=
  let runPhase (s : CombatState) (hook : HookBehavior → ListenerCtx → Player → List HookEffect) :=
    if !s.isInProgress || s.isEnding then s
    else runSnapshotHooks (snapshotCombatListeners s modSubscribers) s fun acc ref =>
      match acc.findPlayer pid with
      | none => acc
      | some p =>
          executeHookEffects acc reg (hook (reg ref.modelId) (resolveListenerCtx acc ref) p) modSubscribers
  runPhase (runPhase cs HookBehavior.afterEnergyReset) HookBehavior.afterEnergyResetLate

def applyOneBeforeHandDrawEffect (state : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (mods : List (ModId × ModelId)) : BeforeHandDrawEffect → Except String CombatState
  | .generate model count pile pos noCreator => pure <| count.fold (fun _ _ s =>
      if !s.isInProgress then s
      else match makeCardFromReg reg model pid s.nextInstanceId with
        | none => s
        | some card => finishGeneratedCard (fun _ => reg) s.allocInstanceId.2 card (if noCreator then none else some pid) pile pos) state
  | .generateBatch models pile pos requireOngoing => do
      if state.isInProgress && !(requireOngoing && isCombatEnding state reg mods) then
        let mut s := state
        let mut cards := #[]
        -- Native batches construct all cards before the first generation listener.
        for (model, count) in models do
          for _ in [:count] do
            if let some card := makeCardFromReg reg model pid s.nextInstanceId then
              cards := cards.push card
              s := s.allocInstanceId.2
        return cards.foldl (fun current card =>
          finishGeneratedCard (fun _ => reg) current card (some pid) pile pos) s
      else return state
  | .generateRandomFromList entries count upgradedCount pile pos => do
      let mut s := state
      if s.isInProgress && !entries.isEmpty then
        for i in [:count] do
          if s.isInProgress then
            let some rng := s.combatCardSelectionRng | throw "missing combat card selection RNG"
            let (idx, nextRng) := rng.nextInt entries.length
            let withRng := { s with combatCardSelectionRng := some nextRng }
            if let some entry := entries[idx]? then
              if let some raw := makeCardFromReg reg entry pid withRng.nextInstanceId then
                let card ← if i < upgradedCount then upgradeCardWith (upgradeSpecFromReg reg) raw else pure raw
                s := finishGeneratedCard (fun _ => reg) withRng.allocInstanceId.2 card (some pid) pile pos mods
              else s := withRng
            else s := withRng
      return s
  | .generateDistinctFromList entries count pile pos => do
      if state.isInProgress && !entries.isEmpty && count > 0 then
        let some genRng := state.combatCardGenerationRng | throw "missing combat card generation RNG"
        let (picked, nextRng) := Rng.takeRandom entries count genRng
        let mut allocated := { state with combatCardGenerationRng := some nextRng }
        let mut cards : Array CardInstance := #[]
        for entry in picked do
          if let some card := makeCardFromReg reg entry pid allocated.nextInstanceId then
            cards := cards.push card
            allocated := allocated.allocInstanceId.2
        return cards.foldl (fun current card =>
          finishGeneratedCard (fun _ => reg) current card (some pid) pile pos mods) allocated
      else return state
  | .run eff => pure (executeHookEffects state reg [eff] mods)
  | .cloneStoredCard template count pile pos => pure <| count.fold (fun _ _ s =>
      if !s.isInProgress then s
      else
        let (clone, allocated) := allocCombatCardClone s template
        finishGeneratedCard (fun _ => reg) allocated clone (some pid) pile pos mods true) state
  | .moveCardToHand targetPid cid => pure <|
      if state.isInProgress && !state.isEnding && !isCombatEnding state reg mods then
        state.updatePlayer targetPid fun p =>
          if !(state.findCreature p.creatureId).any Creature.isAlive then p
          else { p with combatState := p.combatState.map fun pcs =>
            match pcs.piles.findPileOf cid with
            | none | some .hand => pcs
            | some _ =>
                let dest := if pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then .discard else .hand
                { pcs with piles := (moveCard pcs.piles cid dest .bottom).1 } }
      else state
  | .removePower ownerId instId => pure (removePowerCommand state reg ownerId (·.instanceId == instId) mods)
  | .drawFreePower targetPid => do
      if !state.isInProgress || state.isEnding || isCombatEnding state reg mods then return state
      let some player := state.findPlayer targetPid | return state
      if !(state.findCreature player.creatureId).any Creature.isAlive then return state
      let some pcs := player.combatState | return state
      let powers := pcs.piles.draw.filter (·.cardType == .power)
      if powers.isEmpty then return state
      let nonInnate := powers.filter (!·.hasKeyword .innate)
      let pool := if nonInnate.isEmpty then powers else nonInnate
      let some rng := state.combatCardSelectionRng | throw "missing combat card selection RNG"
      let (some picked, nextRng) := rng.nextItem pool | return state
      let dest : PileType := if pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then .discard else .hand
      let nextState : CombatState := { state with combatCardSelectionRng := some nextRng }
      return nextState.updatePlayer targetPid fun p =>
        { p with combatState := p.combatState.map fun st =>
            { st with piles := (moveCard st.piles picked.instanceId dest .bottom
              CardInstance.setToFreeThisCombat).1 } }
  | .generateRepeatedDistinctFromList entries count keyword pile pos => do
      if state.isInProgress && !entries.isEmpty && count > 0 then
        let some genRng := state.combatCardGenerationRng | throw "missing combat card generation RNG"
        let mut rng := genRng
        let mut allocated := state
        let mut cards : Array CardInstance := #[]
        for _ in [:count] do
          let (picked, nextRng) := Rng.takeRandom entries 1 rng
          rng := nextRng
          if let some entry := picked.head? then
            if let some raw := makeCardFromReg reg entry pid allocated.nextInstanceId then
              let card := keyword.elim raw raw.addKeyword
              cards := cards.push card
              allocated := allocated.allocInstanceId.2
        allocated := { allocated with combatCardGenerationRng := some rng }
        return cards.foldl (fun current card =>
          finishGeneratedCard (fun _ => reg) current card (some pid) pile pos mods) allocated
      else return state
  | .choosePower .. | .chooseDistinctFromListToHand .. | .chooseDrawToHandAndRemovePower .. =>
      throw "interactive beforeHandDraw choice requires setupPlayerTurnResumable"

def runBeforeHandDraw (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (mods : List (ModId × ModelId)) : Except String CombatState := do
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg mods then return cs
  let mut state := cs
  for ref in snapshotCombatListeners cs mods do
    if containsListener state ref then
      if let some player := state.findPlayer pid then
        let effects := (reg ref.modelId).beforeHandDraw (resolveListenerCtx state ref) state player
        for effect in effects do
          state ← applyOneBeforeHandDrawEffect state reg pid mods effect
  return state

def setupPlayerTurnEnergy (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  match cs.findPlayer pid with
  | none => cs
  | some original =>
      match original.combatState with
      | none => cs
      | some pcs =>
          let cs1 := setPlayerPhase cs pid .start
          let maxEnergy := (modifyMaxEnergy cs1 reg original (Dec.ofNat pcs.baseMaxEnergy) modSubscribers).truncate.toNat
          let energy := if shouldPlayerResetEnergy cs1 reg original modSubscribers then maxEnergy
                        else pcs.energy + maxEnergy
          let cs2 := cs1.updatePlayer pid fun p =>
            { p with combatState := p.combatState.map fun st => { st with energy, playedTagsThisTurn := [] } }
          afterEnergyReset cs2 reg pid modSubscribers

/-- Prepare opening hand draw count & Innate/Imbued ordering without drawing yet. -/
def preparePlayerTurnHandDraw (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (baseDraw : Nat := 5) (modSubscribers : List (ModId × ModelId) := []) : CombatState × Nat :=
  match cs.findPlayer pid with
  | none => (cs, 0)
  | some player =>
      let (requested, mods) := modifyHandDraw cs reg player (Dec.ofNat baseDraw) modSubscribers
      let cs3 := afterModifyingHandDraw cs reg mods modSubscribers
      let (beforeDraw, draws) :=
        match (cs3.findPlayer pid).bind (·.combatState) with
        | some st =>
            if st.turnNumber == 1 then
              let (draw, count) := prepareOpeningDraw st.piles.draw requested
              let next := cs3.updatePlayer pid fun p => { p with combatState := some { st with piles.draw := draw } }
              (next, count)
            else (cs3, requested)
        | none => (cs3, requested)
      -- Draw draws ceil(count) cards for positive decimal counts, not truncate(count).
      let count := if draws.mantissa ≤ 0 then 0
                   else ((draws.mantissa.toNat - 1) / (10 ^ draws.scale)) + 1
      (beforeDraw, count)

def drawPlayerTurnHand (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (baseDraw : Nat := 5) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  let (beforeDraw, count) := preparePlayerTurnHandDraw cs reg pid baseDraw modSubscribers
  (drawCards beforeDraw reg pid count true modSubscribers).1

/-- `Hook.cs:933–956`: finish one listener, including any choices, before the next. -/
def runPlayerTurnStartListener (state : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (ref : ListenerRef) (mods : List (ModId × ModelId)) :
    Except String (CombatState × List TurnStartChoiceEffect) := do
  if !containsListener state ref then return (state, [])
  let some player := state.findPlayer pid | return (state, [])
  let behavior := reg ref.modelId
  let effects ← behavior.afterPlayerTurnStart (resolveListenerCtx state ref) state player
  let current := if effects.isEmpty then state else executeHookEffects state reg effects mods
  if !current.isInProgress || current.isEnding || isCombatEnding current reg mods then return (current, [])
  let some live := current.findPlayer pid | return (current, [])
  let steps := behavior.afterPlayerTurnStartPile (resolveListenerCtx current ref) current live
  let next := if steps.isEmpty then current else executeCardPileHookSteps current reg steps mods
  let some owner := next.findPlayer pid | return (next, [])
  return (next, behavior.afterPlayerTurnStartChoice (resolveListenerCtx next ref) next owner)

def finishPlayerTurnSetup (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId) := []) : Except String CombatState := do
  let mut current := cs
  for ref in snapshotCombatListeners cs modSubscribers do
    if !current.isInProgress || current.isEnding || isCombatEnding current reg modSubscribers then break
    if containsListener current ref then
      if let some player := current.findPlayer pid then
        let effects ← (reg ref.modelId).afterPlayerTurnStartLate (resolveListenerCtx current ref) current player
        unless effects.isEmpty do
          current := executeHookEffects current reg effects modSubscribers
  return setPlayerPhase (setPlayerPhase current pid .autoPrePlay) pid .play

/-- Reset energy, modify and draw the opening hand, then move to `AutoPrePlay`/`Play`.
    Ref: `CombatManager.SetupPlayerTurn` and `CardPileCmd.DrawInternal`. -/
def setupPlayerTurn (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (baseDraw : Nat := 5) (modSubscribers : List (ModId × ModelId) := []) : Except String CombatState := do
  if !cs.isInProgress then return cs
  let some original := cs.findPlayer pid | return cs
  if original.combatState.isNone || (cs.findCreature original.creatureId).any (·.isDead) then return cs
  let energized := setupPlayerTurnEnergy cs reg pid modSubscribers
  let prepared ← runBeforeHandDraw energized reg pid modSubscribers
  let cs4 := drawPlayerTurnHand prepared reg pid baseDraw modSubscribers
  let mut started := cs4
  for ref in snapshotCombatListeners cs4 modSubscribers do
    if !started.isInProgress || started.isEnding || isCombatEnding started reg modSubscribers then break
    let (next, choices) ← runPlayerTurnStartListener started reg pid ref modSubscribers
    unless choices.isEmpty do throw "interactive turn start requires setupPlayerTurnResumable"
    started := next
  finishPlayerTurnSetup started reg pid modSubscribers

/-- Mark player ready to end turn. Ref: `CombatManager.SetReadyToEndTurn`. -/
def setReadyToEndTurn (cs : CombatState) (pid : PlayerId) (canBackOut : Bool := true) : CombatState :=
  let updated :=
    if cs.turnReady.any (·.playerId == pid) then
      cs.turnReady.map fun r =>
        if r.playerId == pid then { r with readyToEnd := true, canBackOut := canBackOut } else r
    else
      cs.turnReady ++ [{ playerId := pid, readyToEnd := true, canBackOut := canBackOut }]
  { cs with turnReady := updated }

/-- Undo ready-to-end-turn if `canBackOut = true`. Ref: `CombatManager.TryUndoReadyToEndTurn`. -/
def tryUndoReadyToEndTurn (cs : CombatState) (pid : PlayerId) : CombatState × Bool :=
  match cs.turnReady.find? (·.playerId == pid) with
  | none => (cs, false)
  | some r =>
      if !r.readyToEnd || !r.canBackOut then (cs, false)
      else
        let updated := cs.turnReady.map fun x =>
          if x.playerId == pid then { x with readyToEnd := false } else x
        ({ cs with turnReady := updated }, true)

def allPlayersReadyToEndTurn (cs : CombatState) : Bool :=
  cs.players.all fun p =>
    cs.turnReady.any fun r => r.playerId == p.playerId && r.readyToEnd

/-- Phase one (`CombatManager.DoTurnEnd`): player orb passives, ordinary Ethereal
    exhaust, then in-hand effects and their own result piles. -/
def endPlayerTurnPhaseOne (cs : CombatState) (reg : BehaviorRegistry)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if !cs.isInProgress || cs.currentSide != .player then cs
  else
    let cs1 := setPhaseForAllPlayers cs .autoPostPlay
    let cs2 := setPhaseForAllPlayers cs1 .«end»
    cs2.players.foldl (fun acc p =>
      let state := triggerTurnEndOrbs acc reg p.playerId modSubscribers
      if isCombatEnding state reg modSubscribers then state
      else match (state.findPlayer p.playerId).bind (·.combatState) with
      | none => state
      | some pcs =>
          let (ending, ordinary) := pcs.piles.hand.partition fun c => (reg c.modelId).hasTurnEndInHandEffect
          let afterEthereal := ordinary.foldl (fun s c =>
            if cardHasKeywordInCombat s reg c .ethereal modSubscribers &&
                shouldEtherealTrigger state reg c modSubscribers
            then (exhaustCard s reg p.playerId c.instanceId true modSubscribers).1
            else s) state
          ending.foldl (fun s c =>
            if isCombatEnding s reg modSubscribers || !(s.findCreature p.creatureId).any Creature.isAlive then s
            else
              let inPlay := s.updatePlayer p.playerId fun pl =>
                { pl with combatState := pl.combatState.map fun st =>
                    { st with piles := (moveCard st.piles c.instanceId .play).1 } }
              let resolved := checkAllPlayersDead (executeHookEffects inPlay reg
                ((reg c.modelId).onTurnEndInHand inPlay c) modSubscribers (some c))
              if isCombatEnding resolved reg modSubscribers || !(resolved.findCreature p.creatureId).any Creature.isAlive
              then resolved
              else if cardHasKeywordInCombat resolved reg c .ethereal modSubscribers then
                (exhaustCard resolved reg p.playerId c.instanceId true modSubscribers).1
              else discardCard resolved p.playerId c.instanceId) afterEthereal) cs2

private def runSideEndHookPhase (cs : CombatState) (reg : BehaviorRegistry)
    (side : CombatSide) (participants : List CreatureId) (modSubscribers : List (ModId × ModelId))
    (hook : HookBehavior → ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect) : CombatState :=
  runSnapshotHooks (snapshotCombatListeners cs modSubscribers) cs fun s ref =>
    executeHookEffects s reg (hook (reg ref.modelId) (resolveListenerCtx s ref) s side participants) modSubscribers

private def cleanupTurnCosts (pcs : PlayerCombatState) : PlayerCombatState :=
  let clean := List.map CardInstance.endOfTurnCleanup
  { pcs with piles :=
      { draw := clean pcs.piles.draw, hand := clean pcs.piles.hand, discard := clean pcs.piles.discard
      , exhaust := clean pcs.piles.exhaust, play := clean pcs.piles.play } }

private def runAfterSideTurnEnd (cs : CombatState) (reg : BehaviorRegistry)
    (side : CombatSide) (participants : List CreatureId)
    (modSubscribers : List (ModId × ModelId)) : CombatState × CombatOutcome :=
  let next := runSnapshotHooks (snapshotCombatListeners cs modSubscribers) cs fun s ref =>
    let hook := reg ref.modelId
    let ctx := resolveListenerCtx s ref
    let next := executeHookEffects s reg (hook.afterSideTurnEnd ctx s side participants) modSubscribers
    executeCardPileHookSteps next reg (hook.afterSideTurnEndPile ctx s side participants) modSubscribers
  let late := runSnapshotHooks (snapshotCombatListeners next modSubscribers) next fun s ref =>
    let effects := (reg ref.modelId).afterSideTurnEndLate (resolveListenerCtx s ref) s side participants
    executeHookEffects s reg effects modSubscribers
  checkWinCondition (checkAllPlayersDead late) reg modSubscribers

/-- `CombatManager.EndPlayerTurnPhaseOneInternal`: all end-in-hand effects have
    completed before any player's `BeforeFlush`. Take a new listener snapshot per player. -/
private def runBeforeFlush (cs : CombatState) (reg : BehaviorRegistry)
    (modSubscribers : List (ModId × ModelId)) : CombatState :=
  cs.players.foldl (fun state p =>
    if !(state.findCreature p.creatureId).any Creature.isAlive then state
    else runSnapshotHooks (snapshotCombatListeners state modSubscribers) state fun acc ref =>
      match acc.findPlayer p.playerId with
      | none => acc
      | some player =>
          let effects := (reg ref.modelId).beforeFlush (resolveListenerCtx acc ref) acc player
          executeHookEffects acc reg effects modSubscribers) cs

/-- `AfterFlush`: the hand now contains just the cards retained during the flush.
    Bookmark observes their live local costs before temporary turn modifiers expire. -/
private def runAfterFlush (cs : CombatState) (player : Player) : Except String CombatState := do
  if !player.isActiveForHooks then return cs
  player.relics.foldlM (fun state relic => do
    if relic.isMelted || relic.modelId != ModelId.mkRelic "BOOKMARK" then return state
    let some pcs := (state.findPlayer player.playerId).bind (·.combatState) | return state
    let candidates := pcs.piles.hand.filter fun card =>
      !card.energyCost.costsX && card.energyCost.getWithModifiers card.isCanonical CostModifiers.localOnly > 0
    let (sampled, chosen) ← sampleCombatCard state candidates
    let some card := chosen | return sampled
    let hand := pcs.piles.hand.map fun current =>
      if current.instanceId == card.instanceId then
        { current with energyCost := current.energyCost.addUntilPlayed (-1) }
      else current
    return sampled.updatePlayer player.playerId fun p =>
      { p with combatState := some { pcs with piles.hand := hand } }) cs

/-- Phase 2 of ending player turn: flush hand to discard (respecting `Retain` and `ShouldFlush`),
    dispatch `AfterFlush`, clean up `EndOfTurn` modifiers, dispatch `AfterSideTurnEnd`, then switch sides.
    Ref: `CombatManager.EndPlayerTurnPhaseTwoInternal` and `SwitchFromPlayerToEnemySide`. -/
def endPlayerTurnPhaseTwo (cs : CombatState) (reg : BehaviorRegistry)
    (modSubscribers : List (ModId × ModelId) := []) : Except String (CombatState × CombatOutcome) := do
  if !cs.isInProgress || cs.currentSide != .player then return (cs, .ongoing)
  else
    let cs1 ← cs.players.foldlM (fun acc p => do
      let some pl := acc.findPlayer p.playerId | return acc
      if !(acc.findCreature pl.creatureId).any Creature.isAlive then return acc
      let some pcs := pl.combatState | return acc
      let flushed :=
        if shouldFlush acc reg pl modSubscribers then
          let toFlush := (pcs.piles.hand.filter fun card =>
            !cardHasKeywordInCombat acc reg card .retain modSubscribers).map (·.instanceId)
          toFlush.foldl (fun s cid => discardCard s pl.playerId cid) acc
        else acc
      let after ← runAfterFlush flushed pl
      return after.updatePlayer pl.playerId fun pr =>
        { pr with combatState := pr.combatState.map cleanupTurnCosts }) cs
    let (cs1, outcome) := runAfterSideTurnEnd cs1 reg .player (cs.players.map (·.creatureId)) modSubscribers
    if !cs1.isInProgress then return (cs1, outcome)
    let extraTurnEntries := cs1.players.filterMap fun p =>
      let (take, src?) := shouldTakeExtraTurn cs1 reg p modSubscribers
      if take then some (p, src?) else none
    if !extraTurnEntries.isEmpty then
      let extraTurnPlayers := extraTurnEntries.map Prod.fst
      let csExtra := extraTurnPlayers.foldl (fun acc p =>
        acc.updatePlayer p.playerId fun pr =>
          match pr.combatState with
          | none => pr
          | some st => { pr with combatState := some { st with turnNumber := st.turnNumber + 1 } }) cs1
      let csSwitched := { csExtra with currentSide := .player, turnReady := [] }
      let csAfterExtra := extraTurnEntries.foldl (fun acc (p, src?) =>
        match src? with
        | none => acc
        | some ref =>
            if containsListener acc ref then
              let livePlayer := (acc.findPlayer p.playerId).getD p
              let effects := (reg ref.modelId).afterTakingExtraTurn (resolveListenerCtx acc ref) livePlayer
              executeHookEffects acc reg effects modSubscribers
            else acc) csSwitched
      return (prepareSideTurn csAfterExtra reg .player modSubscribers
        (some (extraTurnPlayers.map (·.creatureId))), .ongoing)
    else
      let csEnemy := { setPhaseForAllPlayers cs1 .none with
        currentSide := .enemy
        turnReady := [] }
      return (prepareSideTurn csEnemy reg .enemy modSubscribers, .ongoing)

/-- End enemy turn: clean up & switch back to Player side (`roundNumber + 1`, `turnNumber + 1`).
    Ref: `CombatManager.EndEnemyTurnInternal` & `SwitchSides`. -/
def endEnemyTurn (cs : CombatState) (reg : BehaviorRegistry)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if !cs.isInProgress || cs.currentSide != .enemy then cs
  else
    let cs1 := cs.players.foldl (fun acc p =>
      acc.updatePlayer p.playerId fun pr =>
        match pr.combatState with
        | none => pr
        | some st => { pr with combatState := some { st with turnNumber := st.turnNumber + 1 } }) cs
    let csCleared : CombatState := { cs1 with
      enemies := cs1.enemies.map fun (c : Creature) =>
        { c with monster := c.monster.map fun (m : MonsterInfo) => { m with spawnedThisTurn := false } } }
    let cs2 := { csCleared with currentSide := .player, roundNumber := csCleared.roundNumber + 1 }
    prepareSideTurn cs2 reg .player modSubscribers

/-- Execute a single `GameAction` deterministically on `(CombatState, ActionExecutorState)`.
    Ref: `ActionExecutor.cs` & `PlayCardAction.cs` / `EndPlayerTurnAction.cs`. -/
def executeGameAction (cs : CombatState) (exec : ActionExecutorState) (reg : BehaviorRegistry)
    (act : GameAction)
    (cardEffect : CombatState → CardPlay → CombatState := fun s _ => s)
    (modSubscribers : List (ModId × ModelId) := []) :
    CombatState × ActionExecutorState :=
  if exec.isCanceled || exec.isPaused || !cs.isInProgress then
    (cs, exec)
  else
    let cs' :=
      match act with
      | .playCard pid cid tid =>
          (playCard cs reg pid cid tid cardEffect modSubscribers).1
      | .usePotion _ _ _ => cs
      | .discardPotion pid slotIdx =>
          (discardCombatPotion cs (fun _ => reg) pid slotIdx modSubscribers).1
      | .endPlayerTurn pid canBackOut =>
          setReadyToEndTurn cs pid canBackOut
      | .undoEndPlayerTurn pid =>
          (tryUndoReadyToEndTurn cs pid).1
      | .readyToBeginEnemyTurn pid =>
          let updated := cs.turnReady.map fun r =>
            if r.playerId == pid then { r with readyForEnemyTurn := true } else r
          { cs with turnReady := updated }
    let csChecked := (checkWinCondition (checkAllPlayersDead cs') reg modSubscribers).1
    (csChecked, { exec with executedCount := exec.executedCount + 1 })

/-- Execute a synchronized sequence of `GameAction`s deterministically. -/
def executeActionQueue (cs : CombatState) (exec : ActionExecutorState) (reg : BehaviorRegistry)
    (queue : ActionQueue)
    (cardEffect : CombatState → CardPlay → CombatState := fun s _ => s)
    (modSubscribers : List (ModId × ModelId) := []) :
    CombatState × ActionExecutorState :=
  queue.foldl (fun (s, e) act => executeGameAction s e reg act cardEffect modSubscribers) (cs, exec)

-- ============================================================================
-- Hook-Driven Side Turn Start / End Lifecycle
-- ============================================================================

/-- Execute start-of-side-turn hooks (`Poison` tick, `Plating` decay, `Plasma` orbs on player turn).
    Ref: `Hook.cs:1214–1225` (fresh normal and late passes) and `CombatManager.cs:805–814`. -/
def runSideTurnStartLifecycle (cs : CombatState) (reg : BehaviorRegistry) (side : CombatSide)
    (modSubscribers : List (ModId × ModelId) := [])
    (onlyParticipants : Option (List CreatureId) := none) : CombatState × CombatOutcome :=
  if !cs.isInProgress then (cs, .ongoing)
  else
    let participants := match onlyParticipants with
      | some ids => ids.filter fun id => (cs.findCreature id).any Creature.isAlive
      | none => (cs.getTeammatesOf side).filter (·.isAlive) |>.map (·.id)
    let cs1 :=
      if cs.isEnding || isCombatEnding cs reg modSubscribers then cs
      else runSnapshotHooks (snapshotCombatListeners cs modSubscribers) cs fun state ref =>
        let ctx := resolveListenerCtx state ref
        let hook := reg ref.modelId
        let effects := hook.afterSideTurnStart ctx state side participants
        let next := executeHookEffects state reg effects modSubscribers
        let afterPile := executeCardPileHookSteps next reg (hook.afterSideTurnStartPile ctx next side participants) modSubscribers
        forgeAfterSideTurnStart afterPile reg ref participants modSubscribers
    let late :=
      if cs1.isEnding || isCombatEnding cs1 reg modSubscribers then cs1
      else runSnapshotHooks (snapshotCombatListeners cs1 modSubscribers) cs1 fun state ref =>
        let effects := (reg ref.modelId).afterSideTurnStartLate (resolveListenerCtx state ref) state side participants
        executeHookEffects state reg effects modSubscribers
    let cs2 :=
      if side == .player then
        late.players.foldl (fun acc p =>
          if onlyParticipants.all (·.contains p.creatureId) then
            triggerTurnStartOrbs acc reg p.playerId modSubscribers
          else acc) late
      else late
    checkWinCondition (checkAllPlayersDead cs2) reg modSubscribers

/-- A finished Attack in the observed suffix proves that Ripple Basin does
    not trigger; otherwise an incomplete prefix cannot prove its absence. -/
def rippleBasinTurnNeedsHistory (cs : CombatState) : Bool :=
  cs.isInProgress && !cs.isEnding && cs.currentSide == .player && !cs.historyComplete &&
    cs.players.any fun p => p.isActiveForHooks && (cs.findCreature p.creatureId).any Creature.isAlive &&
      p.relics.any (fun r => !r.isMelted && r.modelId == ModelId.mkRelic "RIPPLE_BASIN") &&
      !cs.finishedCardTypeThisTurn p.playerId .attack

/-- Start a fresh combat from populated decks, creatures and items. A replay snapshot
    already in the play phase must not rerun these opening callbacks. -/
def beginCombat (cs : CombatState) (rs : RunState)
    (registry : CombatState → BehaviorRegistry) (afterCreatureAdded : CombatState → CombatState := id) :
    Except String (CombatState × CombatOutcome) := do
  let roomType :=
    if rs.currentRoom == .monster || rs.currentRoom == .elite || rs.currentRoom == .boss then rs.currentRoom
    else cs.roomType
  let cs := { cs with
    roomType := roomType
    combatEnergyCostsRng := some (cs.combatEnergyCostsRng.getD rs.rngSet.combatEnergyCosts)
    combatCardSelectionRng := some (cs.combatCardSelectionRng.getD rs.rngSet.combatCardSelection)
    combatCardGenerationRng := some (cs.combatCardGenerationRng.getD rs.rngSet.combatCardGeneration) }
  let opening := runCombatOpeningHooks cs rs registry afterCreatureAdded
  let start := prepareSideTurn opening (registry opening) .player
  let ready ← start.players.foldlM (fun s p => setupPlayerTurn s (registry s) p.playerId) start
  return runSideTurnStartLifecycle ready (registry ready) .player

/-- Execute end-of-side-turn hooks (`Plating` block, `BeforeTurnEnd` orbs, `Doom` execute,
    `Vulnerable`/`Weak`/`Frail` duration tick via `skipNextDurationTick`, `Intangible` decrement, `Ritual`).
    Ref: `CombatManager.cs` (`BeforeSideTurnEnd` + `OrbQueue.BeforeTurnEnd` + `AfterSideTurnEnd`). -/
def runSideTurnEndLifecycle (cs : CombatState) (reg : BehaviorRegistry) (side : CombatSide)
    (modSubscribers : List (ModId × ModelId) := []) : Except String (CombatState × CombatOutcome) := do
  if !cs.isInProgress then return (cs, .ongoing)
  else
    let participants := (cs.getTeammatesOf side).filterMap fun c =>
      if c.isAlive && (side != .player || c.isPlayer) then some c.id else none
    let phase := fun s hook => runSideEndHookPhase s reg side participants modSubscribers hook
    let sampled := phase cs (·.beforeSideTurnEndVeryEarly)
    let early := runSnapshotHooks (snapshotCombatListeners sampled modSubscribers) sampled fun s ref =>
      let hook := reg ref.modelId
      let ctx := resolveListenerCtx s ref
      let next := executeHookEffects s reg (hook.beforeSideTurnEndEarly ctx s side participants) modSubscribers
      (hook.beforeSideTurnEndEarlyExhaustHand ctx next side participants).foldl (fun st pid =>
        let handIds := ((st.findPlayer pid).bind (·.combatState)).elim [] fun pcs =>
          pcs.piles.hand.map (·.instanceId)
        handIds.foldl (fun st' cid => (exhaustCard st' reg pid cid false modSubscribers).1) st) next
    let normal := phase early (·.beforeSideTurnEnd)
    let (checked, outcome) := checkWinCondition (checkAllPlayersDead normal) reg modSubscribers
    if !checked.isInProgress then return (checked, outcome)
    else if side == .player then
      let (ended, outcome) := checkWinCondition (checkAllPlayersDead (endPlayerTurnPhaseOne checked reg modSubscribers))
        reg modSubscribers
      if !ended.isInProgress then return (ended, outcome)
      else
        let beforeFlush := runBeforeFlush ended reg modSubscribers
        let (ready, outcome) := checkWinCondition (checkAllPlayersDead beforeFlush) reg modSubscribers
        if !ready.isInProgress then return (ready, outcome)
        else endPlayerTurnPhaseTwo ready reg modSubscribers
    else
      let cleaned := { checked with players := checked.players.map fun p =>
        { p with combatState := p.combatState.map cleanupTurnCosts } }
      let afterParticipants := (cleaned.getTeammatesOf side).filterMap fun c => if c.isAlive then some c.id else none
      return runAfterSideTurnEnd cleaned reg side afterParticipants modSubscribers

end Sts2Model.Combat
