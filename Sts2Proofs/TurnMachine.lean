/-
  Formal proofs for CombatManager turn state machine & MonsterAI termination:
  - Legal turn phase transitions
  - Win/Loss mutual exclusion and `PendingLoss` priority over victory
  - `ShouldStopCombatFromEnding` blocks victory when primary enemies are dead
  - Acyclic well-formed `MonsterStateMachine` guaranteed termination on a `MoveState`
  All theorems proved in Lean 4 kernel with zero `sorry`.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Combat/CombatManager.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Combat/PlayerTurnPhase.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.MonsterMoves.MonsterMoveStateMachine/MonsterMoveStateMachine.cs`
-/
import Sts2Model.Combat.TurnLoop
import Sts2Model.Combat.MonsterAI
import Sts2Model.Content.Registry

namespace Sts2Proofs

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Combat
open Sts2Model.Mechanics
open Sts2Model.Content
open CombatState (playerOrbCapacities)

theorem snapshotTurnStartPowers_player_records_allies (cs : CombatState) :
    (snapshotTurnStartPowers cs .player).allies =
      cs.allies.map (fun c => { c with powers := c.powers.map fun p => { p with amountOnTurnStart := p.amount } }) ∧
    (snapshotTurnStartPowers cs .player).enemies = cs.enemies := by
  exact ⟨rfl, rfl⟩

theorem prepareSideTurn_noop_when_stopped (cs : CombatState) (reg : BehaviorRegistry)
    (side : CombatSide) (mods : List (ModId × ModelId)) (only : Option (List CreatureId))
    (stopped : cs.isInProgress = false) :
    prepareSideTurn cs reg side mods only = cs := by
  simp [prepareSideTurn, stopped]

theorem endPlayerTurnPhaseTwo_noop_when_stopped (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List (ModId × ModelId)) (stopped : cs.isInProgress = false) :
    endPlayerTurnPhaseTwo cs reg mods = .ok (cs, .ongoing) := by
  simp [endPlayerTurnPhaseTwo, stopped] <;> rfl

/-- Opening hand preparation reorders, but neither duplicates nor removes a card. -/
theorem prepareOpeningDraw_perm (draw : List CardInstance) (count : Dec) :
    (prepareOpeningDraw draw count).1.Perm draw := by
  unfold prepareOpeningDraw
  dsimp only
  split
  · let goesLast := fun (c : CardInstance) =>
      c.enchantment.any (·.modelId == ModelId.mkEnchantment "IMBUED")
    let isInnate := fun (c : CardInstance) => c.hasKeyword .innate
    let bottom := draw.filter goesLast
    let ordinary := draw.filter (fun c => !goesLast c)
    let innate := ordinary.filter isInnate
    let middle := ordinary.filter (fun c => !isInnate c)
    simp only [List.partition_eq_filter_filter]
    change (innate.reverse ++ (middle ++ bottom)).Perm draw
    calc
      List.Perm _ (innate ++ (middle ++ bottom)) := (List.reverse_perm innate).append_right _
      List.Perm _ (ordinary ++ bottom) := by
        rw [← List.append_assoc]
        exact (List.filter_append_perm isInnate ordinary).append_right bottom
      List.Perm _ (bottom ++ ordinary) := List.perm_append_comm
      List.Perm _ draw := List.filter_append_perm goesLast draw
  · exact List.Perm.refl _

/-- Initial draw requests are capped after counting eligible Innate cards. -/
theorem prepareOpeningDraw_count_capped (draw : List CardInstance) (count : Dec) :
    (prepareOpeningDraw draw count).2 ≤ Dec.ofNat PlayerPiles.maxCardsInHand := by
  unfold prepareOpeningDraw
  dsimp only
  split <;> exact Dec.min_le_left _ _

/-- Neither opening draw relic changes a different player's draw, even on their first turn. -/
theorem openingHandRelic_other_player (ctx : ListenerCtx) (player : Player) (count : Dec)
    (hOwner : ctx.playerId ≠ some player.playerId) :
    openingHandRelicBehavior.modifyHandDraw ctx player count = count := by
  unfold openingHandRelicBehavior
  change (if (ctx.playerId == some player.playerId) && player.combatState.any (·.turnNumber ≤ 1)
    then count.add (Dec.ofInt 2) else count) = count
  simp [hOwner]

theorem fiddle_allows_hand_draw (cs : CombatState) (ctx : ListenerCtx) (p : Player) :
    (fiddleBehavior cs).shouldDraw ctx p true = true := rfl

theorem noDraw_allows_hand_draw (cs : CombatState) (ctx : ListenerCtx) (p : Player) :
    (vanillaBehaviorRegistry cs (ModelId.mkPower "NO_DRAW_POWER")).shouldDraw ctx p true = true := rfl

theorem iceCream_still_resets_first_turn (ctx : ListenerCtx) (p : Player) (pcs : PlayerCombatState)
    (hState : p.combatState = some pcs) (hTurn : pcs.turnNumber = 1) :
    iceCreamBehavior.shouldPlayerResetEnergy ctx p = true := by
  simp [iceCreamBehavior, hState, hTurn]

theorem demesne_does_not_increase_teammate_energy (ctx : ListenerCtx) (p : Player) (amount : Dec)
    (hOwner : ctx.ownerId ≠ some p.creatureId) :
    demesneBehavior.modifyMaxEnergy ctx p amount = amount := by
  change (if ctx.ownerId == some p.creatureId then amount.add (Dec.ofInt ctx.amount) else amount) = amount
  simp [hOwner]

theorem spinner_channels_per_stack (ctx : ListenerCtx) (p : Player)
    (hOwner : ctx.ownerId = some p.creatureId) (hPositive : ctx.amount > 0) :
    spinnerBehavior.afterEnergyReset ctx p = [.channelOrb p.playerId .glass ctx.amount.toNat] := by
  simp [spinnerBehavior, hOwner, hPositive]

theorem orichalcum_does_not_mark_positive_block (amount : Nat) (ctx : ListenerCtx) (cs : CombatState)
    (owner : Creature) (side : CombatSide) (participants : List CreatureId)
    (hOwner : ctx.ownerId.bind cs.findCreature = some owner) (hBlock : owner.block ≠ 0) :
    (orichalcumBehavior amount).beforeSideTurnEndVeryEarly ctx cs side participants = [] := by
  cases hPid : ctx.playerId <;> simp [orichalcumBehavior, hPid, hOwner, hBlock]

/-- Legal transitions between `PlayerTurnPhase` states in STS2 combat. -/
inductive ValidTurnPhaseTransition : PlayerTurnPhase → PlayerTurnPhase → Prop where
  | startToAutoPre   : ValidTurnPhaseTransition .start .autoPrePlay
  | autoPreToPlay    : ValidTurnPhaseTransition .autoPrePlay .play
  | playToAutoPost   : ValidTurnPhaseTransition .play .autoPostPlay
  | autoPostToEnd    : ValidTurnPhaseTransition .autoPostPlay .«end»
  | endToNone        : ValidTurnPhaseTransition .«end» .none
  | noneToStart      : ValidTurnPhaseTransition .none .start
  | anyToNoneCombatEnd (p : PlayerTurnPhase) : ValidTurnPhaseTransition p .none

theorem checkWinCondition_none_ongoing_when_stopped (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List (ModId × ModelId)) (hStopped : cs.isInProgress = false) :
    checkWinCondition cs reg mods = (cs, .ongoing) := by
  simp [checkWinCondition, hStopped]

/-- `PendingLoss` always produces `.defeat` (never `.victory`), taking precedence over dead enemies.
    Ref: `CombatManager.CheckWinCondition` lines 1481-1485. -/
theorem pendingLoss_implies_defeat (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List (ModId × ModelId)) (pl : PendingLossState)
    (hInProg : cs.isInProgress = true) (hPending : cs.pendingLoss = some pl) :
    (checkWinCondition cs reg mods).2 = .defeat ∧
    (checkWinCondition cs reg mods).1.isInProgress = false := by
  simp [checkWinCondition, hInProg, hPending, setPhaseForAllPlayers]

theorem pendingLoss_preserves_ally_hp (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List (ModId × ModelId)) (loss : PendingLossState)
    (active : cs.isInProgress = true) (pending : cs.pendingLoss = some loss) :
    (checkWinCondition cs reg mods).1.allies = cs.allies := by
  simp [checkWinCondition, active, pending, setPhaseForAllPlayers]

/-- If `ShouldStopCombatFromEnding` returns `true` and there is no `PendingLoss`,
    `checkWinCondition` keeps combat ongoing even when all enemies are dead.
    Ref: `CombatManager.IsCombatEnding` lines 458-461. -/
theorem checkWinCondition_respects_stopCombatHook (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List (ModId × ModelId))
    (hInProg : cs.isInProgress = true)
    (hNoLoss : cs.pendingLoss = none)
    (hStop : shouldStopCombatFromEnding cs reg mods = true) :
    checkWinCondition cs reg mods = (cs, .ongoing) := by
  unfold checkWinCondition isCombatEnding
  simp [hInProg, hNoLoss, hStop]

/-- A combat win requires no pending loss, no living primary enemy, and `ShouldStopCombatFromEnding = false`. -/
theorem victory_iff_conditions (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List (ModId × ModelId)) (hInProg : cs.isInProgress = true) :
    (checkWinCondition cs reg mods).2 = .victory ↔
      cs.pendingLoss = none ∧
      (∀ e ∈ cs.enemies, !(e.isAlive && e.isPrimaryEnemy)) ∧
      shouldStopCombatFromEnding cs reg mods = false := by
  unfold checkWinCondition isCombatEnding
  cases hLoss : cs.pendingLoss with
  | some pl =>
      simp [hInProg]
  | none =>
      simp only [hInProg, Bool.not_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      cases hAny : cs.enemies.any (fun e => e.isAlive && e.isPrimaryEnemy) with
      | true =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h; cases h
          · intro ⟨_, hForall, _⟩
            rcases List.any_eq_true.mp hAny with ⟨e, he, hPred⟩
            have hF := hForall e he
            rw [hPred] at hF
            cases hF
      | false =>
          have hAllFalse : ∀ e ∈ cs.enemies, (e.isAlive && e.isPrimaryEnemy) = false := by
            intro e he
            cases hp : (e.isAlive && e.isPrimaryEnemy) with
            | false => rfl
            | true => exact False.elim (Bool.false_ne_true (hAny ▸ List.any_eq_true.mpr ⟨e, he, hp⟩))
          cases hStop : shouldStopCombatFromEnding cs reg mods with
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro h; simp at h
              · intro ⟨_, _, hFalse⟩; cases hFalse
          | false =>
              constructor
              · intro _
                refine ⟨trivial, fun e he => ?_, rfl⟩
                rw [hAllFalse e he]; rfl
              · intro _
                simp

/-- Win and loss outcomes are mutually exclusive in `checkWinCondition`. -/
theorem win_loss_mutually_exclusive (cs : CombatState) (reg : BehaviorRegistry)
    (mods : List (ModId × ModelId)) :
    ¬ ((checkWinCondition cs reg mods).2 = .victory ∧ (checkWinCondition cs reg mods).2 = .defeat) := by
  intro ⟨hv, hd⟩
  rw [hv] at hd
  cases hd

/-- Helper: fuel-bounded traversal in a well-formed `MonsterStateMachine` always reaches a `MoveState`
    when `fuel > rank curId` (for non-move nodes) or `fuel ≥ 1` (if starting from a move node whose
    next hop has `rank target ≤ fuel - 1`). -/
private theorem rollMoveFuel_loop_terminates (sm : MonsterStateMachine) (rank : StateId → Nat)
    (hwf : sm.WellFormed rank) (cs : CombatState) (owner : Creature) :
    ∀ (fuel : Nat) (curId : StateId) (node : MonsterNode) (rng : Rng),
      sm.nodes curId = some node →
      (MonsterStateMachine.isMoveNode node = false → rank curId < fuel) →
      (MonsterStateMachine.isMoveNode node = true → 0 < fuel ∧
        ∀ tid tNode, (sm.stepTransition cs owner node rng).1 = some tid → sm.nodes tid = some tNode →
          MonsterStateMachine.isMoveNode tNode = false → rank tid + 1 < fuel) →
      (MonsterStateMachine.rollMoveFuel.loop sm cs owner fuel curId rng).isSome = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro curId node rng _ hRankFalse hRankTrue
      cases hMov : MonsterStateMachine.isMoveNode node with
      | false => have := hRankFalse hMov; omega
      | true => have := (hRankTrue hMov).1; omega
  | succ k ih =>
      intro curId node rng hNode hRankFalse hRankTrue
      unfold MonsterStateMachine.rollMoveFuel.loop
      rw [hNode]
      dsimp only
      obtain ⟨tid, targetNode, hStep, hTarget⟩ := hwf.allTargetsExist curId node hNode cs owner rng
      rw [show sm.stepTransition cs owner node rng =
        (some tid, (sm.stepTransition cs owner node rng).2) from Prod.ext hStep rfl]
      dsimp only [Option.bind]
      rw [hTarget]
      dsimp only
      cases hTMov : MonsterStateMachine.isMoveNode targetNode with
      | true => rfl
      | false =>
          apply ih _ targetNode _ hTarget
          · intro _
            cases hCurMov : MonsterStateMachine.isMoveNode node with
            | false =>
                have hDec := hwf.branchDecreases curId node hNode cs owner rng tid targetNode hStep hTarget hTMov hCurMov
                have hR := hRankFalse hCurMov
                omega
            | true =>
                have hR := (hRankTrue hCurMov).2 tid targetNode hStep hTarget hTMov
                omega
          · intro hContra
            rw [hTMov] at hContra
            cases hContra

/-- The Float32 selector can only return a listed move. -/
theorem dynamicMonsterSelection_mem (targets : List (StateId × Float32)) (roll : Float32)
    (chosen : StateId) (h : MonsterStateMachine.selectDynamicTarget targets roll = some chosen) :
    chosen ∈ targets.map Prod.fst := by
  induction targets generalizing roll with
  | nil => simp [MonsterStateMachine.selectDynamicTarget] at h
  | cons target rest ih =>
      rcases target with ⟨id, weight⟩
      simp only [MonsterStateMachine.selectDynamicTarget] at h
      split at h
      · cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

/-- A native weighted roll advances the AI stream once, even at a zero-weight boundary. -/
theorem dynamicMonsterTransition_consumesOne (sm : MonsterStateMachine) (cs : CombatState)
    (owner : Creature) (rng : Rng) (id : StateId)
    (targets : List (RandomBranchTarget × (CombatState → Creature → Float32))) :
    (sm.stepTransition cs owner { id, kind := .dynamicRandomBranch targets } rng).2.counter =
      rng.counter + 1 := by
  simp [MonsterStateMachine.stepTransition, Rng.nextDouble]

/-- A recorded start is visible by card type regardless of the card's current pile. -/
theorem startedCardTypeThisTurn_of_record (cs : CombatState) (stamp : CombatTurnStamp)
    (play : CardPlay) (tags : List CardTag) (h : cs.matchesTurnStamp stamp = true) :
    (cs.recordHistory (.cardPlayStarted stamp play tags)).startedCardTypeThisTurn
      play.playerId play.kind = true := by
  simp [CombatState.startedCardTypeThisTurn, CombatState.recordHistory,
    CombatState.matchesTurnStamp, CombatState.findPlayer] at h ⊢
  exact Or.inr h

/-- Every well-formed acyclic `MonsterStateMachine` terminates on a valid `MoveState`
    within `maxRank + 2` steps. Ref: `MonsterMoveStateMachine.cs`. -/
theorem monster_stateMachine_terminates (sm : MonsterStateMachine) (rank : StateId → Nat)
    (maxRank : Nat) (hwf : sm.WellFormed rank)
    (hBound : ∀ sid, rank sid ≤ maxRank)
    (cs : CombatState) (owner : Creature) (rng : Rng)
    (curNode : MonsterNode) (hCur : sm.nodes sm.currentStateId = some curNode) :
    (sm.rollMoveFuel (maxRank + 2) cs owner rng).isSome = true := by
  have hLoop : (MonsterStateMachine.rollMoveFuel.loop sm cs owner (maxRank + 2) sm.currentStateId rng).isSome = true := by
    apply rollMoveFuel_loop_terminates sm rank hwf cs owner (maxRank + 2) sm.currentStateId curNode rng hCur
    · intro _; have := hBound sm.currentStateId; omega
    · intro _; constructor
      · omega
      · intro tid _ _ _ _
        have hb := hBound tid
        omega
  unfold MonsterStateMachine.rollMoveFuel
  rw [hCur]
  dsimp only
  split
  · split
    · rfl
    · cases hRes : MonsterStateMachine.rollMoveFuel.loop sm cs owner (maxRank + 2) sm.currentStateId rng with
      | none => rw [hRes] at hLoop; cases hLoop
      | some _ => rfl
  · split
    · rename_i hImp; simp at hImp
    · cases hRes : MonsterStateMachine.rollMoveFuel.loop sm cs owner (maxRank + 2) sm.currentStateId rng with
      | none => rw [hRes] at hLoop; cases hLoop
      | some _ => rfl

private theorem updateCreature_preserves_players (cs : CombatState) (cid : CreatureId) (f : Creature → Creature) :
    (cs.updateCreature cid f).players = cs.players := rfl

private theorem recordHistory_preserves_players (cs : CombatState) (entry : CombatHistoryEntry) :
    (cs.recordHistory entry).players = cs.players := rfl

private theorem updatePlayer_preserves_orbCapacities (cs : CombatState) (pid : PlayerId) (f : Player → Player)
    (hPres : ∀ p, (f p).playerId = p.playerId ∧
      ((f p).combatState.map (·.orbQueue.capacity)) = (p.combatState.map (·.orbQueue.capacity))) :
    playerOrbCapacities (cs.updatePlayer pid f) = playerOrbCapacities cs := by
  unfold playerOrbCapacities CombatState.updatePlayer
  dsimp only
  rw [List.map_map]
  congr 1
  funext p
  dsimp only [Function.comp_def]
  split
  · exact Prod.ext (hPres p).1 (hPres p).2
  · rfl

theorem gainBlock_rejects_ending_combat (cs : CombatState) (reg : BehaviorRegistry)
    (tid : CreatureId) (amt : Dec) (props : ValueProp) (cardSource : Option CardInstance)
    (subs : List (ModId × ModelId)) (ending : isCombatEnding cs reg subs = true) :
    gainBlock cs reg tid amt props cardSource subs = (cs, Dec.zero) := by
  unfold gainBlock gainBlockFuel gainBlockNoReactions
  simp only [ending, Bool.or_true]
  cases hFind : cs.findCreature tid <;> simp [hFind, ending]

private theorem gainBlockNoReactions_preserves_players (cs : CombatState) (reg : BehaviorRegistry)
    (tid : CreatureId) (amt : Dec) (props : ValueProp) (cardSource : Option CardInstance)
    (modSubscribers : List (ModId × ModelId)) :
    (gainBlockNoReactions cs reg tid amt props cardSource modSubscribers).1.players = cs.players := by
  unfold gainBlockNoReactions
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · dsimp only
        split <;> rfl

private theorem foldl_recordHistory_players (xs : List DamageResult) (dealerId : Option CreatureId)
    (turn : CombatTurnStamp) (st : CombatState) :
    (xs.foldl (fun (acc : CombatState) r => acc.recordHistory (.damageDealt turn dealerId r)) st).players = st.players := by
  induction xs generalizing st with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem damagePreBlockStage_players (cs : CombatState) (reg : BehaviorRegistry)
    (orig : Creature) (oid : CreatureId) (amt modAmt : Dec) (props : ValueProp) (d : Option Creature)
    (card : Option CardInstance) (subs : List (ModId × ModelId)) :
    (damagePreBlockStage cs reg orig oid amt modAmt props d card subs).1.players = cs.players := by
  unfold damagePreBlockStage
  cases (modifyPreBlockDamageTarget cs reg orig amt props d subs).bind cs.findCreature <;> rfl

private theorem damageBlockStage_players (cs1 : CombatState) (bhId : CreatureId)
    (dmgAfterPre : Dec) (props : ValueProp) :
    (damageBlockStage cs1 bhId dmgAfterPre props).1.players = cs1.players := by
  unfold damageBlockStage
  cases cs1.findCreature bhId <;> rfl

theorem dispatchAfterModifyingHpLost_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (modifiers : List ListenerRef) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dispatchAfterModifyingHpLost cs reg modifiers subs) = playerOrbCapacities cs := by
  unfold dispatchAfterModifyingHpLost
  split
  · rfl
  · generalize snapshotRunListeners { players := cs.players } (some cs) [] subs = refs
    induction refs generalizing cs with
    | nil => rfl
    | cons ref _ ih =>
      rw [List.foldl_cons, ih]
      split
      · split
        · rfl
        · exact modifyPowerAmount_preserves_orbCapacities _ _ _ _ _ _ _
      · rfl

theorem gainMaxHp_preserves_players (cs : CombatState) (id : CreatureId) (amount : Dec) :
    (gainMaxHp cs id amount).players = cs.players := by
  unfold gainMaxHp
  split <;> rfl

private theorem damageUnblockedStage_orbCapacities (cs2 : CombatState) (reg : BehaviorRegistry)
    (ubId origId : CreatureId) (u0 dmgRem bDec : Dec) (blkB fullB : Bool)
    (props : ValueProp) (d : Option Creature) (card : Option CardInstance) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (damageUnblockedStage cs2 reg ubId origId u0 dmgRem bDec blkB fullB props d card subs).1 =
      playerOrbCapacities cs2 := by
  unfold damageUnblockedStage
  cases cs2.findCreature ubId with
  | none => rfl
  | some _ => exact dispatchAfterModifyingHpLost_preserves_orbCapacities _ _ _ _

private theorem damageOverkillStage_orbCapacities (cs3 : CombatState) (reg : BehaviorRegistry)
    (ubId origId : CreatureId) (overkill : Nat) (bDec : Dec) (blkB fullB : Bool)
    (props : ValueProp) (d : Option Creature) (card : Option CardInstance) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (damageOverkillStage cs3 reg ubId origId overkill bDec blkB fullB props d card subs).1 =
      playerOrbCapacities cs3 := by
  unfold damageOverkillStage
  split
  · rfl
  · cases cs3.findCreature origId with
    | none => rfl
    | some _ =>
      dsimp only
      split <;> exact dispatchAfterModifyingHpLost_preserves_orbCapacities _ _ _ _

private theorem resolveDamageHit_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (tid : CreatureId) (amt : Dec) (props : ValueProp) (dealerId : Option CreatureId)
    (cardSource : Option CardInstance) (hookType : ModifyDamageHookType)
    (modSubscribers : List (ModId × ModelId))
    (before : Creature → Dec → Option Creature → Option CombatState)
    (hBefore : ∀ t a d, playerOrbCapacities ((before t a d).getD cs) = playerOrbCapacities cs)
    (checked : Bool := false) :
    playerOrbCapacities (resolveDamageHit cs reg tid amt props dealerId cardSource hookType modSubscribers before checked).1 =
      playerOrbCapacities cs := by
  unfold resolveDamageHit
  dsimp only
  split
  · rfl
  · cases cs.findCreature tid with
    | none => rfl
    | some originalTarget =>
      dsimp only
      split
      · rfl
      · have history (xs : List DamageResult) (dealer : Option CreatureId) (turn : CombatTurnStamp)
            (s : CombatState) :
            playerOrbCapacities (if s.isInProgress && !s.isEnding then
              xs.foldl (fun acc r => acc.recordHistory (.damageDealt turn dealer r)) s else s) =
              playerOrbCapacities s := by
          split
          · unfold playerOrbCapacities
            rw [foldl_recordHistory_players]
          · rfl
        rw [history, damageOverkillStage_orbCapacities, damageUnblockedStage_orbCapacities]
        unfold playerOrbCapacities at hBefore ⊢
        rw [damageBlockStage_players, damagePreBlockStage_players]
        exact hBefore _ _ _

theorem lastPlayerTurn_ignores_round_and_side (a b : CombatTurnStamp)
    (pid : PlayerId) (currentTurn : Nat) (same : a.playerTurns = b.playerTurns) :
    a.happenedLastPlayerTurn pid currentTurn = b.happenedLastPlayerTurn pid currentTurn := by
  simp only [CombatTurnStamp.happenedLastPlayerTurn, same]

private theorem foldl_preserves_orbCapacities {α : Type} (f : CombatState → α → CombatState)
    (step : ∀ s a, playerOrbCapacities (f s a) = playerOrbCapacities s) (items : List α) (cs : CombatState) :
    playerOrbCapacities (items.foldl f cs) = playerOrbCapacities cs := by
  induction items generalizing cs with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih, step]

private theorem orbCapacities_of_players {s t : CombatState} (h : s.players = t.players) :
    playerOrbCapacities s = playerOrbCapacities t := by
  simp only [playerOrbCapacities, h]

private theorem gainPlayerEnergy_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (amt : Dec) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (gainPlayerEnergy cs reg pid amt subs) = playerOrbCapacities cs := by
  unfold gainPlayerEnergy
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · rfl
      · apply updatePlayer_preserves_orbCapacities
        intro p
        cases p.combatState <;> exact ⟨rfl, rfl⟩

private theorem settleArrowSlot_preserves_orbCapacities (cs : CombatState) (pid : PlayerId) (slot : Nat) :
    playerOrbCapacities (settleArrowSlot cs pid slot) = playerOrbCapacities cs := by
  unfold settleArrowSlot updateArrowSlot
  apply updatePlayer_preserves_orbCapacities
  intro p
  cases p.combatState <;> exact ⟨rfl, rfl⟩

private theorem releaseArrow_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (owner : Player) (applier : Option CreatureId) (slot : Nat) (source : Option CardInstance)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (releaseArrow cs reg owner applier slot source subs) = playerOrbCapacities cs := by
  unfold releaseArrow
  split
  · split
    · rfl
    · change playerOrbCapacities (settleArrowSlot _ _ _) = _
      rw [settleArrowSlot_preserves_orbCapacities]
      split
      · rfl
      · unfold runSnapshotHooks
        apply foldl_preserves_orbCapacities
        intro state ref
        split
        · dsimp only
          split
          · rfl
          · apply orbCapacities_of_players
            exact gainBlockNoReactions_preserves_players _ _ _ _ _ _ _
          · apply gainPlayerEnergy_preserves_orbCapacities
          · split
            · rw [gainPlayerEnergy_preserves_orbCapacities]; rfl
            · rfl
        · rfl
  · rfl

private theorem removeEmptyImpaled_preserves_orbCapacities (cs : CombatState) (target : CreatureId)
    (id : PowerInstanceId) :
    playerOrbCapacities (removeEmptyImpaled cs target id) = playerOrbCapacities cs := by
  unfold removeEmptyImpaled
  split
  · exact removePower_preserves_orbCapacities _ _ _
  · rfl

private theorem dislodgeImpaledArrow_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (p : PowerInstance) (source : Option CardInstance) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dislodgeImpaledArrow cs reg target p source subs) = playerOrbCapacities cs := by
  unfold dislodgeImpaledArrow
  split
  · split
    · change playerOrbCapacities (removeEmptyImpaled _ _ _) = _
      rw [removeEmptyImpaled_preserves_orbCapacities, releaseArrow_preserves_orbCapacities]
      rfl
    · rfl
  · rfl

theorem dislodgePlayerArrows_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target applier : CreatureId) (source : Option CardInstance) (subs : List (ModId × ModelId)) :
    playerOrbCapacities ((dislodgePlayerArrows cs reg target applier source subs).getD cs) =
      playerOrbCapacities cs := by
  unfold dislodgePlayerArrows
  split
  · rfl
  · split
    · rfl
    · exact foldl_preserves_orbCapacities _ (fun s _ => by
        split
        · rfl
        · apply dislodgeImpaledArrow_preserves_orbCapacities) _ _

private theorem stepImpaledHit_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (id : PowerInstanceId) (source : Option CardInstance) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (stepImpaledHit cs reg target id source subs) = playerOrbCapacities cs := by
  unfold stepImpaledHit
  split
  · split
    · split
      · change playerOrbCapacities (dislodgeImpaledArrow _ _ _ _ _ _) = _
        rw [dislodgeImpaledArrow_preserves_orbCapacities]
        rfl
      · rfl
    · rfl
  · rfl

private theorem releaseImpaledArrows_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (power : PowerInstance) (source : Option CardInstance)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (releaseImpaledArrows cs reg target power source subs) = playerOrbCapacities cs := by
  unfold releaseImpaledArrows
  split
  · rfl
  · apply foldl_preserves_orbCapacities
    intro state slot
    rw [releaseArrow_preserves_orbCapacities]
    rfl

/-- Escape changes neither orb slots nor capacities, even when arrow recovery triggers hooks. -/
theorem escapeCreature_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (escapeCreature cs reg target subs) = playerOrbCapacities cs := by
  unfold escapeCreature
  split
  · split
    · rfl
    · change playerOrbCapacities (List.foldl _ cs _) = _
      apply foldl_preserves_orbCapacities
      intro state power
      split
      · exact releaseImpaledArrows_preserves_orbCapacities _ _ _ _ _ _
      · rfl
  · rfl

/-- A living creature that escaped cannot be found by active combat commands. -/
theorem escapeCreature_not_targetable (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (subs : List (ModId × ModelId)) (c : Creature)
    (present : cs.findCreature target = some c) (alive : c.isDead = false) :
    (escapeCreature cs reg target subs).findCreature target = none := by
  unfold escapeCreature
  rw [present]
  simp only [alive, Bool.false_eq_true, ↓reduceIte]
  apply List.find?_eq_none.mpr
  intro other member
  rcases List.mem_append.mp member with h | h
  · exact fun eq => bne_iff_ne.mp (List.mem_filter.mp h).2 (beq_iff_eq.mp eq)
  · exact fun eq => bne_iff_ne.mp (List.mem_filter.mp h).2 (beq_iff_eq.mp eq)

private theorem releaseArrowsOnDeath_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (source : Option CardInstance) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (releaseArrowsOnDeath cs reg target source subs) = playerOrbCapacities cs := by
  unfold releaseArrowsOnDeath
  split
  · split
    · rfl
    · apply foldl_preserves_orbCapacities
      intro state power
      split
      · rfl
      · rw [removePower_preserves_orbCapacities]
        split
        · exact releaseImpaledArrows_preserves_orbCapacities _ _ _ _ _ _
        · rfl
  · rfl

private theorem patchRelicData_preserves_orbCapacities (cs : CombatState) (pid : PlayerId)
    (mid : ModelId) (patches : List (String × Option InternalVal)) :
    playerOrbCapacities (cs.patchRelicData pid mid patches) = playerOrbCapacities cs := by
  unfold CombatState.patchRelicData
  split
  · rfl
  · exact updatePlayer_preserves_orbCapacities cs pid _ (fun _ => ⟨rfl, rfl⟩)

theorem dispatchCurrentHpChanged_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (delta : Dec) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dispatchCurrentHpChanged cs reg target delta subs) = playerOrbCapacities cs := by
  unfold dispatchCurrentHpChanged
  split
  · rfl
  · split
    · rfl
    · apply foldl_preserves_orbCapacities
      intro s ref
      split
      · apply foldl_preserves_orbCapacities
        intro st eff
        cases eff with
        | applyPowerById => exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
        | updateRelicData => exact patchRelicData_preserves_orbCapacities _ _ _ _
        | setRelicCounter =>
            apply updatePlayer_preserves_orbCapacities
            intro p
            exact ⟨rfl, rfl⟩
      · rfl

theorem healWithHooks_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (amount : Dec) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (healWithHooks cs reg targetId amount subs) = playerOrbCapacities cs := by
  unfold healWithHooks
  dsimp only
  split
  · rw [dispatchCurrentHpChanged_preserves_orbCapacities]
    exact orbCapacities_of_players (updateCreature_preserves_players _ _ _)
  · exact orbCapacities_of_players (updateCreature_preserves_players _ _ _)

private theorem drawCardBasicOne_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (drawCardBasicOne cs reg pid subs).1 = playerOrbCapacities cs := by
  unfold drawCardBasicOne
  split
  · rfl
  · cases (cs.findPlayer pid).bind (·.combatState) with
    | none => rfl
    | some pcs =>
        dsimp only
        split
        · rfl
        · let afterShuffle :=
            if pcs.piles.draw.isEmpty && !pcs.piles.discard.isEmpty then
              let rng0 := cs.shuffleRng.getD cs.rng
              let (shuffled, rng1) := Rng.unstableShuffle pcs.piles.discard rng0
              let updated := cs.updatePlayer pid fun p =>
                { p with combatState := p.combatState.map fun st =>
                    { st with piles := { st.piles with draw := shuffled, discard := [] } } }
              if updated.shuffleRng.isSome then { updated with shuffleRng := some rng1 }
              else { updated with rng := rng1 }
            else cs
          have hShuf : playerOrbCapacities afterShuffle = playerOrbCapacities cs := by
            dsimp only [afterShuffle]
            split
            · have hUpd := updatePlayer_preserves_orbCapacities cs pid (fun p =>
                { p with combatState := p.combatState.map fun st =>
                    { st with piles := { st.piles with
                        draw := (Rng.unstableShuffle pcs.piles.discard (cs.shuffleRng.getD cs.rng)).1
                        discard := [] } } })
                (fun p => by cases p.combatState <;> simp)
              split <;> exact hUpd
            · rfl
          change playerOrbCapacities
            (match (afterShuffle.findPlayer pid).bind (·.combatState) with
            | none => (afterShuffle, false)
            | some pcs2 =>
                match pcs2.piles.draw with
                | [] => (afterShuffle, false)
                | top :: rest =>
                    let moved := afterShuffle.updatePlayer pid fun p =>
                      { p with combatState := p.combatState.map fun (st : PlayerCombatState) =>
                          { st with piles := { st.piles with draw := rest, hand := st.piles.hand ++ [top] } } }
                    (moved.recordHistory (.cardDrawn moved.turnStamp pid top.instanceId false top.cardType), true)).1 =
            playerOrbCapacities cs
          cases (afterShuffle.findPlayer pid).bind (·.combatState) with
          | none => exact hShuf
          | some pcs2 =>
              dsimp only
              cases pcs2.piles.draw with
              | nil => exact hShuf
              | cons _ _ =>
                  dsimp only
                  rw [orbCapacities_of_players (recordHistory_preserves_players _ _), ← hShuf]
                  apply updatePlayer_preserves_orbCapacities
                  intro p
                  cases p.combatState <;> simp

private theorem drawCardsBasicLoop_preserves_orbCapacities (reg : BehaviorRegistry) (pid : PlayerId)
    (subs : List (ModId × ModelId)) :
    ∀ n cs, playerOrbCapacities (drawCardsBasicLoop reg pid subs n cs) = playerOrbCapacities cs
  | 0, _ => rfl
  | n + 1, cs => by
      unfold drawCardsBasicLoop
      dsimp only
      split
      · rw [drawCardsBasicLoop_preserves_orbCapacities, drawCardBasicOne_preserves_orbCapacities]
      · exact drawCardBasicOne_preserves_orbCapacities _ _ _ _

theorem drawCardsBasic_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (count : Nat) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (drawCardsBasic cs reg pid count subs) = playerOrbCapacities cs := by
  unfold drawCardsBasic
  split
  · rfl
  · cases cs.findPlayer pid with
    | none => rfl
    | some _ =>
        dsimp only
        split
        · rfl
        · exact drawCardsBasicLoop_preserves_orbCapacities reg pid subs count cs

private theorem stunMonster_preserves_orbCapacities (cs : CombatState)
    (targetId : CreatureId) (followUp : String) (stunMoveId : Option String := none) :
    playerOrbCapacities (stunMonster cs targetId followUp stunMoveId) = playerOrbCapacities cs := by
  unfold stunMonster
  exact orbCapacities_of_players (updateCreature_preserves_players _ _ _)

private theorem stunAndStripStrength_preserves_orbCapacities (cs : CombatState)
    (targetId : CreatureId) (powerId : PowerInstanceId) (followUp : Option String) :
    playerOrbCapacities (stunAndStripStrength cs targetId powerId followUp) = playerOrbCapacities cs := by
  unfold stunAndStripStrength
  rw [stunMonster_preserves_orbCapacities]
  cases cs.findCreature targetId with
  | none => rfl
  | some live => exact removePowers_preserves_orbCapacities _ _ _

private theorem enterMonsterReviveState_preserves_orbCapacities (cs : CombatState)
    (oid : CreatureId) (pid : PowerInstanceId) (revKey : String) (followUp : Option String) :
    playerOrbCapacities (enterMonsterReviveState cs oid pid revKey followUp) = playerOrbCapacities cs := by
  unfold enterMonsterReviveState
  rw [orbCapacities_of_players (updateCreature_preserves_players _ _ _)]
  unfold CombatState.patchPowerData
  split
  · rfl
  · exact orbCapacities_of_players (updateCreature_preserves_players _ _ _)

private theorem spawnEncounterMonsters_preserves_orbCapacities (cs : CombatState)
    (side : CombatSide) (specs : List SpawnMonsterSpec) :
    playerOrbCapacities (spawnEncounterMonsters cs side specs) = playerOrbCapacities cs := by
  unfold spawnEncounterMonsters spawnEncounterMonstersWithIds
  dsimp only
  cases side <;> rfl

private theorem spawnEncounterMonstersWithIds_fst_preserves_orbCapacities (cs : CombatState)
    (side : CombatSide) (specs : List SpawnMonsterSpec) :
    playerOrbCapacities (spawnEncounterMonstersWithIds cs side specs).1 = playerOrbCapacities cs := by
  unfold spawnEncounterMonstersWithIds
  dsimp only
  cases side <;> rfl

theorem setHpToOne_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (cid : CreatureId) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (setHpToOne cs reg cid subs) = playerOrbCapacities cs := by
  unfold setHpToOne
  split
  · rfl
  · rw [dispatchCurrentHpChanged_preserves_orbCapacities]
    exact orbCapacities_of_players (updateCreature_preserves_players _ _ _)

private theorem dispatchCreatureAddedToCombat_preserves_orbCapacities (cs : CombatState)
    (reg : BehaviorRegistry) (creatureId : CreatureId) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dispatchCreatureAddedToCombat cs reg creatureId subs) = playerOrbCapacities cs := by
  unfold dispatchCreatureAddedToCombat
  split
  · rfl
  · unfold runSnapshotHooks
    apply foldl_preserves_orbCapacities
    intro state ref
    split
    · dsimp only
      cases state.findCreature creatureId with
      | none => rfl
      | some creature =>
          dsimp only
          apply foldl_preserves_orbCapacities
          intro next eff
          cases eff with
          | setHpToOne tid => exact setHpToOne_preserves_orbCapacities _ _ _ _
          | applyPower tid power amount applier =>
              exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
    · rfl

private theorem addGeneratedCardBasicOne_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (entry : String) (pile : PileType) (pos : CardPilePosition)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (addGeneratedCardBasicOne cs reg pid entry pile pos subs) = playerOrbCapacities cs := by
  unfold addGeneratedCardBasicOne
  split
  · rfl
  · cases cs.findPlayer pid with
    | none => rfl
    | some player =>
        dsimp only
        split
        · rfl
        · cases player.combatState <;>
          cases (reg (ModelId.mkCard entry)).instantiateCard.map (· pid cs.nextInstanceId) <;>
          try rfl
          · dsimp only
            cases pos with
            | random =>
                dsimp only
                rw [updatePlayer_preserves_orbCapacities _ _ _ (fun p => by cases p.combatState <;> simp)]
                split <;> rfl
            | top | bottom | none =>
                exact updatePlayer_preserves_orbCapacities _ _ _ (fun p => by cases p.combatState <;> simp)

private theorem addGeneratedCardsBasic_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (entry : String) (pile : PileType) (pos : CardPilePosition) (count : Nat)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (addGeneratedCardsBasic cs reg pid entry pile pos count subs) = playerOrbCapacities cs := by
  unfold addGeneratedCardsBasic
  induction count generalizing cs with
  | zero => rfl
  | succ n ih =>
      unfold addGeneratedCardsBasicLoop
      rw [ih, addGeneratedCardBasicOne_preserves_orbCapacities]

private theorem setMonsterMoveImmediate_preserves_orbCapacities (cs : CombatState)
    (oid : CreatureId) (moveId : String) (followUp : Option String := none) :
    playerOrbCapacities (setMonsterMoveImmediate cs oid moveId followUp) = playerOrbCapacities cs := by
  unfold setMonsterMoveImmediate
  exact orbCapacities_of_players (updateCreature_preserves_players _ _ _)

private theorem returnStolenDeckCard_preserves_orbCapacities (cs : CombatState)
    (targetCid : CreatureId) (card : CardInstance) :
    playerOrbCapacities (returnStolenDeckCard cs targetCid card) = playerOrbCapacities cs := by
  unfold returnStolenDeckCard
  cases (cs.findCreature targetCid).bind (·.playerId) with
  | none => rfl
  | some pid => exact updatePlayer_preserves_orbCapacities _ pid _ (fun _ => ⟨rfl, rfl⟩)

private theorem dispatchDamageReceived_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (result : DamageResult) (dealerId : Option CreatureId) (cardSource : Option CardInstance)
    (subs : List (ModId × ModelId))
    (onDamageEnemies : CombatState → CreatureId → Dec → ValueProp → CombatState := fun s _ _ _ => s)
    (hDmg : ∀ s d a p, playerOrbCapacities (onDamageEnemies s d a p) = playerOrbCapacities s)
    (onDamageTargets : Option (CombatState → List CreatureId → Dec → ValueProp → Option CreatureId → CombatState) := none)
    (hDmgTgt : ∀ f, onDamageTargets = some f → ∀ s ts a p d, playerOrbCapacities (f s ts a p d) = playerOrbCapacities s := by
      intro _ h; contradiction)
    (onKill : Option (CombatState → CreatureId → CombatState) := none)
    (hKill : ∀ f, onKill = some f → ∀ s t, playerOrbCapacities (f s t) = playerOrbCapacities s := by
      intro _ h; contradiction) :
    playerOrbCapacities (dispatchDamageReceived cs reg result dealerId cardSource subs onDamageEnemies none none onDamageTargets onKill) = playerOrbCapacities cs := by
  unfold dispatchDamageReceived
  split
  · rfl
  · unfold runSnapshotHooks
    apply foldl_preserves_orbCapacities
    intro state ref
    split
    · dsimp only
      apply foldl_preserves_orbCapacities
      intro next effect
      cases effect with
      | removePower => exact removePower_preserves_orbCapacities _ _ _
      | applyBuff => exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
      | decrementPower id =>
        exact modifyPowerAmount_preserves_orbCapacities next reg result.receiverId id (Dec.ofInt (-1)) none subs
      | impaledHit => exact stepImpaledHit_preserves_orbCapacities _ _ _ _ _ _
      | setRelicCounter =>
        apply updatePlayer_preserves_orbCapacities
        intro p
        exact ⟨rfl, rfl⟩
      | healReceiver => exact healWithHooks_preserves_orbCapacities _ _ _ _ _
      | damageEnemies => exact hDmg _ _ _ _
      | updateRelicData => exact patchRelicData_preserves_orbCapacities _ _ _ _
      | drawCards => exact drawCardsBasic_preserves_orbCapacities _ _ _ _ _
      | stunAndStripStrength powerId followUp => exact stunAndStripStrength_preserves_orbCapacities _ _ _ _
      | updatePowerData oid instId patches => exact patchPowerData_preserves_orbCapacities _ _ _ _
      | stunWithMove stunMoveId followUp => exact stunMonster_preserves_orbCapacities _ _ _ _
      | addGeneratedCards pid entry pile pos count =>
          exact addGeneratedCardsBasic_preserves_orbCapacities _ _ _ _ _ _ _ _
      | dealDamage rDealer rTarget rAmt rProps =>
          cases hT : onDamageTargets with
          | none => rfl
          | some f => exact hDmgTgt f hT _ _ _ _ _
      | removeAndKill oid pid =>
          dsimp only
          cases hK : onKill with
          | none => exact removePowerWithHooks_preserves_orbCapacities _ _ _ _
          | some f =>
              rw [hKill f hK]
              exact removePowerWithHooks_preserves_orbCapacities _ _ _ _
      | applyPowerById tid pid amt pType allowNeg applier =>
          exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
    · rfl

/-- The remaining allowance bounds each after-Osty computation, before any batch receipts are settled. -/
theorem beatingRemnant_caps_each_hp_loss (cs : CombatState) (ctx : ListenerCtx) (target : Creature)
    (amount : Dec) (props : ValueProp) (dealer : Option Creature) (source : Option CardInstance)
    (active : cs.isInProgress = true) (owner : ctx.ownerId = some target.id) :
    (vanillaBehaviorRegistry cs (ModelId.mkRelic "BEATING_REMNANT")).modifyHpLostAfterOsty
      ctx cs target amount props dealer source ≤ Dec.sub (Dec.ofNat 20) (Dec.ofNat ctx.amount.toNat) := by
  change (if cs.isInProgress && ctx.ownerId == some target.id then
    Dec.min amount (Dec.sub (Dec.ofNat 20) (Dec.ofNat ctx.amount.toNat)) else amount) ≤ _
  simp [active, owner, Dec.min_le_right]

theorem loseMaxHpAfterHit_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (tid : CreatureId) (amount : Nat) (subs : List (ModId × ModelId))
    (afterHpLost : CombatState → CreatureId → Nat → CombatState)
    (h : ∀ s receiver lost, playerOrbCapacities (afterHpLost s receiver lost) = playerOrbCapacities s) :
    playerOrbCapacities (loseMaxHpAfterHit cs reg tid amount subs afterHpLost) = playerOrbCapacities cs := by
  unfold loseMaxHpAfterHit
  cases cs.findCreature tid with
  | none => rfl
  | some target =>
      dsimp only
      split
      · rfl
      · change playerOrbCapacities (List.foldl _ _ _) = _
        rw [foldl_preserves_orbCapacities _ (fun _ _ => h _ _ _)]
        exact resolveDamageHit_preserves_orbCapacities _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => rfl)

theorem dispatchDamageGiven_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (result : DamageResult) (dealer : Option CreatureId) (source : Option CardInstance)
    (subs : List (ModId × ModelId)) (afterHpLost : CombatState → CreatureId → Nat → CombatState)
    (h : ∀ s receiver lost, playerOrbCapacities (afterHpLost s receiver lost) = playerOrbCapacities s) :
    playerOrbCapacities (dispatchDamageGiven cs reg result dealer source subs afterHpLost) =
      playerOrbCapacities cs := by
  unfold dispatchDamageGiven runSnapshotHooks
  generalize snapshotCombatListeners cs subs = refs
  induction refs generalizing cs with
  | nil => rfl
  | cons ref _ ih =>
      rw [List.foldl_cons, ih]
      split
      · dsimp only
        cases (reg ref.modelId).afterDamageGiven (resolveListenerCtx cs ref) cs result dealer source with
        | none => rfl
        | some effect =>
          cases effect with
          | loseMaxHp => exact loseMaxHpAfterHit_preserves_orbCapacities _ _ _ _ _ _ h
          | summonExistingPet pet amount =>
            cases found : cs.findCreature pet with
            | none => simp [found]
            | some creature =>
                simp only [found, Option.elim]
                unfold growOrRevivePet
                split
                · rfl
                · split
                  · exact orbCapacities_of_players (gainMaxHp_preserves_players _ _ _)
                  · rfl
          | applyPower | applyDebuff => exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
          | updatePowerData => exact patchPowerData_preserves_orbCapacities _ _ _ _
          | stunCreature => exact stunMonster_preserves_orbCapacities _ _ _ none
      · rfl

private theorem finalizeDamageDeath_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (r : DamageResult) :
    playerOrbCapacities (finalizeDamageDeath cs reg r) = playerOrbCapacities cs := by
  unfold finalizeDamageDeath
  split
  · rfl
  · split
    · split
      · rfl
      · split <;> exact removePowers_preserves_orbCapacities _ _ _
    · rfl

theorem dispatchBlockBroken_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (breaker : Option CreatureId) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dispatchBlockBroken cs reg targetId breaker subs) = playerOrbCapacities cs := by
  unfold dispatchBlockBroken
  split
  · rfl
  · unfold runSnapshotHooks
    apply foldl_preserves_orbCapacities
    intro s ref
    split
    · dsimp only
      split
      · rfl
      · exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
      · rw [removePower_preserves_orbCapacities]
        exact orbCapacities_of_players (updateCreature_preserves_players _ _ _)
    · rfl

private theorem dispatchConfirmedDeath_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (source : Option CardInstance) (subs : List (ModId × ModelId))
    (onDamageTargets : Option (CombatState → List CreatureId → Dec → ValueProp → Option CreatureId → CombatState) := none)
    (hDmgTgt : ∀ f, onDamageTargets = some f → ∀ s ts a p d, playerOrbCapacities (f s ts a p d) = playerOrbCapacities s := by
      intro _ h; contradiction) :
    playerOrbCapacities (dispatchConfirmedDeath cs reg target source subs none onDamageTargets) = playerOrbCapacities cs := by
  unfold dispatchConfirmedDeath
  extract_lets released afterShrink
  have hAfterShrink : playerOrbCapacities afterShrink = playerOrbCapacities cs := by
    dsimp only [afterShrink]
    split
    · exact releaseArrowsOnDeath_preserves_orbCapacities _ _ _ _ _
    · calc
        _ = playerOrbCapacities released := by
          unfold runSnapshotHooks
          apply foldl_preserves_orbCapacities
          intro s ref
          split
          · cases ref <;> dsimp only <;> try rfl
            split
            · exact removePower_preserves_orbCapacities _ _ _
            · rfl
          · rfl
        _ = playerOrbCapacities cs := releaseArrowsOnDeath_preserves_orbCapacities _ _ _ _ _
  cases afterShrink.findCreature target with
  | none => exact hAfterShrink
  | some dead =>
      dsimp only
      split
      · exact hAfterShrink
      · calc
          _ = playerOrbCapacities afterShrink := by
            unfold runSnapshotHooks
            apply foldl_preserves_orbCapacities
            intro s' ref
            split
            · dsimp only
              apply foldl_preserves_orbCapacities
              intro st eff
              cases eff with
              | modifyCardEnergyCost pid cid modifier =>
                  apply updatePlayer_preserves_orbCapacities
                  intro p
                  cases p.combatState <;> simp
              | increaseCardDataNatAndRemovePower pid cid deckVer key delta powerOwner powerId =>
                  rw [removePower_preserves_orbCapacities]
                  apply updatePlayer_preserves_orbCapacities
                  intro p
                  cases p.combatState <;> simp
              | gainEnergy pid amount =>
                  exact gainPlayerEnergy_preserves_orbCapacities _ _ _ _ _
              | drawCards pid count =>
                  exact drawCardsBasic_preserves_orbCapacities _ _ _ _ _
              | enterReviveState oid pid revKey followUp =>
                  exact enterMonsterReviveState_preserves_orbCapacities _ _ _ _ _
              | returnGold => rfl
              | setMaxAndCurrentHp => rfl
              | spawnRolled spec factor power =>
                  dsimp only
                  unfold spawnRolled
                  split
                  · rfl
                  · split
                    · rfl
                    · dsimp only
                      split
                      · rw [foldl_preserves_orbCapacities]
                        · exact spawnEncounterMonstersWithIds_fst_preserves_orbCapacities _ _ _
                        · intro state cid
                          exact dispatchCreatureAddedToCombat_preserves_orbCapacities _ _ _ _
                      · rw [applyPower_preserves_orbCapacities, foldl_preserves_orbCapacities]
                        · exact spawnEncounterMonstersWithIds_fst_preserves_orbCapacities _ _ _
                        · intro state cid
                          exact dispatchCreatureAddedToCombat_preserves_orbCapacities _ _ _ _
              | spawnPair first second powers applier factor =>
                  dsimp only
                  unfold spawnPair
                  split
                  · rfl
                  · dsimp only
                    change playerOrbCapacities (powers.foldl _ _) = playerOrbCapacities st
                    rw [foldl_preserves_orbCapacities, foldl_preserves_orbCapacities]
                    · exact spawnEncounterMonstersWithIds_fst_preserves_orbCapacities _ _ _
                    · intro state cid
                      exact dispatchCreatureAddedToCombat_preserves_orbCapacities _ _ _ _
                    · intro state pair
                      exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
              | spawnMonsters side specs =>
                  dsimp only
                  rw [foldl_preserves_orbCapacities]
                  · exact spawnEncounterMonstersWithIds_fst_preserves_orbCapacities _ _ _
                  · intro state cid
                    exact dispatchCreatureAddedToCombat_preserves_orbCapacities _ _ _ _
              | stunMonster tid followUp =>
                  exact stunMonster_preserves_orbCapacities _ _ _ none
              | applyPower tid power amount applier =>
                  exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
              | gainBlock tid amt props =>
                  apply orbCapacities_of_players
                  exact gainBlockNoReactions_preserves_players _ _ _ _ _ _ _
              | removePower oid instId =>
                  exact removePowerWithHooks_preserves_orbCapacities _ _ _ _
              | updatePowerData oid instId patches =>
                  exact patchPowerData_preserves_orbCapacities _ _ _ _
              | setMonsterMove oid moveId followUp =>
                  exact setMonsterMoveImmediate_preserves_orbCapacities _ _ _ _
              | returnStolenDeckCard tid card =>
                  exact returnStolenDeckCard_preserves_orbCapacities _ _ _
              | damageLivingPlayers amt props =>
                  dsimp only
                  cases onDamageTargets with
                  | none => rfl
                  | some f => exact hDmgTgt f rfl _ _ _ _ _
            · rfl
          _ = playerOrbCapacities cs := hAfterShrink

private theorem killRemainingSecondaries_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (source : Option CardInstance) (subs : List (ModId × ModelId))
    (afterHpLost : CombatState → CreatureId → Nat → CombatState)
    (h : ∀ s receiver lost, playerOrbCapacities (afterHpLost s receiver lost) = playerOrbCapacities s) :
    playerOrbCapacities (killRemainingSecondaries cs reg source subs afterHpLost) = playerOrbCapacities cs := by
  unfold killRemainingSecondaries
  split
  · rfl
  · apply foldl_preserves_orbCapacities
    intro s candidate
    split
    · split
      · rfl
      · dsimp only [Option.elim]
        split
        · dsimp only
          rw [removePowers_preserves_orbCapacities, dispatchConfirmedDeath_preserves_orbCapacities, h]
          rfl
        · rw [dispatchConfirmedDeath_preserves_orbCapacities, h]
          rfl
    · rfl

private theorem applyPreventDeathEffect_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (eff : PreventDeathEffect) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (applyPreventDeathEffect cs reg targetId eff subs) = playerOrbCapacities cs := by
  cases eff with
  | consumePotionAndHealMaxHpPercent pid slotIdx potionId percent minHeal =>
      unfold applyPreventDeathEffect
      dsimp only
      have hBase : ∀ s : CombatState,
          playerOrbCapacities (s.updatePlayer pid fun p =>
            { p with potions := p.potions.zipIdx.map fun (opt, idx) => if idx == slotIdx then none else opt }) =
          playerOrbCapacities s := fun s => updatePlayer_preserves_orbCapacities s pid _ (fun _ => ⟨rfl, rfl⟩)
      split
      · rw [healWithHooks_preserves_orbCapacities, hBase]
      · calc
          _ = playerOrbCapacities (healWithHooks (cs.updatePlayer pid fun p =>
                { p with potions := p.potions.zipIdx.map fun (opt, idx) => if idx == slotIdx then none else opt })
                reg targetId _ subs) := by
              apply foldl_preserves_orbCapacities
              intro state ref
              split
              · apply foldl_preserves_orbCapacities
                intro s subEff
                cases subEff with
                | applyPowerById tid pId amt pType allowNeg applier skipNew stackType =>
                    dsimp only
                    split
                    · unfold Option.elim
                      split
                      · try rw [orbCapacities_of_players (updateCreature_preserves_players _ _ _)]
                        exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
                      · try rw [orbCapacities_of_players (updateCreature_preserves_players _ _ _)]
                        exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
                    · exact applyPower_preserves_orbCapacities _ _ _ _ _ _ _
                | heal => exact healWithHooks_preserves_orbCapacities _ _ _ _ _
                | _ => rfl
              · rfl
          _ = playerOrbCapacities cs := by
              rw [healWithHooks_preserves_orbCapacities, hBase]
  | markRelicUsedAndHealMaxHpPercent pid relic usedKey percent minHeal =>
      unfold applyPreventDeathEffect
      dsimp only
      rw [healWithHooks_preserves_orbCapacities, patchRelicData_preserves_orbCapacities]

private theorem tryPreventDeath_preserves_orbCapacities (fuel : Nat) (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (force : Bool) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (tryPreventDeath fuel cs reg targetId force subs).1 = playerOrbCapacities cs := by
  induction fuel generalizing cs with
  | zero => rfl
  | succ k ih =>
      unfold tryPreventDeath
      split
      · rfl
      · split
        · rfl
        · dsimp only
          split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · split
                · rfl
                · split
                  · exact applyPreventDeathEffect_preserves_orbCapacities _ _ _ _ _
                  · rw [ih]
                    exact applyPreventDeathEffect_preserves_orbCapacities _ _ _ _ _

private theorem settleDamageResults_preserves_orbCapacities (hit : CombatState × List DamageResult)
    (reg : BehaviorRegistry) (dealerId : Option CreatureId) (cardSource : Option CardInstance)
    (subs : List (ModId × ModelId)) (afterHpLost : CombatState → CreatureId → Nat → CombatState)
    (h : ∀ s receiver lost, playerOrbCapacities (afterHpLost s receiver lost) = playerOrbCapacities s)
    (onDamageEnemies : CombatState → CreatureId → Dec → ValueProp → CombatState)
    (hDmg : ∀ s d a p, playerOrbCapacities (onDamageEnemies s d a p) = playerOrbCapacities s)
    (onDamageTargets : Option (CombatState → List CreatureId → Dec → ValueProp → Option CreatureId → CombatState) := none)
    (hDmgTgt : ∀ f, onDamageTargets = some f → ∀ s ts a p d, playerOrbCapacities (f s ts a p d) = playerOrbCapacities s := by
      intro _ h; contradiction)
    (onKill : Option (CombatState → CreatureId → CombatState) := none)
    (hKill : ∀ f, onKill = some f → ∀ s t, playerOrbCapacities (f s t) = playerOrbCapacities s := by
      intro _ h; contradiction) :
    playerOrbCapacities (settleDamageResults hit reg dealerId cardSource subs afterHpLost onDamageEnemies none none onDamageTargets onKill).1 =
      playerOrbCapacities hit.1 := by
  rcases hit with ⟨cs, results⟩
  unfold settleDamageResults
  dsimp only
  rw [foldl_preserves_orbCapacities _ (fun s r => by
    split
    · split
      · exact tryPreventDeath_preserves_orbCapacities _ _ _ _ _ _
      · split
        · rw [killRemainingSecondaries_preserves_orbCapacities _ _ _ _ _ h,
            finalizeDamageDeath_preserves_orbCapacities,
            dispatchConfirmedDeath_preserves_orbCapacities _ _ _ _ _ onDamageTargets hDmgTgt,
            tryPreventDeath_preserves_orbCapacities]
        · rw [finalizeDamageDeath_preserves_orbCapacities,
            dispatchConfirmedDeath_preserves_orbCapacities _ _ _ _ _ onDamageTargets hDmgTgt,
            tryPreventDeath_preserves_orbCapacities]
    · rfl)]
  apply foldl_preserves_orbCapacities
  intro s r
  rw [dispatchDamageReceived_preserves_orbCapacities _ _ _ _ _ _ _ hDmg onDamageTargets hDmgTgt onKill hKill,
    dispatchDamageGiven_preserves_orbCapacities _ _ _ _ _ _ _ h, h]
  split
  · exact dispatchBlockBroken_preserves_orbCapacities _ _ _ _ _
  · rfl

private theorem dealReactionDamageToTargets_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (targets : List CreatureId) (amount : Dec) (props : ValueProp) (dealer : Option CreatureId)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dealReactionDamageToTargets cs reg targets amount props dealer subs) = playerOrbCapacities cs := by
  have preserve : ∀ (tids : List CreatureId) (acc : CombatState × List DamageResult),
      playerOrbCapacities (tids.foldl (fun (s, rs) tid =>
        let (hit, results) := resolveDamageHit s reg tid amount props
          dealer none .all subs (fun _ _ _ => none) true
        (hit, results.reverseAux rs)) acc).1 = playerOrbCapacities acc.1 := by
    intro tids
    induction tids with
    | nil => intro acc; rfl
    | cons tid _ ih =>
        intro acc
        rw [List.foldl_cons, ih]
        exact resolveDamageHit_preserves_orbCapacities acc.1 reg tid amount props
          dealer none .all subs (fun _ _ _ => none) (fun _ _ _ => rfl) true
  unfold dealReactionDamageToTargets
  split
  · rfl
  · rw [settleDamageResults_preserves_orbCapacities _ _ _ _ _ _ (fun _ _ _ => rfl)
        (fun s _ _ _ => s) (fun _ _ _ _ => rfl)]
    exact preserve _ (cs, [])

private theorem dealReactionDamageToEnemies_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (dealer : CreatureId) (amount : Dec) (props : ValueProp) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dealReactionDamageToEnemies cs reg dealer amount props subs) = playerOrbCapacities cs := by
  unfold dealReactionDamageToEnemies
  exact dealReactionDamageToTargets_preserves_orbCapacities cs reg (cs.hittableEnemies.map (·.id)) amount props (some dealer) subs

private theorem dealHpLossReactionDamage_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (dealer : CreatureId) (amount : Dec) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dealHpLossReactionDamage cs reg dealer amount subs) = playerOrbCapacities cs :=
  dealReactionDamageToEnemies_preserves_orbCapacities cs reg dealer amount DamageProps.nonCardHpLoss subs

theorem dispatchHpLost_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (target : CreatureId) (lost : Nat) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (dispatchHpLost cs reg target lost subs) = playerOrbCapacities cs := by
  unfold dispatchHpLost
  split
  · rfl
  · dsimp only
    rw [dispatchCurrentHpChanged_preserves_orbCapacities]
    split
    · rfl
    · refine foldl_preserves_orbCapacities _ ?_ _ _
      intro state ref
      split
      · split
        · rfl
        · apply dealHpLossReactionDamage_preserves_orbCapacities
      · rfl

private theorem confirmDeathCleanup_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (wasPrimary : Bool) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (confirmDeathCleanup cs reg targetId wasPrimary subs).1 = playerOrbCapacities cs := by
  unfold confirmDeathCleanup
  dsimp only
  have hDet : ∀ (s : CombatState) (pred : Creature → PowerInstance → Bool),
      playerOrbCapacities ((s.findCreature targetId).elim s fun current =>
        removePowers s current (pred current)) = playerOrbCapacities s := by
    intro s pred
    cases s.findCreature targetId with
    | none => rfl
    | some current => exact removePowers_preserves_orbCapacities _ _ _
  have hDeath := dispatchConfirmedDeath_preserves_orbCapacities cs reg targetId none subs
    (some fun s tids amt props dealer => dealReactionDamageToTargets s reg tids amt props dealer subs)
    (fun _ hf => by cases hf; intro s ts a p d; exact dealReactionDamageToTargets_preserves_orbCapacities s reg ts a p d subs)
  split
  · rw [killRemainingSecondaries_preserves_orbCapacities _ _ _ _ _
        (fun s receiver lost => dispatchHpLost_preserves_orbCapacities s reg receiver lost subs)]
    exact (orbCapacities_of_players (updateCreature_preserves_players _ _ _)).trans ((hDet _ _).trans hDeath)
  · exact (orbCapacities_of_players (updateCreature_preserves_players _ _ _)).trans ((hDet _ _).trans hDeath)

private theorem kill_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (force : Bool) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (kill cs reg targetId force subs).1 = playerOrbCapacities cs := by
  unfold kill
  cases cs.findCreature targetId with
  | none => rfl
  | some c =>
      dsimp only
      generalize (if force || c.maxHp == 0 then (true, none) else shouldDie cs reg c subs) = sd
      generalize (if sd.1 then none else sd.2.bind fun ref =>
        if containsListener cs ref then (reg ref.modelId).afterPreventingDeath (resolveListenerCtx cs ref) cs c else none) = pe
      split
      · rfl
      · split
        · rw [confirmDeathCleanup_preserves_orbCapacities, dispatchHpLost_preserves_orbCapacities]
          rfl
        · split
          · rw [applyPreventDeathEffect_preserves_orbCapacities, dispatchHpLost_preserves_orbCapacities]
            rfl
          · split
            · rw [tryPreventDeath_preserves_orbCapacities, applyPreventDeathEffect_preserves_orbCapacities,
                dispatchHpLost_preserves_orbCapacities]
              rfl
            · rw [confirmDeathCleanup_preserves_orbCapacities, tryPreventDeath_preserves_orbCapacities,
                applyPreventDeathEffect_preserves_orbCapacities, dispatchHpLost_preserves_orbCapacities]
              rfl

private theorem finishDamage_preserves_orbCapacities (hit : CombatState × List DamageResult)
    (reg : BehaviorRegistry) (dealerId : Option CreatureId) (cardSource : Option CardInstance)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (finishDamage hit reg dealerId cardSource subs).1 = playerOrbCapacities hit.1 :=
  settleDamageResults_preserves_orbCapacities hit reg dealerId cardSource subs _
    (fun s receiver lost => dispatchHpLost_preserves_orbCapacities s reg receiver lost subs)
    (fun s dealer amt props => dealReactionDamageToEnemies s reg dealer amt props subs)
    (fun s dealer amt props => dealReactionDamageToEnemies_preserves_orbCapacities s reg dealer amt props subs)
    (some fun s tids amt props dealer => dealReactionDamageToTargets s reg tids amt props dealer subs)
    (fun _ hf => by cases hf; intro s ts a p d; exact dealReactionDamageToTargets_preserves_orbCapacities s reg ts a p d subs)
    (some fun s tid => (kill s reg tid false subs none).1)
    (fun _ hf => by cases hf; intro s tid; exact kill_preserves_orbCapacities s reg tid false subs)

private theorem damageSingleTargetCore_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (tid : CreatureId) (amt : Dec) (props : ValueProp) (dealerId : Option CreatureId)
    (cardSource : Option CardInstance) (hookType : ModifyDamageHookType)
    (modSubscribers : List (ModId × ModelId)) :
    playerOrbCapacities (damageSingleTargetCore cs reg tid amt props dealerId cardSource hookType modSubscribers).1 =
      playerOrbCapacities cs := by
  unfold damageSingleTargetCore
  rw [finishDamage_preserves_orbCapacities]
  exact resolveDamageHit_preserves_orbCapacities cs reg tid amt props dealerId cardSource hookType modSubscribers _ (fun _ _ _ => rfl)

private theorem damageHitWithBeforeReceived_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (tid : CreatureId) (amt : Dec) (props : ValueProp) (dealerId : Option CreatureId)
    (cardSource : Option CardInstance) (hookType : ModifyDamageHookType)
    (modSubscribers : List (ModId × ModelId)) (checked : Bool := false) :
    playerOrbCapacities (damageHitWithBeforeReceived cs reg tid amt props dealerId cardSource hookType modSubscribers checked).1 =
      playerOrbCapacities cs := by
  unfold damageHitWithBeforeReceived
  apply resolveDamageHit_preserves_orbCapacities
  intro target modifiedAmt dealer
  dsimp only
  split
  · rfl
  · apply foldl_preserves_orbCapacities
    intro state effect
    cases effect
    case dealDamage => exact damageSingleTargetCore_preserves_orbCapacities _ _ _ _ _ _ _ _ _
    all_goals rfl

private theorem damageSingleTarget_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (tid : CreatureId) (amt : Dec) (props : ValueProp) (dealerId : Option CreatureId)
    (cardSource : Option CardInstance) (hookType : ModifyDamageHookType)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (damageSingleTarget cs reg tid amt props dealerId cardSource hookType subs).1 =
      playerOrbCapacities cs := by
  unfold damageSingleTarget
  rw [finishDamage_preserves_orbCapacities, damageHitWithBeforeReceived_preserves_orbCapacities]

private theorem damage_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (tids : List CreatureId) (amt : Dec) (props : ValueProp) (dealerId : Option CreatureId)
    (cardSource : Option CardInstance) (hookType : ModifyDamageHookType)
    (modSubscribers : List (ModId × ModelId)) :
    playerOrbCapacities (damage cs reg tids amt props dealerId cardSource hookType modSubscribers).1 =
      playerOrbCapacities cs := by
  have preserve : ∀ (targets : List CreatureId) (acc : CombatState × List DamageResult),
      playerOrbCapacities (targets.foldl (fun (s, rs) target =>
        let (hit, results) := damageHitWithBeforeReceived s reg target amt props dealerId cardSource hookType modSubscribers true
        (hit, results.reverseAux rs)) acc).1 = playerOrbCapacities acc.1 := by
    intro targets
    induction targets with
    | nil => intro acc; rfl
    | cons target _ ih =>
        intro acc
        rw [List.foldl_cons, ih]
        exact damageHitWithBeforeReceived_preserves_orbCapacities acc.1 reg target amt props dealerId cardSource hookType modSubscribers true
  unfold damage
  split
  · rfl
  · rw [finishDamage_preserves_orbCapacities]
    exact preserve tids (cs, [])

private theorem gainBlockFuel_preserves_orbCapacities (fuel : Nat) (cs : CombatState)
    (reg : BehaviorRegistry) (tid : CreatureId) (amt : Dec) (props : ValueProp)
    (cardSource : Option CardInstance) (subs : List (ModId × ModelId)) :
    playerOrbCapacities (gainBlockFuel fuel cs reg tid amt props cardSource subs none).1 =
      playerOrbCapacities cs := by
  induction fuel generalizing cs tid amt props cardSource with
  | zero =>
      exact orbCapacities_of_players (gainBlockNoReactions_preserves_players _ _ _ _ _ _ _)
  | succ k ih =>
      unfold gainBlockFuel
      dsimp only
      have hBase := orbCapacities_of_players (gainBlockNoReactions_preserves_players cs reg tid amt props cardSource subs)
      split
      · exact hBase
      · split
        · exact hBase
        · dsimp only
          rw [← hBase]
          unfold runSnapshotHooks
          apply foldl_preserves_orbCapacities
          intro s ref
          split
          · cases hFind : s.findCreature tid with
            | none => simp only [hFind]
            | some liveReceiver =>
                simp only [hFind]
                apply foldl_preserves_orbCapacities
                intro acc eff
                cases eff with
                | damageRandomEnemy dealer dmg dProps =>
                    dsimp only
                    split
                    · rfl
                    · split
                      · rfl
                      · exact damageSingleTarget_preserves_orbCapacities _ _ _ _ _ _ _ _ _
                | giveTeammatesBlock oid pid flagKey giveAmt =>
                    dsimp only
                    split
                    · rfl
                    · rw [patchPowerData_preserves_orbCapacities]
                      rw [foldl_preserves_orbCapacities
                        (fun st (mate : Creature) => (gainBlockFuel k st reg mate.id giveAmt BlockProps.nonCardUnpowered none subs none).1)
                        (fun st mate => ih st mate.id giveAmt BlockProps.nonCardUnpowered none)]
                      exact patchPowerData_preserves_orbCapacities _ _ _ _
          · rfl

private theorem gainBlock_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (tid : CreatureId) (amt : Dec) (props : ValueProp) (cardSource : Option CardInstance)
    (subs : List (ModId × ModelId)) :
    playerOrbCapacities (gainBlock cs reg tid amt props cardSource subs).1 = playerOrbCapacities cs :=
  gainBlockFuel_preserves_orbCapacities 8 cs reg tid amt props cardSource subs

private theorem frostBlock_preserves_orbCapacities (cs : CombatState) (reg : BehaviorRegistry)
    (player : Player) (amount : Dec) (modSubscribers : List (ModId × ModelId)) :
    playerOrbCapacities (triggerOrbPassive.frostBlock cs reg player amount modSubscribers) =
      playerOrbCapacities cs := by
  have hFold : ∀ (ps : List Player) (acc : CombatState),
      playerOrbCapacities (ps.foldl (fun s (pl : Player) =>
        if pl.playerId == player.playerId then s
        else (gainBlock s reg pl.creatureId amount BlockProps.nonCardUnpowered none modSubscribers).1) acc) =
      playerOrbCapacities acc := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons pl _ ih =>
        intro acc
        dsimp only [List.foldl]
        rw [ih]
        split
        · rfl
        · exact gainBlock_preserves_orbCapacities _ _ _ _ _ _ _
  unfold triggerOrbPassive.frostBlock
  dsimp only
  split
  · rw [hFold, gainBlock_preserves_orbCapacities]
  · exact gainBlock_preserves_orbCapacities _ _ _ _ _ _ _

private theorem triggerOrbPassive_preserves_orbCapacities (cs : CombatState)
    (reg : BehaviorRegistry) (pid : PlayerId) (orb : OrbInstance)
    (modSubscribers : List (ModId × ModelId)) :
    playerOrbCapacities (triggerOrbPassive cs reg pid orb modSubscribers) =
      playerOrbCapacities cs := by
  unfold triggerOrbPassive
  split
  · rfl
  ·
      cases cs.findPlayer pid with
      | none => rfl
      | some player =>
          dsimp only
          cases orb.kind with
          | lightning =>
              unfold triggerOrbPassive.lightningDamage
              cases cs.hittableEnemies with
              | nil => rfl
              | cons _ _ =>
                  exact damageSingleTarget_preserves_orbCapacities _ _ _ _ _ _ _ _ _
          | frost =>
              exact frostBlock_preserves_orbCapacities _ _ _ _ _
          | dark =>
              apply updatePlayer_preserves_orbCapacities
              intro p; cases hCs : p.combatState with
              | none => exact ⟨rfl, by simp [hCs]⟩
              | some _ => exact ⟨rfl, rfl⟩
          | plasma => exact gainPlayerEnergy_preserves_orbCapacities _ _ _ _ _
          | glass =>
              dsimp only
              split
              · rfl
              · rw [damage_preserves_orbCapacities]
                apply updatePlayer_preserves_orbCapacities
                intro p; cases hCs : p.combatState with
                | none => exact ⟨rfl, by simp [hCs]⟩
                | some _ => exact ⟨rfl, rfl⟩
          | custom _ => rfl

private theorem repeatOrbPassive_preserves_orbCapacities (reg : BehaviorRegistry)
    (pid : PlayerId) (iid : OrbInstanceId) (modSubscribers : List (ModId × ModelId))
    (count : Nat) (cs : CombatState) :
    playerOrbCapacities (repeatOrbPassive reg pid iid modSubscribers count cs) =
      playerOrbCapacities cs := by
  induction count generalizing cs with
  | zero => rfl
  | succ count ih =>
      simp only [repeatOrbPassive]
      split
      · rfl
      · rw [ih, triggerOrbPassive_preserves_orbCapacities]

private theorem triggerOrbPassives_preserves_orbCapacities (cs : CombatState)
    (reg : BehaviorRegistry) (pid : PlayerId) (orb : OrbInstance)
    (modSubscribers : List (ModId × ModelId)) :
    playerOrbCapacities (triggerOrbPassives cs reg pid orb modSubscribers) =
      playerOrbCapacities cs := by
  unfold triggerOrbPassives
  split
  · rfl
  · cases cs.findPlayer pid with
    | none => rfl
    | some _ => exact repeatOrbPassive_preserves_orbCapacities _ _ _ _ _ _

/-- Executing turn-end orb passives never modifies any player's orb slot capacity. -/
theorem orb_turn_end_passives_preserve_capacity (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (modSubscribers : List (ModId × ModelId)) :
    playerOrbCapacities (triggerTurnEndOrbs cs reg pid modSubscribers) =
      playerOrbCapacities cs := by
  unfold triggerTurnEndOrbs
  cases hPcs : (cs.findPlayer pid |>.bind (·.combatState)) with
  | none => rfl
  | some pcs =>
      dsimp only
      have hFold : ∀ (os : List OrbInstance) (acc : CombatState),
          playerOrbCapacities (os.foldl (fun s o =>
            if o.kind != .plasma then triggerOrbPassives s reg pid o modSubscribers else s) acc) =
          playerOrbCapacities acc := by
        intro os
        induction os with
        | nil => intro acc; rfl
        | cons o _ ih =>
            intro acc
            dsimp only [List.foldl]
            rw [ih]
            split
            · exact triggerOrbPassives_preserves_orbCapacities acc reg pid o modSubscribers
            · rfl
      exact hFold pcs.orbQueue.orbs cs

/-- `runSideTurnEndLifecycle` is a no-op when combat is no longer in progress. -/
theorem runSideTurnEndLifecycle_noop_when_not_in_progress (cs : CombatState) (reg : BehaviorRegistry)
    (side : CombatSide) (modSubscribers : List (ModId × ModelId))
    (hStopped : cs.isInProgress = false) :
    runSideTurnEndLifecycle cs reg side modSubscribers = .ok (cs, .ongoing) := by
  simp [runSideTurnEndLifecycle, hStopped] <;> rfl

/-- Lethal Burn ends the player side in defeat before any enemy action is selected. -/
theorem lethal_burn_ends_player_side :
    let burn : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "BURN", ownerId := 1
      , cardType := .status, rarity := .status, targetType := .none
      , energyCost := CardEnergyCost.mkCanonical (-1), keywords := [.unplayable] }
    let id := ModelId.mkCharacter "DEFECT"
    let cs : CombatState :=
      { allies := [{ id := 1, modelId := id, side := .player, currentHp := 1, maxHp := 8, playerId := some 1 }]
      , enemies := [{ id := 2, modelId := ModelId.mkMonster "DUMMY", side := .enemy, currentHp := 8, maxHp := 8 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := id
                     , combatState := some { piles := { hand := [burn] } } }] }
    (runSideTurnEndLifecycle cs (vanillaBehaviorRegistry cs) .player).toOption.map
      (fun (next, outcome) => (outcome, next.isInProgress, next.currentSide)) =
        some (.defeat, false, .player) := by
  decide

/-- A temporary free cost excludes the retained card at `AfterFlush`, even
    though the first visible cost on the next turn is positive again. -/
theorem bookmark_checks_cost_before_turn_cleanup :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "STRIKE_IRONCLAD", ownerId := 1
      , cardType := .attack, rarity := .basic, targetType := .anyEnemy
      , energyCost := (CardEnergyCost.mkCanonical 1).setThisTurn 0, keywords := [.retain] }
    let cs : CombatState :=
      { allies := [{ id := 1, modelId := hero, side := .player, currentHp := 8, maxHp := 8, playerId := some 1 }]
      , enemies := [{ id := 2, modelId := ModelId.mkMonster "DUMMY", side := .enemy, currentHp := 8, maxHp := 8 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                     , relics := [{ modelId := ModelId.mkRelic "BOOKMARK" }]
                     , combatState := some { piles := { hand := [card] } } }] }
    let result := (endPlayerTurnPhaseTwo cs (vanillaBehaviorRegistry cs)).toOption
    result.map (fun (state, _) => state.combatCardSelectionRng.isNone) = some true ∧
    (result.bind fun (state, _) => do
      let player ← state.findPlayer 1
      let combat ← player.combatState
      let kept ← combat.piles.hand.head?
      some (kept.energyCost.getWithModifiers false CostModifiers.localOnly)) = some 1 := by
  decide

/-- Slumbering Essence turns a retained one-cost card into a non-candidate
    for Bookmark before the flush. It works without a selection RNG. -/
theorem slumberingEssence_applies_before_bookmark :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "STRIKE_IRONCLAD", ownerId := 1
      , cardType := .attack, rarity := .basic, targetType := .anyEnemy, keywords := [.retain]
      , energyCost := CardEnergyCost.mkCanonical 1
      , enchantment := some { modelId := ModelId.mkEnchantment "SLUMBERING_ESSENCE" } }
    let cs : CombatState :=
      { allies := [{ id := 1, modelId := hero, side := .player, currentHp := 8, maxHp := 8, playerId := some 1 }]
      , enemies := [{ id := 2, modelId := ModelId.mkMonster "DUMMY", side := .enemy, currentHp := 8, maxHp := 8 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                     , relics := [{ modelId := ModelId.mkRelic "BOOKMARK" }]
                     , combatState := some { piles := { hand := [card] } } }] }
    let state := (runSideTurnEndLifecycle cs (vanillaBehaviorRegistry cs) .player).toOption.map Prod.fst
    let held := state.bind fun s => do
      let p ← s.findPlayer 1
      let combat ← p.combatState
      combat.piles.hand.head?
    held.map (fun c => c.energyCost.getWithModifiers false CostModifiers.localOnly) = some 0 ∧
    held.map (fun c => c.afterCardPlayedCleanup.energyCost.getWithModifiers false CostModifiers.localOnly) =
      some 1 := by
  decide

/-- Ethereal increments the counter without drawing. The ordinary hand flush
    then precedes the Dark Embrace draw, which consumes the counter exactly once. -/
theorem darkEmbrace_ethereal_draw_after_flush :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let embrace := ModelId.mkPower "DARK_EMBRACE_POWER"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "DAZED", ownerId := 1
      , cardType := .status, rarity := .status, targetType := .none
      , energyCost := CardEnergyCost.mkCanonical (-1), keywords := [.unplayable, .ethereal] }
    let held := { card with instanceId := 11, keywords := [] }
    let draw := [{ held with instanceId := 12 }, { held with instanceId := 13 }]
    let cs : CombatState :=
      { allies := [{ id := 1, modelId := hero, side := .player, currentHp := 8, maxHp := 8, playerId := some 1
                   , powers := [{ instanceId := 24, modelId := embrace, ownerId := 1, amount := 2 }] }]
      , enemies := [{ id := 2, modelId := ModelId.mkMonster "DUMMY", side := .enemy, currentHp := 8, maxHp := 8 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                     , combatState := some { piles := { hand := [card, held], draw } } }] }
    let reg := vanillaBehaviorRegistry cs
    let midway := endPlayerTurnPhaseOne cs reg
    let final := (endPlayerTurnPhaseTwo midway reg).toOption.map Prod.fst
    let piles := fun s : CombatState => ((s.findPlayer 1).bind (·.combatState)).map (·.piles)
    let count := fun s : CombatState =>
      ((s.findCreature 1).bind (·.getPower embrace)).map (fun p => p.internalData.getNatD InternalKey.darkEmbraceEtherealCount 0)
    (piles midway).map (·.hand) = some [held] ∧ count midway = some 1 ∧
    (final.bind piles).map (·.hand) = some draw ∧ (final.bind piles).map (·.discard) = some [held] ∧
    final.bind count = some 0 := by
  decide

/-- Pending Ethereal events are folded in after flushing, paying whole groups of five
    and keeping the remainder for later exhausts. -/
theorem jossPaper_ethereal_keeps_remainder_after_flush :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let paper := ModelId.mkRelic "JOSS_PAPER"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "DAZED", ownerId := 1
      , cardType := .status, rarity := .status, targetType := .none
      , energyCost := CardEnergyCost.mkCanonical (-1), keywords := [.unplayable, .ethereal] }
    let held := { card with instanceId := 11, keywords := [] }
    let draw := [{ held with instanceId := 12 }, { held with instanceId := 13 }]
    let cs : CombatState :=
      { allies := [{ id := 1, modelId := hero, side := .player, currentHp := 8, maxHp := 8, playerId := some 1 }]
      , enemies := [{ id := 2, modelId := ModelId.mkMonster "DUMMY", side := .enemy, currentHp := 8, maxHp := 8 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                     , relics := [{ modelId := paper, counter := 4
                                  , internalData := InternalData.empty.setNatNonZero InternalKey.jossPaperEtherealCount 6 }]
                     , combatState := some { piles := { hand := [card, held], draw } } }] }
    let reg := vanillaBehaviorRegistry cs
    let midway := endPlayerTurnPhaseOne cs reg
    let final := (endPlayerTurnPhaseTwo midway reg).toOption.map Prod.fst
    let piles := fun s : CombatState => ((s.findPlayer 1).bind (·.combatState)).map (·.piles)
    let counts := fun s : CombatState =>
      ((s.findPlayer 1).bind (fun p => p.relics.find? (·.modelId == paper))).map
        (fun r => (r.counter, r.internalData.getNatD InternalKey.jossPaperEtherealCount 0))
    (piles midway).map (·.hand) = some [held] ∧ counts midway = some (4, 7) ∧
    (final.bind piles).map (·.hand) = some draw ∧ (final.bind piles).map (·.discard) = some [held] ∧
    final.bind counts = some (1, 0) := by
  decide

/-- The recycle of a one-card discard fires its owner's relics once,
    even though no random permutation is needed and the second requested draw finds nothing. -/
theorem draw_recycle_triggers_owner_relics_once :
    let hero := ModelId.mkCharacter "DEFECT"
    let abacus := ModelId.mkRelic "THE_ABACUS"
    let knife := ModelId.mkRelic "WHITTLING_KNIFE"
    let aim := ModelId.mkPower "AIM_POWER"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "DEFEND_DEFECT", ownerId := 1
      , cardType := .skill, rarity := .basic, targetType := .self, energyCost := CardEnergyCost.mkCanonical 1 }
    let cs : CombatState :=
      { allies := [{ id := 1, modelId := hero, side := .player, currentHp := 8, maxHp := 8, playerId := some 1 }
                 , { id := 2, modelId := hero, side := .player, currentHp := 8, maxHp := 8, playerId := some 2 }]
      , enemies := [{ id := 3, modelId := ModelId.mkMonster "DUMMY", side := .enemy, currentHp := 8, maxHp := 8 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                     , relics := [{ modelId := abacus }, { modelId := knife }]
                     , combatState := some { piles := { discard := [card] } } }
                   , { playerId := 2, creatureId := 2, characterId := hero
                     , relics := [{ modelId := abacus }, { modelId := knife }], combatState := some {} }] }
    let (next, drawn) := drawCards cs (vanillaBehaviorRegistry cs) 1 2
    let amount := fun id => ((next.findCreature id).bind (·.getPower aim)).map (·.amount)
    drawn = [card] ∧ (next.findCreature 1).map (·.block) = some 6 ∧ amount 1 = some 5 ∧
    (next.findCreature 2).map (·.block) = some 0 ∧ amount 2 = none := by
  decide

/-- Two living opposing Accelerants give three separate receipts. Own-side
    and dead opposing stacks do not contribute, and Poison ignores Block. -/
theorem poison_trigger_uses_living_opponents_and_bypasses_block :
    let accelerant := ModelId.mkPower "ACCELERANT_POWER"
    let poison := ModelId.mkPower "POISON_POWER"
    let creature (id : CreatureId) (side : CombatSide) (hp accelerants : Nat) : Creature :=
      { id, modelId := ModelId.mkMonster "DUMMY", side, currentHp := hp, maxHp := 50, block := 9
      , powers := [{ instanceId := id + 10, ownerId := id, modelId := accelerant, amount := accelerants }]
      }
    let enemy := creature 4 .enemy 50 8
    let target := { enemy with powers := enemy.powers ++ [
      { instanceId := 20, modelId := poison, ownerId := 4, amount := 5, powerType := .debuff }] }
    let initial : CombatState :=
      { currentSide := .enemy, allies := [creature 1 .player 30 1, creature 2 .player 30 1, creature 3 .player 0 5]
      , enemies := [target] }
    let after := executeHookEffects initial (vanillaBehaviorRegistry initial) [.triggerPoison 4 20]
    (after.findCreature 4).map (fun c => (c.currentHp, c.block, c.getPowerAmount poison)) = some (38, 9, 2) ∧
    (after.history.toList.filterMap fun
      | .damageDealt _ none r => some (r.unblockedDamage, r.props)
      | _ => none) = [(5, DamageProps.nonCardHpLoss), (4, DamageProps.nonCardHpLoss), (3, DamageProps.nonCardHpLoss)] := by
  decide

/-- Only the drawing player's Automation reacts, and separate instances retain
    independent progress even when only one reaches its threshold. -/
theorem automation_own_draw_keeps_independent_counters :
    let hero := ModelId.mkCharacter "DEFECT"
    let model := ModelId.mkPower "AUTOMATION_POWER"
    let first : PowerInstance :=
      { instanceId := 20, modelId := model, ownerId := 1, amount := 2
      , instanceType := .instanced
      , internalData := InternalData.empty.setOptNat InternalKey.drawsUntilTrigger (some 1) }
    let second :=
      { first with
        instanceId := 21, amount := 9
      , internalData := InternalData.empty.setOptNat InternalKey.drawsUntilTrigger (some 2) }
    let ally := { first with instanceId := 22, ownerId := 2, amount := 4, internalData := InternalData.empty }
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "DEFEND_DEFECT", ownerId := 1
      , cardType := .skill, rarity := .basic, targetType := .self, energyCost := CardEnergyCost.mkCanonical 1 }
    let cs : CombatState :=
      { allies := [{ id := 1, modelId := hero, side := .player, currentHp := 10, maxHp := 10, playerId := some 1
                   , powers := [first, second] }
                 , { id := 2, modelId := hero, side := .player, currentHp := 10, maxHp := 10, playerId := some 2
                   , powers := [ally] }]
      , enemies := [{ id := 3, modelId := ModelId.mkMonster "DUMMY", side := .enemy, currentHp := 10, maxHp := 10 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                     , combatState := some { energy := 2, piles := { draw := [card] } } }
                   , { playerId := 2, creatureId := 2, characterId := hero
                     , combatState := some { energy := 3, piles := { draw := [{ card with ownerId := 2, instanceId := 11 }] } } }] }
    let reg := vanillaBehaviorRegistry cs
    let firstDraw := (drawCards cs reg 2 1).1
    let finished := (drawCards firstDraw reg 1 1 true).1
    let energy := fun id => ((finished.findPlayer id).bind (·.combatState)).map (·.energy)
    let remaining := fun (s : CombatState) id =>
      (s.findCreature id).map (·.powers.map (fun p => p.internalData.getNat? InternalKey.drawsUntilTrigger))
    remaining firstDraw 1 = some [some 1, some 2] ∧ remaining finished 1 = some [none, some 1] ∧
    remaining finished 2 = some [some 9] ∧ energy 1 = some 4 ∧ energy 2 = some 3 := by
  decide

/-- One completed Skill triggers only the armed Panache at its threshold.
    The unarmed instance skips this play; Block absorbs the first part of the damage. -/
theorem panache_two_instances_skip_and_trigger_independently :
    let hero := ModelId.mkCharacter "DEFECT"
    let model := ModelId.mkPower "PANACHE_POWER"
    let first : PowerInstance :=
      { instanceId := 20, modelId := model, ownerId := 1, amount := 10
      , instanceType := .instanced
      , internalData := InternalData.empty.setOptNat InternalKey.playsUntilTrigger (some 1) }
    let second := { first with instanceId := 21, amount := 14, internalData := InternalData.empty }
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "DEFEND_DEFECT", ownerId := 1
      , cardType := .skill, rarity := .basic, targetType := .self, energyCost := CardEnergyCost.mkCanonical 1 }
    let cs : CombatState :=
      { allies := [{ id := 1, modelId := hero, side := .player, currentHp := 20, maxHp := 20
                   , playerId := some 1, powers := [first, second] }]
      , enemies := [{ id := 2, modelId := ModelId.mkMonster "DUMMY", side := .enemy
                    , currentHp := 20, maxHp := 20, block := 3 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero, combatState := some {} }] }
    let after := (dispatchAfterCardPlayed cs (vanillaBehaviorRegistry cs) card { cardId := 10, playerId := 1 }).toOption.getD cs
    (after.findCreature 1).map (·.powers.map (fun p => p.internalData.getNat? InternalKey.playsUntilTrigger)) = some [some 5, some 5] ∧
    (after.findCreature 2).map (fun c => (c.currentHp, c.block)) = some (13, 0) ∧
    (after.history.toList.filterMap fun
      | .damageDealt _ (some 1) r => some (r.unblockedDamage, r.props)
      | _ => none) = [(7, DamageProps.nonCardUnpowered)] := by
  decide

/-- Oil does not sample for X or uncosted cards and appends an expiring
    modifier without resetting any prior combat-wide cost. -/
theorem snecko_oil_samples_only_eligible_hand_cards :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let first : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "STRIKE_IRONCLAD", ownerId := 1
      , cardType := .attack, rarity := .basic, targetType := .anyEnemy
      , energyCost := (CardEnergyCost.mkCanonical 1).setThisCombat 3 }
    let x := { first with instanceId := 11, energyCost := CardEnergyCost.mkCanonical 0 true }
    let negative := { first with instanceId := 12, energyCost := CardEnergyCost.mkCanonical (-1) }
    let rng := Rng.ofSeed 43
    let cs : CombatState :=
      { combatEnergyCostsRng := some rng
      , players := [{ playerId := 1, creatureId := 1, characterId := hero,
                      combatState := some { piles := { hand := [x, first, negative] } } }] }
    let after := randomizeHandEnergyCosts cs 1
    let hand := ((after.findPlayer 1).bind (·.combatState)).elim [] (·.piles.hand)
    let price := fun (c : CardInstance) => c.energyCost.getWithModifiers c.isCanonical
    (after.combatEnergyCostsRng.map (·.counter)) = some 1 ∧ after.rng = cs.rng ∧
    hand.map price = [0, 2, -1] ∧ hand.map (price ∘ CardInstance.endOfTurnCleanup) = [0, 3, -1] := by
  decide

/-- Letter Opener reacts to a Skill but not an Attack; its damage is direct
    and can be wholly absorbed by Block without creating an attack record. -/
theorem letter_opener_uses_direct_unpowered_damage :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let source : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "DEFEND_IRONCLAD", ownerId := 1, cardType := .skill
      , rarity := .basic, targetType := .self, energyCost := CardEnergyCost.mkCanonical 1 }
    let enemy (id block : Nat) : Creature :=
      { id, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 10, maxHp := 10, block }
    let cs : CombatState :=
      { allies := [{ id := 1, side := .player, modelId := hero, playerId := some 1
                   , currentHp := 20, maxHp := 20 }]
      , enemies := [enemy 2 6, enemy 3 2]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero, combatState := some {}
                    , relics := [{ modelId := ModelId.mkRelic "LETTER_OPENER", counter := 2 }] }] }
    let dispatch := fun c =>
      (dispatchAfterCardPlayed cs (vanillaBehaviorRegistry cs) c { cardId := 10, playerId := 1 }).toOption.getD cs
    let skill := dispatch source
    dispatch { source with cardType := .attack } = cs ∧
    skill.enemies.map (fun c => (c.currentHp, c.block)) = [(10, 1), (7, 0)] ∧
    (skill.history.toList.filterMap fun
      | .damageDealt _ (some 1) r => some r.props
      | _ => none) = [DamageProps.nonCardUnpowered, DamageProps.nonCardUnpowered] ∧
    (skill.history.toList.any fun
      | .creatureAttacked .. => true
      | _ => false) = false := by
  decide

/-- A teammate's Attack cannot stand in for the owner, and an exact completed
    Attack in the known suffix suffices even when the earlier history is missing. -/
theorem ripple_basin_accepts_known_own_attack :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let fighter (id : Nat) : Creature :=
      { id, side := .player, modelId := hero, playerId := some id, currentHp := 20, maxHp := 20 }
    let player (id : Nat) : Player :=
      { playerId := id, creatureId := id, characterId := hero, combatState := some {} }
    let relic := ModelId.mkRelic "RIPPLE_BASIN"
    let attack (pid : Nat) : CardInstance :=
      { instanceId := 10 + pid, modelId := ModelId.mkCard "STRIKE_IRONCLAD", ownerId := pid
      , cardType := .attack, rarity := .basic, targetType := .anyEnemy, energyCost := CardEnergyCost.mkCanonical 1 }
    let cs : CombatState :=
      { allies := [fighter 1, fighter 2]
      , enemies := [{ id := 3, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 20, maxHp := 20 }]
      , players := [{ player 1 with relics := [{ modelId := relic }] }, player 2]
      , historyComplete := false }
    let team := cs.recordCardPlayFinished { cardId := 12, playerId := 2 } (attack 2)
    let known := team.recordCardPlayFinished { cardId := 11, playerId := 1, isAutoPlay := true } (attack 1)
    rippleBasinTurnNeedsHistory team = true ∧ rippleBasinTurnNeedsHistory known = false ∧
    rippleBasinTurnNeedsHistory { known with roundNumber := 2 } = true := by
  simp only [rippleBasinTurnNeedsHistory, CombatState.finishedCardTypeThisTurn,
    CombatState.recordCardPlayFinished, CombatState.recordHistory, ← Array.any_toList] <;> decide

/-- Entering the next combat rearms Permafrost without erasing the carried
    Tuning Fork remainder. -/
theorem card_block_relics_reset_only_permafrost_on_room_entry :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let relic (id : String) (counter : Int) : RelicInstance := { modelId := ModelId.mkRelic id, counter }
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "INFLAME", ownerId := 1, cardType := .power
      , rarity := .uncommon, targetType := .self, energyCost := CardEnergyCost.mkCanonical 1 }
    let cs : CombatState :=
      { allies := [{ id := 1, side := .player, modelId := hero, playerId := some 1, currentHp := 20, maxHp := 20 }]
      , enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 20, maxHp := 20 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero, combatState := some {},
                      relics := [relic "PERMAFROST" 1, relic "TUNING_FORK" 9] }] }
    let opening := runCombatOpeningHooks cs {} vanillaBehaviorRegistry
    let doPlay (s : CombatState) (c : CardInstance) :=
      (dispatchAfterCardPlayed s (vanillaBehaviorRegistry s) c { cardId := c.instanceId, playerId := 1 }).toOption.getD s
    let power := doPlay opening card
    let counters (s : CombatState) := (s.findPlayer 1).elim [] fun p => p.relics.map (·.counter)
    let block (s : CombatState) := (s.findCreature 1).map (·.block)
    let skill := doPlay power { card with cardType := .skill }
    counters opening = [0, 9] ∧ counters power = [1, 9] ∧
    block power = some 7 ∧ block (doPlay power card) = some 7 ∧
    counters skill = [1, 0] ∧ block skill = some 14 := by
  decide

/-- A captured auto-play value qualifies for the relics without a payment.
    Helmet acts at segment start, and Tile only at completion. -/
theorem energy_value_relics_at_play_boundaries :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "STRIKE_IRONCLAD", ownerId := 1
      , cardType := .attack, rarity := .basic, targetType := .anyEnemy, energyCost := CardEnergyCost.mkCanonical 3 }
    let cs : CombatState :=
      { allies := [{ id := 1, side := .player, modelId := hero, playerId := some 1, currentHp := 20, maxHp := 20 }]
      , enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 20, maxHp := 20 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                     , combatState := some { energy := 4, piles := { play := [card] } }
                     , relics := [{ modelId := ModelId.mkRelic "INTIMIDATING_HELMET" }
                                , { modelId := ModelId.mkRelic "IVORY_TILE" }] }] }
    let play : CardPlay := { cardId := card.instanceId, playerId := 1, isAutoPlay := true, energyValue := some 3 }
    let (began, captured) := captureCardPlayObservers cs (vanillaBehaviorRegistry cs) card play
    let finished := (dispatchAfterCardPlayed began (vanillaBehaviorRegistry began) card captured).toOption
    let energy (s : CombatState) := ((s.findPlayer 1).bind (·.combatState)).map (·.energy)
    (began.findCreature 1).map (·.block) = some 4 ∧ energy began = some 4 ∧
    finished.bind energy = some 5 := by
  decide

/-- Razor Tooth upgrades the finished instance before its preselected move
    and leaves other instances in Play unchanged. -/
theorem razor_tooth_upgrades_played_instance_before_move :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "STRIKE_IRONCLAD", ownerId := 1, cardType := .attack
      , rarity := .basic, targetType := .anyEnemy, energyCost := CardEnergyCost.mkCanonical 1
      , baseDamage := Dec.ofNat 6 }
    let other := { card with instanceId := 11 }
    let cs : CombatState :=
      { allies := [{ id := 1, side := .player, modelId := hero, playerId := some 1, currentHp := 20, maxHp := 20 }]
      , enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 20, maxHp := 20 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero,
                      combatState := some { piles := { play := [other, card] } },
                      relics := [{ modelId := ModelId.mkRelic "RAZOR_TOOTH" }] }] }
    let reg := vanillaBehaviorRegistry cs
    let play : CardPlay := { cardId := 10, playerId := 1, resultPile := .discard, isAutoPlay := true }
    let played := dispatchAfterCardPlayed cs reg card play
    let moved := played.toOption.map fun s => (movePlayedCard s reg play).1
    let describe (xs : List CardInstance) := xs.map fun c => (c.instanceId, c.upgradeLevel, c.baseDamage.toNat)
    let pcs := (moved.bind (·.findPlayer 1)).bind (·.combatState)
    let unsupported := { card with modelId := ModelId.mkCard "DINGY_DAGGER" }
    let before := cs.updatePlayer 1 fun p =>
      { p with combatState := some { piles := { play := [unsupported] } } }
    (pcs.map (describe ∘ (·.piles.play))) = some [(11, 0, 6)] ∧
    (pcs.map (describe ∘ (·.piles.discard))) = some [(10, 1, 9)] ∧
    (match dispatchAfterCardPlayed before (vanillaBehaviorRegistry before) unsupported play with
      | .error message => message == "unmodeled card upgrade: DINGY_DAGGER"
      | .ok _ => false) = true ∧
    (dispatchAfterCardPlayed { before with isEnding := true } (vanillaBehaviorRegistry before) unsupported play).isOk =
      true := by
  decide

/-- A lethal Corrupted hit bypasses the owner's Block and never claims a
    completed segment, even when the original card body finished normally. -/
theorem corrupted_lethal_self_hit_prevents_completion :
    let hero := ModelId.mkCharacter "IRONCLAD"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "STRIKE_IRONCLAD", ownerId := 1, cardType := .attack
      , rarity := .basic, targetType := .anyEnemy, energyCost := CardEnergyCost.mkCanonical 1
      , enchantment := some { modelId := ModelId.mkEnchantment "CORRUPTED" } }
    let cs : CombatState :=
      { allies := [{ id := 1, side := .player, modelId := hero, playerId := some 1, currentHp := 2
                   , maxHp := 8, block := 8 }]
      , enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 20, maxHp := 20 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero
                      , combatState := some { energy := 3, piles := { hand := [card] } } }] }
    let (played, ok) := playCard cs (vanillaBehaviorRegistry cs) 1 10
    ok = true ∧ (played.findCreature 1).map (fun c => (c.currentHp, c.block)) = some (0, 8) ∧
    (played.history.toList.any fun
      | .cardPlayFinished .. => true
      | _ => false) = false := by
  decide

/-- An owned Skill claims one Burst stack for the whole series, pays once,
    and produces two distinct completed callbacks before the single discard. -/
theorem burst_series_pays_once_and_completes_twice :
    let hero := ModelId.mkCharacter "SILENT"
    let card : CardInstance :=
      { instanceId := 10, modelId := ModelId.mkCard "DEFEND_SILENT", ownerId := 1, cardType := .skill
      , rarity := .basic, targetType := .self, energyCost := CardEnergyCost.mkCanonical 1 }
    let burst : PowerInstance :=
      { instanceId := 20, modelId := ModelId.mkPower "BURST_POWER", ownerId := 1, amount := 2 }
    let cs : CombatState :=
      { allies := [{ id := 1, side := .player, modelId := hero, playerId := some 1, currentHp := 20
                   , maxHp := 20, powers := [burst] }]
      , enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "DUMMY", currentHp := 20, maxHp := 20 }]
      , players := [{ playerId := 1, creatureId := 1, characterId := hero,
                      combatState := some { energy := 3, piles := { hand := [card] } } }] }
    let (played, ok) := playCard cs (vanillaBehaviorRegistry cs) 1 10
    let completed := played.history.toList.filterMap fun
      | .cardPlayFinished _ play _ _ _ => some (play.playIndex, play.playCount, play.energySpent)
      | _ => none
    let pcs := (played.findPlayer 1).bind (·.combatState)
    ok = true ∧ (pcs.map (·.energy)) = some 2 ∧
    (pcs.map (fun p => p.piles.discard.map (·.instanceId))) = some [10] ∧
    ((played.findCreature 1).map (fun c => c.powers.map (·.amount))) = some [1] ∧
    completed = [(0, 2, 1), (1, 2, 1)] := by
  decide

/-- When Ascension value ≥ Base value, `AscensionVal.eval` is monotone in Ascension level. -/
theorem ascensionVal_eval_monotone_when_asc_ge_base (v : AscensionVal) (a b : Nat)
    (hle : a ≤ b) (hAscGe : v.baseVal ≤ v.ascVal) :
    v.eval a ≤ v.eval b := by
  unfold AscensionVal.eval
  by_cases ha : a ≥ v.threshold
  · have hb : b ≥ v.threshold := by omega
    simp [ha, hb]
  · by_cases hb : b ≥ v.threshold
    · simp [ha, hb, hAscGe]
    · simp [ha, hb]

theorem openingEnemyDebuffRelic_skips_later_turn (ctx : ListenerCtx) (cs : CombatState)
    (side : CombatSide) (participants : List CreatureId) (power : ModelId) (amount : Int)
    (pcs : PlayerCombatState) (found : (ctx.playerId.bind cs.findPlayer).bind (·.combatState) = some pcs)
    (late : 1 < pcs.turnNumber) :
    (openingEnemyDebuffRelic power amount).beforeSideTurnStart ctx cs side participants = [] := by
  cases h : ctx.ownerId <;> simp [openingEnemyDebuffRelic, h, found, Nat.not_le.mpr late]

theorem loopBehavior_ignores_other_player (ctx : ListenerCtx) (player : Player)
    (other : ctx.ownerId ≠ some player.creatureId) :
    loopBehavior.afterPlayerTurnStart ctx {} player = .ok [] := by
  simp [loopBehavior, other]
  rfl

theorem sentryMode_ignores_other_player (ctx : ListenerCtx) (cs : CombatState) (player : Player)
    (other : ctx.ownerId ≠ some player.creatureId) :
    sentryModeBehavior.beforeHandDraw ctx cs player = [] := by
  simp [sentryModeBehavior, other]

theorem blessedAntler_ignores_other_player (ctx : ListenerCtx) (cs : CombatState) (player : Player)
    (amount : Dec) (other : ctx.ownerId ≠ some player.creatureId) :
    blessedAntlerBehavior.modifyMaxEnergy ctx player amount = amount ∧
      blessedAntlerBehavior.beforeHandDraw ctx cs player = [] := by
  simp [blessedAntlerBehavior, openingHandGeneration, other]

theorem crackedCore_turn2_noop (ctx : ListenerCtx) (cs : CombatState)
    (side : CombatSide) (participants : List CreatureId) (pcs : PlayerCombatState)
    (found : (ctx.playerId.bind cs.findPlayer).bind (·.combatState) = some pcs)
    (late : 1 < pcs.turnNumber) :
    crackedCoreBehavior.beforeSideTurnStart ctx cs side participants = [] := by
  cases ho : ctx.ownerId with
  | none => simp [crackedCoreBehavior, ho]
  | some _ =>
      cases hp : ctx.playerId with
      | none => simp [crackedCoreBehavior, ho, hp]
      | some _ =>
          simp only [hp, Option.bind_some] at found
          simp [crackedCoreBehavior, ho, hp, found, Nat.not_le.mpr late]

theorem divineRight_afterCombatRoomEntered (ctx : ListenerCtx) (cs : CombatState) (pid : PlayerId)
    (hPid : ctx.playerId = some pid) :
    divineRightBehavior.afterCombatRoomEntered ctx cs = [.gainStars pid 3] := by
  simp [divineRightBehavior, hPid]

theorem songBow_afterCombatRoomEntered (ctx : ListenerCtx) (cs : CombatState) (oid : CreatureId)
    (hOwner : ctx.ownerId = some oid) :
    songBowBehavior.afterCombatRoomEntered ctx cs =
      [.applyPowerById oid (ModelId.mkPower "AIM_POWER") 6 .buff false (some oid)] := by
  simp [songBowBehavior, combatRoomPowerRelic, hOwner]

theorem redSkull_noop_outside_combat (ctx : ListenerCtx) (cs : CombatState)
    (c : Creature) (delta : Dec) (hStopped : cs.isInProgress = false) :
    redSkullBehavior.afterCurrentHpChanged ctx cs c delta = [] := by
  simp [redSkullBehavior, hStopped]

theorem symbioticVirus_turn2_noop (ctx : ListenerCtx) (cs : CombatState)
    (side : CombatSide) (participants : List CreatureId)
    (p : Player) (pcs : PlayerCombatState)
    (hPlayer : ctx.playerId.bind cs.findPlayer = some p)
    (hCombat : p.combatState = some pcs)
    (late : 1 < pcs.turnNumber) :
    symbioticVirusBehavior.afterSideTurnStart ctx cs side participants = [] := by
  have hNotLe : ¬ pcs.turnNumber ≤ 1 := Nat.not_le.mpr late
  simp [symbioticVirusBehavior, openingRelicEffect, ownerSideStartRelic, hPlayer, hCombat, hNotLe]

theorem exerciseMat_turn2_noop (ctx : ListenerCtx) (cs : CombatState)
    (side : CombatSide) (participants : List CreatureId)
    (p : Player) (pcs : PlayerCombatState)
    (hPlayer : ctx.playerId.bind cs.findPlayer = some p)
    (hCombat : p.combatState = some pcs)
    (late : 1 < pcs.turnNumber) :
    exerciseMatBehavior.afterSideTurnStart ctx cs side participants = [] := by
  have hNotLe : ¬ pcs.turnNumber ≤ 1 := Nat.not_le.mpr late
  simp [exerciseMatBehavior, ownerSideStartRelic, hPlayer, hCombat, hNotLe]

theorem lizardTail_prevents_death_once_only (ctx : ListenerCtx) (cs : CombatState) (c : Creature)
    (pid : PlayerId) (hOwner : ctx.ownerId = some c.id) (hPid : ctx.playerId = some pid) :
    (ctx.internalData.getBoolD InternalKey.lizardTailUsed false = false →
      lizardTailBehavior.shouldDieLate ctx c = false ∧
      lizardTailBehavior.afterPreventingDeath ctx cs c =
        some (.markRelicUsedAndHealMaxHpPercent pid ctx.ref.modelId InternalKey.lizardTailUsed (Dec.ofNat 50) Dec.one)) ∧
    (ctx.internalData.getBoolD InternalKey.lizardTailUsed false = true →
      lizardTailBehavior.shouldDieLate ctx c = true ∧
      lizardTailBehavior.afterPreventingDeath ctx cs c = none) := by
  constructor
  · intro hUnused
    simp [lizardTailBehavior, hOwner, hPid, hUnused]
  · intro hUsed
    simp [lizardTailBehavior, hOwner, hUsed]

theorem vambrace_doubles_first_block_card_only_and_requires_move (ctx : ListenerCtx) (target : Creature)
    (blk : Dec) (card : CardInstance) (props : ValueProp) (hPid : ctx.playerId = some card.ownerId) :
    (props.isCardOrMonsterMove = false →
      vambraceBehavior.modifyBlockMultiplicative ctx target blk props (some card) none = Dec.one) ∧
    (ctx.internalData.getBoolD InternalKey.vambraceUsed false = true →
      vambraceBehavior.modifyBlockMultiplicative ctx target blk props (some card) none = Dec.one) ∧
    (props.isCardOrMonsterMove = true →
      ctx.internalData.getBoolD InternalKey.vambraceUsed false = false →
      ctx.internalData.getNat? InternalKey.vambraceCardId = none →
      vambraceBehavior.modifyBlockMultiplicative ctx target blk props (some card) none = Dec.ofNat 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hNoMove
    simp [vambraceBehavior, hNoMove]
  · intro hUsed
    cases hMove : props.isCardOrMonsterMove <;> simp [vambraceBehavior, hMove, hUsed]
  · intro hMove hUnused hNone
    simp [vambraceBehavior, hMove, hPid, hUnused, hNone]

theorem unsettlingLamp_doubles_matching_debuff_and_skips_linked_temp_stat
    (ctx : ListenerCtx) (giver : Option Creature) (amt : Dec) (target : Creature) (card : CardInstance)
    (hCard : ctx.internalData.getNat? InternalKey.unsettlingLampCardId = some card.instanceId)
    (hNotFin : ctx.internalData.getBoolD InternalKey.unsettlingLampFinished false = false) :
    (0 ≤ amt.truncate →
     ctx.internalData.getStrListD InternalKey.unsettlingLampDoubledPowers [] = ["VULNERABLE_POWER"] →
     unsettlingLampBehavior.modifyPowerAmountGivenMultiplicative ctx
       { instanceId := 1, modelId := ModelId.mkPower "VULNERABLE_POWER", ownerId := target.id, powerType := .debuff }
       giver amt target (some card) = Dec.ofNat 2) ∧
    (amt.truncate < 0 →
     ctx.internalData.getStrListD InternalKey.unsettlingLampDoubledPowers [] = ["PIERCING_WAIL_POWER"] →
     unsettlingLampBehavior.modifyPowerAmountGivenMultiplicative ctx
       { instanceId := 2, modelId := ModelId.mkPower "STRENGTH_POWER", ownerId := target.id, powerType := .buff, allowNegative := true }
       giver amt target (some card) = Dec.one) := by
  constructor
  · intro hPos hList
    have hNotNeg : ¬ amt.truncate < 0 := Int.not_lt.mpr hPos
    have hTy : ({ instanceId := 1, modelId := ModelId.mkPower "VULNERABLE_POWER", ownerId := target.id, powerType := .debuff } : PowerInstance).getTypeForAmount amt.truncate = PowerType.debuff := by
      simp [PowerInstance.getTypeForAmount, hNotNeg]
    simp [unsettlingLampBehavior, hCard, hNotFin, hList, hTy, Sts2Model.Catalog.temporaryPowerLink]
  · intro hNeg hList
    simp [unsettlingLampBehavior, hCard, hNotFin, hList, PowerInstance.getTypeForAmount, hNeg,
      Sts2Model.Catalog.temporaryPowerLink, ModelId.mkPower]

theorem miniatureCannon_and_mysticLighter_require_powered_attack
    (ctx : ListenerCtx) (target : Option Creature) (amt : Dec) (props : ValueProp)
    (dealer : Option Creature) (cardSource : Option CardInstance) (play : Option CardPlay) :
    (props.isPoweredAttack = false →
      miniatureCannonBehavior.modifyDamageAdditive ctx target amt props dealer cardSource play = Dec.zero ∧
      mysticLighterBehavior.modifyDamageAdditive ctx target amt props dealer cardSource play = Dec.zero) ∧
    (∀ card, cardSource = some card → props.isPoweredAttack = true →
      0 < card.upgradeLevel → ctx.playerId = some card.ownerId →
      miniatureCannonBehavior.modifyDamageAdditive ctx target amt props dealer cardSource play = Dec.ofNat 3) ∧
    (∀ card ench, cardSource = some card → card.enchantment = some ench →
      props.isPoweredAttack = true → ctx.playerId = some card.ownerId →
      mysticLighterBehavior.modifyDamageAdditive ctx target amt props dealer cardSource play = Dec.ofNat 9) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hNoPow
    simp [miniatureCannonBehavior, mysticLighterBehavior, hNoPow]
  · intro card hSrc hPow hUpg hPid
    subst hSrc
    simp [miniatureCannonBehavior, hPow, hUpg, hPid]
  · intro card ench hSrc hEnch hPow hPid
    subst hSrc
    simp [mysticLighterBehavior, hEnch, hPow, hPid]

theorem unceasingTop_valid_phases_only (ctx : ListenerCtx) (cs : CombatState) (player : Player)
    (pcs : PlayerCombatState) (hPid : ctx.playerId = some player.playerId) (hPcs : player.combatState = some pcs) :
    (pcs.phase = .autoPrePlay ∨ pcs.phase = .play ∨ pcs.phase = .autoPostPlay →
      unceasingTopBehavior.afterHandEmptied ctx cs player = [.draw player.playerId 1]) ∧
    (pcs.phase = .none ∨ pcs.phase = .start ∨ pcs.phase = .«end» →
      unceasingTopBehavior.afterHandEmptied ctx cs player = []) := by
  constructor
  · intro hOk
    rcases hOk with h | h | h <;> simp [unceasingTopBehavior, hPid, hPcs, h]
  · intro hBad
    rcases hBad with h | h | h <;> simp [unceasingTopBehavior, hPid, hPcs, h]

theorem beltBuckle_dexterity_toggles_cleanly (ctx : ListenerCtx) (cs : CombatState)
    (pid ownerPid : PlayerId) (cid : CreatureId) (pot : PotionInstance)
    (hPid : ctx.playerId = some ownerPid) (hOwner : ctx.ownerId = some cid)
    (hSame : pid = ownerPid) :
    (beltBuckleHasNoPotions cs ownerPid = true →
      beltBuckleBehavior.beforeCombatStart ctx cs =
        [ .updateRelicData ownerPid ctx.ref.modelId [(InternalKey.beltBuckleApplied, some (.bool true))]
        , .applyPowerById cid (ModelId.mkPower "DEXTERITY_POWER") 2 .buff true none ]) ∧
    (cs.isInProgress = true →
      beltBuckleHasNoPotions cs ownerPid = false →
      ctx.internalData.getBoolD InternalKey.beltBuckleApplied false = true →
      beltBuckleBehavior.afterPotionProcured ctx cs pid pot =
        [ .updateRelicData ownerPid ctx.ref.modelId [(InternalKey.beltBuckleApplied, none)]
        , .applyPowerById cid (ModelId.mkPower "DEXTERITY_POWER") (-2) .buff true none ]) ∧
    (cs.isInProgress = true →
      beltBuckleHasNoPotions cs ownerPid = true →
      ctx.internalData.getBoolD InternalKey.beltBuckleApplied false = false →
      beltBuckleBehavior.afterPotionUsed ctx cs pid pot none =
        [ .updateRelicData ownerPid ctx.ref.modelId [(InternalKey.beltBuckleApplied, some (.bool true))]
        , .applyPowerById cid (ModelId.mkPower "DEXTERITY_POWER") 2 .buff true none ] ∧
      beltBuckleBehavior.afterPotionDiscarded ctx cs pid pot =
        [ .updateRelicData ownerPid ctx.ref.modelId [(InternalKey.beltBuckleApplied, some (.bool true))]
        , .applyPowerById cid (ModelId.mkPower "DEXTERITY_POWER") 2 .buff true none ]) := by
  subst hSame
  refine ⟨?_, ?_, ?_⟩
  · intro hEmpty
    simp [beltBuckleBehavior, hPid, hOwner, hEmpty]
  · intro hProg hNonEmpty hApplied
    simp [beltBuckleBehavior, hPid, hOwner, hProg, hNonEmpty, hApplied]
  · intro hProg hEmpty hNotApplied
    simp [beltBuckleBehavior, hPid, hOwner, hProg, hEmpty, hNotApplied]

theorem stoneCalendar_triggers_turn7_only (ctx : ListenerCtx) (cs : CombatState)
    (side : CombatSide) (participants : List CreatureId) (cid : CreatureId) (p : Player)
    (pcs : PlayerCombatState)
    (hOwner : ctx.ownerId = some cid)
    (hPlayer : ctx.playerId.bind cs.findPlayer = some p)
    (hPcs : p.combatState = some pcs) :
    (pcs.turnNumber ≠ 7 → stoneCalendarBehavior.beforeSideTurnEnd ctx cs side participants = []) ∧
    (participants.contains cid = true → pcs.turnNumber = 7 →
      stoneCalendarBehavior.beforeSideTurnEnd ctx cs side participants =
        [.damageEnemies cid (Dec.ofNat 52) DamageProps.nonCardUnpowered]) := by
  constructor
  · intro hNot7
    simp [stoneCalendarBehavior, hOwner, hPlayer, hPcs, hNot7]
  · intro hPart h7
    have hMem : cid ∈ participants := List.contains_iff_mem.mp hPart
    simp [stoneCalendarBehavior, hOwner, hPlayer, hPcs, hMem, h7]

theorem girya_afterCombatRoomEntered_applies_lifts_strength (ctx : ListenerCtx) (cs : CombatState)
    (p : Player) (hPlayer : ctx.playerId.bind cs.findPlayer = some p) :
    (ctx.internalData.getNatD InternalKey.giryaLifts 0 = 0 → ctx.amount ≤ 0 →
      giryaBehavior.afterCombatRoomEntered ctx cs = []) ∧
    (∀ lifts, 0 < lifts →
      (if 0 < ctx.internalData.getNatD InternalKey.giryaLifts 0
       then ctx.internalData.getNatD InternalKey.giryaLifts 0
       else if 0 < ctx.amount then ctx.amount.toNat else 0) = lifts →
      giryaBehavior.afterCombatRoomEntered ctx cs =
        [.applyPowerById p.creatureId (ModelId.mkPower "STRENGTH_POWER") (Int.ofNat lifts) .buff true (some p.creatureId)]) := by
  constructor
  · intro hStored hAmt
    have hNotGt : ¬ 0 < ctx.amount := Int.not_lt.mpr hAmt
    simp [giryaBehavior, hStored, hNotGt]
  · intro lifts hPos hLifts
    have hNe : lifts ≠ 0 := Nat.ne_of_gt hPos
    simp [giryaBehavior]
    rw [hLifts]
    simp [hNe, hPlayer]

theorem randomBranch_cannotRepeat_excludes_last (t : RandomBranchTarget) (stateLog : List StateId)
    (hRep : t.repeatType = .cannotRepeat) (hLast : stateLog.getLast? = some t.stateId) :
    t.activeWeight stateLog = 0 := by
  simp [RandomBranchTarget.activeWeight, RandomBranchTarget.isEligible, hRep, hLast]

theorem randomBranch_useOnlyOnce_excludes_seen (t : RandomBranchTarget) (stateLog : List StateId)
    (hRep : t.repeatType = .useOnlyOnce) (hSeen : stateLog.contains t.stateId = true) :
    t.activeWeight stateLog = 0 := by
  have hMem : t.stateId ∈ stateLog := List.contains_iff_mem.mp hSeen
  simp [RandomBranchTarget.activeWeight, RandomBranchTarget.isEligible, hRep, hMem]

theorem randomBranch_cooldown_excludes_recent (t : RandomBranchTarget) (stateLog : List StateId)
    (hPos : t.cooldown > 0) (hRecent : (stateLog.reverse.take t.cooldown).contains t.stateId = true) :
    t.activeWeight stateLog = 0 := by
  have hMem : t.stateId ∈ List.take t.cooldown stateLog.reverse := List.contains_iff_mem.mp hRecent
  simp [RandomBranchTarget.activeWeight, RandomBranchTarget.isEligible, hPos, hMem]

/-- Back-to-back kills while a revived monster already queues `"DISTRACT_MOVE"` keep `"DISTRACT_MOVE"`
    as `stunFollowUp` rather than looping on `"REVIVE_MOVE"`. -/
theorem enterMonsterReviveState_avoids_revive_loop (cs : CombatState)
    (oid : CreatureId) (pid : PowerInstanceId) (revKey : String)
    (c : Creature) (m : MonsterInfo)
    (hMem : c ∈ cs.enemies) (hId : c.id = oid) (hMonster : c.monster = some m)
    (hNext : m.nextMoveId = "DISTRACT_MOVE") :
    ∃ c' ∈ (enterMonsterReviveState cs oid pid revKey none).enemies,
      c'.id = oid ∧
      c'.monster = some { m with nextMoveId := "REVIVE_MOVE", stunFollowUp := some "DISTRACT_MOVE", stunMoveId := none, intendsToAttack := false } := by
  unfold enterMonsterReviveState CombatState.patchPowerData CombatState.updateCreature
  refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨c, hMem, rfl⟩, rfl⟩, ?_, ?_⟩
  · simp [hId]
  · simp [hId, hMonster, hNext]

/-- Dynamically spawned enemy monsters set `spawnedThisTurn = (cs.currentSide == .enemy)`
    and preserve `spec.shouldDisappearFromDoom`. -/
theorem spawnEncounterMonsters_sets_spawnedThisTurn_iff_same_side (cs : CombatState)
    (spec : SpawnMonsterSpec) :
    ∃ spawned ∈ (spawnEncounterMonstersWithIds cs .enemy [spec]).1.enemies,
      spawned.modelId = spec.modelId ∧
      ∃ m, spawned.monster = some m ∧
        m.spawnedThisTurn = (cs.currentSide == .enemy) ∧
        m.shouldDisappearFromDoom = spec.shouldDisappearFromDoom := by
  unfold spawnEncounterMonstersWithIds
  dsimp only [List.foldl_cons, List.foldl_nil, List.reverse_cons, List.reverse_nil, List.nil_append]
  refine ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), rfl, _, rfl, rfl, rfl⟩

/-- `HardToKillPower` caps incoming damage strictly for its owner (`HardToKillPower.ModifyDamageCap`). -/
theorem hardToKill_caps_damage (cs : CombatState) (ctx : ListenerCtx) (target : Creature)
    (props : ValueProp) (dealer : Option Creature) (source : Option CardInstance) :
    (ctx.ownerId = some target.id →
      (vanillaBehaviorRegistry cs (ModelId.mkPower "HARD_TO_KILL_POWER")).modifyDamageCap
        ctx (some target) props dealer source = Dec.ofInt ctx.amount) ∧
    (ctx.ownerId ≠ some target.id →
      (vanillaBehaviorRegistry cs (ModelId.mkPower "HARD_TO_KILL_POWER")).modifyDamageCap
        ctx (some target) props dealer source = Dec.maxDecimal) := by
  have hReg : vanillaBehaviorRegistry cs (ModelId.mkPower "HARD_TO_KILL_POWER") = hardToKillBehavior := by
    have hLook : lookupPowerBehavior "HARD_TO_KILL_POWER" = some (fun _ => hardToKillBehavior) := rfl
    simp [vanillaBehaviorRegistry, ModelId.mkPower, ModelCategory.slug, hLook]
  rw [hReg]
  unfold hardToKillBehavior
  constructor
  · intro hEq
    simp [hEq]
  · intro hNe
    have hBeq : (ctx.ownerId == some target.id) = false := beq_false_of_ne hNe
    simp [hBeq]

/-- `stunMonster` installs a pending `"STUNNED"` move with optional custom `stunMoveId` and is idempotent. -/
theorem stunMonster_installs_custom_stunMove_and_is_idempotent (cs : CombatState)
    (targetId : CreatureId) (followUp stunMove followUp2 : String) (stunMove2 : Option String)
    (c : Creature) (m : MonsterInfo)
    (hMem : c ∈ cs.enemies) (hId : c.id = targetId) (hAlive : c.isAlive = true)
    (hNotStunned : c.isStunned = false) (hMonster : c.monster = some m) :
    (∃ c' ∈ (stunMonster cs targetId followUp (some stunMove)).enemies,
      c'.id = targetId ∧
      c'.monster = some { m with
        nextMoveId := "STUNNED", stunFollowUp := some followUp
        stunMoveId := some stunMove, intendsToAttack := false }) ∧
    stunMonster (stunMonster cs targetId followUp (some stunMove)) targetId followUp2 stunMove2 =
      stunMonster cs targetId followUp (some stunMove) := by
  constructor
  · unfold stunMonster CombatState.updateCreature
    refine ⟨_, List.mem_map.mpr ⟨c, hMem, rfl⟩, ?_, ?_⟩
    · simp [hId, hAlive, hNotStunned]
    · simp [hId, hAlive, hNotStunned, hMonster]
  · have stepIdem : ∀ cr : Creature,
        (fun x : Creature => if x.id == targetId then
          if !x.isAlive || x.isStunned then x
          else { x with monster := x.monster.map fun mo =>
            { mo with nextMoveId := "STUNNED", stunFollowUp := some followUp2, stunMoveId := stunMove2, intendsToAttack := false } }
          else x)
          ((fun x : Creature => if x.id == targetId then
            if !x.isAlive || x.isStunned then x
            else { x with monster := x.monster.map fun mo =>
              { mo with nextMoveId := "STUNNED", stunFollowUp := some followUp, stunMoveId := some stunMove, intendsToAttack := false } }
            else x) cr) =
        ((fun x : Creature => if x.id == targetId then
          if !x.isAlive || x.isStunned then x
          else { x with monster := x.monster.map fun mo =>
            { mo with nextMoveId := "STUNNED", stunFollowUp := some followUp, stunMoveId := some stunMove, intendsToAttack := false } }
          else x) cr) := by
      intro cr
      by_cases hIdEq : cr.id == targetId
      · by_cases hGuard : (!cr.isAlive || cr.isStunned) = true
        · simp [hIdEq, hGuard]
        · have hStun : ({ cr with monster := cr.monster.map fun mo =>
              { mo with nextMoveId := "STUNNED", stunFollowUp := some followUp, stunMoveId := some stunMove, intendsToAttack := false } } : Creature).isStunned = true ∨ cr.monster = none := by
            cases hm : cr.monster with
            | none => exact Or.inr rfl
            | some mo => exact Or.inl (by simp [Creature.isStunned])
          rcases hStun with hS | hNone
          · simp [hIdEq, hGuard, hS]
          · simp [hIdEq, hGuard, hNone]
      · simp [hIdEq]
    unfold stunMonster CombatState.updateCreature
    simp only [List.map_map]
    congr 1
    · exact congrFun (congrArg List.map (funext stepIdem)) cs.allies
    · exact congrFun (congrArg List.map (funext stepIdem)) cs.enemies

/-- `ImbalancedPower.AfterDamageGiven` sets `imbalancedOffBalance` on `BOWLBUG_ROCK`,
    stuns other creatures, and ignores non-blocked hits (`ImbalancedPower.cs:17-31`). -/
theorem imbalanced_afterDamageGiven_branches_on_model (ctx : ListenerCtx) (cs : CombatState)
    (result : DamageResult) (dealer : Option CreatureId) (source : Option CardInstance)
    (owner : CreatureId) (instId : PowerInstanceId) (c : Creature) (m : MonsterInfo)
    (hRef : ctx.ref = .power owner instId (ModelId.mkPower "IMBALANCED_POWER"))
    (hDealer : dealer = some owner)
    (hFind : cs.findCreature owner = some c)
    (hMon : c.monster = some m) :
    (result.wasFullyBlocked = true → m.modelId = ModelId.mkMonster "BOWLBUG_ROCK" →
      imbalancedBehavior.afterDamageGiven ctx cs result dealer source =
        some (.updatePowerData owner instId [(InternalKey.imbalancedOffBalance, some (.bool true))])) ∧
    (result.wasFullyBlocked = true → m.modelId ≠ ModelId.mkMonster "BOWLBUG_ROCK" →
      imbalancedBehavior.afterDamageGiven ctx cs result dealer source =
        some (.stunCreature owner none)) ∧
    (result.wasFullyBlocked = false →
      imbalancedBehavior.afterDamageGiven ctx cs result dealer source = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hBlk hRock
    simp [imbalancedBehavior, hRef, hDealer, hBlk, hFind, hMon, hRock]
  · intro hBlk hNotRock
    have hNe : (m.modelId == ModelId.mkMonster "BOWLBUG_ROCK") = false := beq_false_of_ne hNotRock
    simp [imbalancedBehavior, hRef, hDealer, hBlk, hFind, hMon, hNe]
  · intro hUnblk
    simp [imbalancedBehavior, hRef, hDealer, hUnblk]

/-- `SurroundedPower.ModifyDamageMultiplicative` applies `1.5` iff the dealer holds
    the opposite `BackAttack*Power` from `SurroundedPower`'s current facing (`SurroundedPower.cs:46-72`). -/
theorem surrounded_backAttack_multiplier_matches_facing (ctx : ListenerCtx)
    (target d : Creature) (amt : Dec) (props : ValueProp) (cardSource : Option CardInstance)
    (hOwner : ctx.ownerId = some target.id) :
    (ctx.internalData.getBoolD InternalKey.surroundedFacingLeft false = false →
      surroundedBehavior.modifyDamageMultiplicative ctx (some target) amt props (some d) cardSource =
        if d.hasPower (ModelId.mkPower "BACK_ATTACK_LEFT_POWER") then Dec.ofScaled 15 1 else Dec.one) ∧
    (ctx.internalData.getBoolD InternalKey.surroundedFacingLeft false = true →
      surroundedBehavior.modifyDamageMultiplicative ctx (some target) amt props (some d) cardSource =
        if d.hasPower (ModelId.mkPower "BACK_ATTACK_RIGHT_POWER") then Dec.ofScaled 15 1 else Dec.one) := by
  constructor
  · intro hFace
    simp [surroundedBehavior, hOwner, hFace]
  · intro hFace
    simp [surroundedBehavior, hOwner, hFace]

/-- `SlothPower.ShouldPlay` forbids playing owner cards once `slothCardsPlayed ≥ Amount`
    and permits them strictly below `Amount` (`SlothPower.cs:22-29`). -/
theorem sloth_blocks_play_at_limit (ctx : ListenerCtx) (cs : CombatState)
    (card : CardInstance) (autoPlay : AutoPlayType) (p : Player)
    (hFind : cs.findPlayer card.ownerId = some p) (hOwner : ctx.ownerId = some p.creatureId) :
    ((ctx.internalData.getNatD InternalKey.slothCardsPlayed 0 : Int) ≥ ctx.amount →
      slothBehavior.shouldPlay ctx cs card autoPlay = false) ∧
    ((ctx.internalData.getNatD InternalKey.slothCardsPlayed 0 : Int) < ctx.amount →
      slothBehavior.shouldPlay ctx cs card autoPlay = true) := by
  constructor
  · intro hGe
    have hLt : ¬ ((ctx.internalData.getNatD InternalKey.slothCardsPlayed 0 : Int) < ctx.amount) := by omega
    simp [slothBehavior, hFind, hOwner, hLt]
  · intro hLt
    simp [slothBehavior, hFind, hOwner, hLt]

/-- `setMonsterMoveImmediate` installs `moveId` as both current and pending move, clears
    `stunMoveId`, and preserves all player orb capacities (`MonsterModel.SetMoveImmediate`). -/
theorem setMonsterMoveImmediate_sets_move_and_preserves_orbCapacities (cs : CombatState)
    (oid : CreatureId) (moveId : String) (followUp : Option String) (c : Creature) (m : MonsterInfo)
    (hMem : c ∈ cs.enemies) (hId : c.id = oid) (hMon : c.monster = some m) :
    (∃ c' ∈ (setMonsterMoveImmediate cs oid moveId followUp).enemies,
      c'.id = oid ∧
      c'.monster = some { m with
        currentMoveId := moveId
        nextMoveId := moveId
        stunFollowUp := followUp
        stunMoveId := none
        intendsToAttack := false }) ∧
    playerOrbCapacities (setMonsterMoveImmediate cs oid moveId followUp) = playerOrbCapacities cs := by
  constructor
  · unfold setMonsterMoveImmediate CombatState.updateCreature
    refine ⟨_, List.mem_map.mpr ⟨c, hMem, rfl⟩, ?_, ?_⟩
    · simp [hId]
    · simp [hId, hMon]
  · exact setMonsterMoveImmediate_preserves_orbCapacities cs oid moveId followUp

/-- A blocked or unpowered hit never costs maximum HP, even if the dealer owns Paper Cuts. -/
theorem paperCuts_requires_powered_hp_loss (ctx : ListenerCtx) (cs : CombatState)
    (r : DamageResult) (dealer : Option CreatureId) (card : Option CardInstance)
    (h : r.props.isPoweredAttack = false ∨ r.unblockedDamage = 0) :
    paperCutsBehavior.afterDamageGiven ctx cs r dealer card = none := by
  rcases h with h | h <;> simp [paperCutsBehavior, h]

/-- Adaptable retains only its owner, and only the pending respawn makes it untargetable. -/
theorem adaptable_retention_and_hitting (ctx : ListenerCtx) (c : Creature) :
    (adaptableBehavior.shouldCreatureBeRemovedFromCombatAfterDeath ctx c = false ↔
      ctx.ownerId = some c.id) ∧
    (adaptableBehavior.shouldAllowHitting ctx c = false ↔
      ctx.ownerId = some c.id ∧ ctx.internalData.getBoolD InternalKey.adaptableReviving = true) := by
  simp [adaptableBehavior]

/-- A suspended mandatory exhaust cannot use a stale card, a foreign choice ID or a skip. -/
theorem mandatoryExhaust_accepts_live (p : PendingCardChoice) (cs : CombatState)
    (action : p.action = .exhaustHand) (lo : p.minimum = 1) (hi : p.maximum = 1)
    (pid : PlayerId) (id : Nat) (cid : CardInstanceId) :
    p.accepts cs pid id (.cards [cid]) =
      (!p.automatic && pid == p.chooser && id == p.choiceId &&
       (p.candidates.contains cid &&
        (CardChoiceAction.candidates (p.behaviorReg cs) p.upgradeSpec .exhaustHand cs pid).contains cid)) ∧
    p.accepts cs pid id .skipped = false := by
  have singleton : [cid].eraseDups = [cid] := by rfl
  simp [PendingCardChoice.accepts, action, lo, hi, singleton]

end Sts2Proofs
