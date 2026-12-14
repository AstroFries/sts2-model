/-
  Headless card, potion, and monster execution over `EffectM`,
  resumable choices, nested auto-plays, and `DamageAttribution` capture.
-/
import Sts2Model.Combat.EffectM
import Sts2Model.Hook.RunBehavior

namespace Sts2Model.Combat

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Mechanics
open Sts2Model.Multiplayer

/-- Play specification for a vanilla or mod card.
    Pre-conditions run before spending energy/stars (`spendResources`). -/
structure CardPlaySpec where
  effect              : EffectM Unit := pure ()
  requiresHistory     : CombatState → PlayerId → Bool := fun _ _ => false
  requiresFlorescence : Bool := false
  isOpaque            : Bool := false

/-- An `OnUse` program with target and applier rules for a potion. -/
structure PotionProgram where
  targetType      : TargetType
  effect          : EffectM Unit
  usage           : PotionUsage := .combatOnly
  powerFromTarget : Bool := false
  isOpaque        : Bool := false

/-- Executable monster move paired with its RNG requirements. -/
structure MonsterMove where
  moveId             : StateId
  effect             : EffectM Unit := pure ()
  requiresShuffleRng : Bool := false
  isAttackIntent     : Bool := false

/-- Monster move state machine paired with `EffectM` moves and room-entry setup. -/
structure MonsterBlueprint where
  modelId                 : ModelId
  stateMachine            : MonsterStateMachine
  moveEffects             : StateId → Option MonsterMove
  afterAddedToRoom        : EffectM Unit := pure ()
  shouldDisappearFromDoom : Bool := true
  preRollMoves            : Bool := false

/-- Closed headless simulation environment (no UI / Godot runtime required). -/
structure EffectEnv where
  transformationPool : Player → CardInstance → Except String (List String) :=
    fun _ _ => .error "missing transformation pool"
  unlockedClasses : Player → List ModelId := fun _ => []
  multiplayerRewardCards : Player → Except String (List (String × CardRarity)) :=
    fun _ => .error "missing multiplayer reward pool"
  eligibleStartingRelic : Player → ModelId → Except String Bool :=
    fun _ _ => .error "missing starting relic eligibility"
  classRewardCards : Player → ModelId → Except String (List (String × CardRarity)) :=
    fun _ _ => .error "missing class reward pool"
  behaviorReg      : CombatState → BehaviorRegistry := fun _ _ => HookBehavior.neutral
  cardFactory      : CardFactory := fun _ _ _ => none
  upgradeSpec      : CardUpgradeLookup := fun _ => none
  combatCardPool   : CombatCardPoolKind → Player → Bool → CombatCardPoolFilter → List String :=
    fun _ _ _ _ => []
  combatPotionPool : Player → List (String × PotionRarity) := fun _ => []
  outOfCombatPotionPool : Player → List (String × PotionRarity) := fun _ => []
  cardEffect       : CardInstance → Option CardPlaySpec := fun _ => none
  potionEffect     : ModelId → Option PotionProgram := fun _ => none
  monsterBlueprint : ModelId → Option MonsterBlueprint := fun _ => none
  runRelic         : RunRelicRegistry := fun _ => RunRelicBehavior.neutral
  eventSpec        : EventRegistry := fun _ => none
  isRelicTradable  : RelicInstance → Bool := fun _ => true
  isRelicAllowedInShops : ModelId → Bool := fun _ => true
  curseModifierPool : List String := []

def EffectEnv.toEffectCtx (env : EffectEnv) (actorPid : Option PlayerId) (actorCid : CreatureId)
    (chosenTarget : Option CreatureId := none) (cardSource : Option CardInstance := none)
    (cardPlay : Option CardPlay := none) (powerApplier : Option CreatureId := none)
    (stepIdx : Nat := 0) (creatorPid : Option PlayerId := none) : EffectCtx :=
  { behaviorReg := env.behaviorReg
  , cardFactory := env.cardFactory
  , upgradeSpec := env.upgradeSpec
  , combatCardPool := env.combatCardPool
  , combatPotionPool := env.combatPotionPool
  , outOfCombatPotionPool := env.outOfCombatPotionPool
  , actorPid
  , creatorPid
  , actorCid
  , chosenTarget
  , cardSource
  , cardPlay
  , powerApplier
  , stepIdx }

/-- Execute an `EffectM Unit` against an `EffectEnv` synchronously (for potions, monster moves,
    room entry, and direct effect unit tests). -/
def runEffectM (env : EffectEnv) (cs : CombatState) (actorPid : Option PlayerId)
    (actorCid : CreatureId) (chosenTarget : Option CreatureId) (cardSource : Option CardInstance)
    (stepIdx : Nat) (choiceStream : ChoiceStream) (eff : EffectM Unit)
    (powerApplier : Option CreatureId := none) (cardPlay : Option CardPlay := none) :
    CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream :=
  let ctx := env.toEffectCtx actorPid actorCid chosenTarget cardSource cardPlay powerApplier stepIdx
  let st0 : EffectState := { combat := cs, stream := choiceStream }
  match EffectM.runSync ctx st0 eff with
  | .ok st' => (st'.combat, st'.history, st'.attributions, st'.stream)
  | .error _ => (cs, [], [], choiceStream)

/-- Native fresh-room setup only; do not replay on already-running combat snapshots.
    `CombatManager.AfterCreatureAdded` runs before `IsInProgress` and `BeforeCombatStart`. -/
def runMonsterRoomEntry (env : EffectEnv) (cs : CombatState) : CombatState :=
  let prepared := cs.enemies.foldl (fun state enemy =>
    let mid := (enemy.monster.map (·.modelId)).getD enemy.modelId
    match env.monsterBlueprint mid with
    | some bp =>
      let ctx := env.toEffectCtx none enemy.id none none none none 0
      match EffectM.runSync ctx { combat := state } bp.afterAddedToRoom with
      | .ok result => result.combat
      | .error msg => { state with deathEffectError := some msg }
    | none => state) { cs with isInProgress := false }
  { prepared with isInProgress := cs.isInProgress }

inductive CardTask where
  | startSegment (info : CardPlay) (source : CardInstance) (initialSpec : Option CardPlaySpec := none)
  | runEffect (info : CardPlay) (source : CardInstance) (ctx : EffectCtx) (eff : EffectM Unit)
  | autoPlay (cards : List CardInstance) (type : AutoPlayType) (forceExhaust : Bool)
      (forcedTarget : Option CreatureId := none) (upgradeBeforePlay : Bool := false)
      (skipXCapture : Bool := false)
  | afterPlay (info : CardPlay) (source : CardInstance) (listeners : List ListenerRef)
  | runPotionEffect (ownerPid : PlayerId) (pot : PotionInstance) (target : Option CreatureId)
      (ctx : EffectCtx) (eff : EffectM Unit)
  | afterPotion (ownerPid : PlayerId) (pot : PotionInstance) (target : Option CreatureId)
  | startTurn (pid : PlayerId) (baseDraw : Nat)
  | continueTurnSetup (pid : PlayerId) (baseDraw : Nat)
      (inStartChoices : Bool) (pendingEffects : List BeforeHandDrawEffect) (pendingRefs : List ListenerRef)
  | turnChoice (request : TurnStartChoiceEffect)
  | turnStep (step : CardPileHookStep)
  | drawTurnCards (pid : PlayerId) (remaining : Nat) (fromHandDraw : Bool)
      (onDone : CombatState → List CardTask)
  | afterDrawnCard (card : CardInstance) (fromHandDraw : Bool)
  | finishTurnSetup (finalize : CombatState → ChoiceStream →
      Except String (CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream × CombatOutcome))

/-- Suspended `CardSelectCmd` request; payment and preceding operations already ran. -/
structure PendingCardChoice where
  actionOwner : PlayerId
  chooser     : PlayerId
  choiceId    : Nat
  action      : CardChoiceAction
  candidates  : List CardInstanceId
  minimum     : Nat
  maximum     : Nat
  fuel        : Nat
  behaviorReg : CombatState → BehaviorRegistry := fun _ _ => HookBehavior.neutral
  upgradeSpec : CardUpgradeLookup := fun _ => none
  resumeTasks : List CardInstanceId → List CardTask := fun _ => []

instance : Inhabited PendingCardChoice where
  default := ⟨0, 0, 0, .discardHand, [], 0, 0, 0, (fun _ _ => HookBehavior.neutral), fun _ => none, fun _ => []⟩

instance : BEq PendingCardChoice where
  beq a b :=
    a.actionOwner == b.actionOwner &&
    a.chooser == b.chooser &&
    a.choiceId == b.choiceId &&
    a.action == b.action &&
    a.candidates == b.candidates &&
    a.minimum == b.minimum &&
    a.maximum == b.maximum &&
    a.fuel == b.fuel

instance : Repr PendingCardChoice where
  reprPrec p _ :=
    s!"PendingCardChoice(owner={p.actionOwner}, chooser={p.chooser}, choiceId={p.choiceId}, min={p.minimum}, max={p.maximum})"

def PendingCardChoice.automatic (p : PendingCardChoice) : Bool :=
  match p.action with
  | .choosePower .. | .chooseOfferedCard .. => false
  | _ => automaticCardChoice p.candidates p.minimum p.maximum

def PendingCardChoice.accepts (p : PendingCardChoice) (cs : CombatState)
    (pid : PlayerId) (id : Nat) (choice : ChoiceResult) : Bool :=
  !p.automatic && pid == p.chooser && id == p.choiceId &&
  match p.action, choice with
  | .choosePower offers, .index idx => idx < offers.length
  | .choosePower .., _ => false
  | .chooseOfferedCard offered _ _, .index idx => idx < offered.length
  | .chooseOfferedCard _ canSkip _, .skipped => canSkip
  | .chooseOfferedCard .., _ => false
  | _, .cards ids =>
      let current := p.action.candidates (p.behaviorReg cs) p.upgradeSpec cs pid
      let count := ids.length
      p.minimum ≤ count && count ≤ p.maximum && ids.eraseDups.length == count &&
        ids.all (fun cid => p.candidates.contains cid && current.contains cid)
  | _, _ => false

structure HeadlessCardResult where
  combat : CombatState
  accepted : Bool := false
  history : List CombatHistoryEntryEx := []
  attributions : List DamageAttribution := []
  stream : ChoiceStream := []
  outcome : CombatOutcome := .ongoing
  sync : PlayerChoiceSynchronizer := {}
  pending : Option PendingCardChoice := none
  error : Option String := none

private def resolveCardPlaySpec (env : EffectEnv) (cs : CombatState) (pid : PlayerId)
    (card : CardInstance) : Except String CardPlaySpec := do
  let some spec := env.cardEffect card | throw s!"unmodeled card: {card.modelId.entry}"
  if (card.internalData.getNat? InternalKey.florescenceExhausted).isNone && spec.requiresFlorescence then
    throw s!"missing Florescence count for card: {card.modelId.entry}"
  if !cs.historyComplete &&
      (Mechanics.melodyCostNeedsHistory card || Mechanics.lostLuteNeedsHistory cs card ||
        Mechanics.melodyListenerNeedsHistory cs card ||
        spec.requiresHistory cs pid) then
    throw s!"missing combat history for card: {card.modelId.entry}"
  return spec

/-- Enter Play after the caller has resolved payment or chosen auto-play captures. -/
private def enterCardPlay (env : EffectEnv) (cs : CombatState) (player : Player)
    (card : CardInstance) (play : CardPlay) (capture : CardInstance → CardInstance)
    (skipXCapture : Bool := false) :
    CombatState × CardPlay × CardInstance :=
  let inPlay := cs.updatePlayer player.playerId fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        { pcs with
          piles := (moveCard pcs.piles card.instanceId .play .bottom capture).1
          playedTagsThisTurn := pcs.playedTagsThisTurn ++ card.tags } }
  let play :=
    if play.isAutoPlay then
      let cost := if card.energyCost.costsX then
        if skipXCapture then card.energyCost.capturedXValue
        else ((inPlay.findPlayer card.ownerId).bind (·.combatState)).elim 0 (·.energy)
      else (effectiveEnergyCost inPlay (env.behaviorReg inPlay) card).toNat
      { play with energyValue := some cost }
    else play
  let (resolved, play) := resolveCardPlayResultLocation inPlay (env.behaviorReg inPlay) player card play
  let source := resolved.cardAtPlayFinish play card
  let (prepared, play) := resolveCardPlayCount resolved (env.behaviorReg resolved) source play
  (prepared, play, source)

private def beginAfterPlay (env : EffectEnv) (stepIdx : Nat) (r : HeadlessCardResult)
    (play : CardPlay) (source : CardInstance) : HeadlessCardResult × CardTask :=
  if (finishDeadOwnerEffect r.combat play.playerId).isSome then (r, .afterPlay play source [])
  else
    let played := r.combat.cardAtPlayFinish play source
    let reg := env.behaviorReg r.combat
    let (enchanted, receipt) := runCardEnchantmentOnPlay r.combat reg played play
    let (enchEvents, enchAttrs) := match receipt with
      | none => ([], [])
      | some (.draw owner cards) => (cards.map (drawEffectEntry enchanted owner), [])
      | some (.block owner amount) =>
          ([CombatHistoryEntryEx.blockGained enchanted.roundNumber enchanted.currentSide owner amount
            BlockProps.card (some played.instanceId)], [])
      | some (.selfDamage owner amount props results) =>
          (r.combat.findCreature owner).elim ([], []) fun target =>
            let (hist, attr) := describeDamageHit r.combat enchanted reg stepIdx (some owner) target
              amount props (some played) .all results
            let hist := if r.combat.isInProgress && !r.combat.isEnding && !isCombatEnding r.combat reg then hist else []
            (hist, [attr])
    let resolved := { r with combat := enchanted, history := r.history ++ enchEvents
                             attributions := r.attributions ++ enchAttrs }
    if (finishDeadOwnerEffect enchanted play.playerId).isSome then (resolved, .afterPlay play played [])
    else
      let cs := enchanted.recordCardPlayFinished play played
      let done := CombatHistoryEntryEx.cardPlayFinished cs.roundNumber cs.currentSide play (played.hasKeyword .ethereal)
      let listeners := if cs.isInProgress then snapshotCombatListeners cs else []
      ({ resolved with combat := cs, history := resolved.history ++ [done] }, .afterPlay play played listeners)

private def dispatchLateAfterPlay (env : EffectEnv) (state : CombatState) (play : CardPlay)
    (source : CardInstance) : CombatState :=
  if !state.isInProgress || (finishDeadOwnerEffect state play.playerId).isSome then state
  else runSnapshotHooks (snapshotCombatListeners state) state fun cs ref =>
    runAfterCardPlayedLateListener cs (env.behaviorReg cs) ref source play

private def finishCardSeries (env : EffectEnv) (play : CardPlay)
    (r : HeadlessCardResult) (outermost : Bool) : HeadlessCardResult :=
  let after := r.combat
  let (moved, post) := match finishDeadOwnerEffect after play.playerId with
    | some cleaned => (if outermost then cleaned else after, [])
    | none =>
        let (moved, exhausted) := movePlayedCard after (env.behaviorReg after) play
        (moved, if exhausted.isSome then
          [.cardExhausted moved.roundNumber moved.currentSide play.playerId play.cardId] else [])
  let (checked, outcome) := if outermost then checkWinCondition (checkAllPlayersDead moved) (env.behaviorReg moved)
    else (moved, r.outcome)
  let (checked, outcome) :=
    if outermost && checked.isInProgress then
      let emptyChecked := checkForEmptyHand checked (env.behaviorReg checked) play.playerId
      checkWinCondition (checkAllPlayersDead emptyChecked) (env.behaviorReg emptyChecked)
    else (checked, outcome)
  { r with combat := checked, outcome := outcome, history := r.history ++ post }

private def prependAutoPlay (cards : List CardInstance) (type : AutoPlayType) (forceExhaust : Bool)
    (forcedTarget : Option CreatureId := none) (upgradeBeforePlay : Bool := false)
    (rest : List CardTask) (skipXCapture : Bool := false) : List CardTask :=
  if cards.isEmpty then rest else .autoPlay cards type forceExhaust forcedTarget upgradeBeforePlay skipXCapture :: rest

private def reserveAutoPlays (env : EffectEnv) (cs : CombatState) (pid : PlayerId) (count : Nat) :
    Except String (CombatState × List CardInstance) :=
  if count == 0 || !cs.isInProgress || cs.isEnding || isCombatEnding cs (env.behaviorReg cs) then .ok (cs, [])
  else reserveDrawTopForAutoPlay cs (env.behaviorReg cs) pid count none

private def runOrdinaryAfterPlay (env : EffectEnv) (play : CardPlay) (source : CardInstance)
    (cs : CombatState) (listeners : List ListenerRef) :
    Except String (CombatState × Option (List CardInstance × List ListenerRef)) :=
  match listeners with
  | [] => .ok (cs, none)
  | ref :: tail => do
      if !containsListener cs ref then return ← runOrdinaryAfterPlay env play source cs tail
      let reg := env.behaviorReg cs
      let next ← runAfterCardPlayedListener cs reg ref source play
      let hook := (env.behaviorReg next ref.modelId).afterCardPlayedAutoPlayTop
      let count ← hook (resolveListenerCtx next ref) next (next.cardAtPlayFinish play source) play
      let (reserved, cards) ← reserveAutoPlays env next play.playerId count
      if !cards.isEmpty then return (reserved, some (cards, tail))
      let ap ← (env.behaviorReg reserved ref.modelId).afterCardPlayedAutoPlay (resolveListenerCtx reserved ref) reserved
        (reserved.cardAtPlayFinish play source) play
      match ap with
      | .none => runOrdinaryAfterPlay env play source reserved tail
      | .drawTop n =>
          let (res2, cs2) ← reserveAutoPlays env reserved play.playerId n
          if cs2.isEmpty then runOrdinaryAfterPlay env play source res2 tail
          else return (res2, some (cs2, tail))
      | .cloneForOwner powerOwner powerId recipient template pendingKey =>
          let updated := match (reserved.findCreature powerOwner).bind (fun c => c.powers.find? (·.instanceId == powerId)) with
            | none => reserved
            | some pow =>
                let ids := pow.internalData.getNatListD pendingKey []
                let restIds := ids.erase template.instanceId
                reserved.patchPowerData powerOwner powerId [(pendingKey, some (.natList restIds))]
          let (rawClone, allocated) := allocCombatCardClone updated template
          let clone := { rawClone with ownerId := recipient }
          let afterDec :=
            if (shouldPlay allocated (env.behaviorReg allocated) clone .default).1 then
              modifyPowerCommand allocated (env.behaviorReg allocated) powerOwner powerId (Dec.ofInt (-1)) none []
            else allocated
          let withClone := afterDec.updatePlayer recipient fun p =>
            { p with combatState := p.combatState.map fun pcs =>
                { pcs with piles := { pcs.piles with play := pcs.piles.play ++ [clone] } } }
          return (withClone, some ([clone], tail))

private def applyChoiceTask (env : EffectEnv) (actionOwner pid : PlayerId) (action : CardChoiceAction)
    (ids : List CardInstanceId) (rest : List CardTask) (r : HeadlessCardResult) :
    List CardTask × HeadlessCardResult :=
  match action with
  | .discardHand =>
      let (next, hist, sly) := execDiscard r.combat env.behaviorReg
        (selectedHandCards r.combat pid ids)
      (prependAutoPlay sly .slyDiscard false none false rest, { r with combat := next, history := r.history ++ hist })
  | .discardOrExhaustCurseHand =>
      let (next, hist, sly) := discardOrExhaustCurseCards r.combat env.behaviorReg pid ids
      (prependAutoPlay sly .slyDiscard false none false rest, { r with combat := next, history := r.history ++ hist })
  | .transformHandRandom =>
      let res : Except String (CombatState × List CombatHistoryEntryEx) := do
        let mut s := r.combat
        let mut hist : Array CombatHistoryEntryEx := #[]
        for cid in ids do
          let some player := s.findPlayer pid | throw "missing transform player"
          let some pcs := player.combatState | throw "missing transform player combat state"
          let some card := pcs.piles.hand.find? (·.instanceId == cid) | continue
          let pool ← env.transformationPool player card
          if pool.isEmpty then throw s!"empty transformation pool for {card.modelId.entry}"
          let some rng := s.combatCardGenerationRng | throw "missing combat card generation RNG"
          let (idx, nextRng) := rng.nextInt pool.length
          let withRng := { s with combatCardGenerationRng := some nextRng }
          let some entry := pool[idx]? | throw "invalid transformation pool index"
          let (next, repl) ← transformCombatCard env.behaviorReg withRng pid cid entry .none
          s := next
          if let some rid := repl then
            hist := hist.push (.cardGenerated s.roundNumber s.currentSide pid rid (some pid))
        return (s, hist.toList)
      match res with
      | .ok (next, hist) => (rest, { r with combat := next, history := r.history ++ hist })
      | .error e => ([], { r with error := some e })
  | _ =>
      match applyCardChoice r.combat env.behaviorReg env.upgradeSpec pid action ids (some actionOwner) with
      | .ok (next, hist) => (rest, { r with combat := next, history := r.history ++ hist })
      | .error e => ([], { r with error := some e })

private def skipAutoPlay (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance)
    (r : HeadlessCardResult) : HeadlessCardResult :=
  let pid := card.ownerId
  let cs := cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        { pcs with piles := (moveCard pcs.piles card.instanceId .play .bottom (fun _ => card)).1 } }
  if !card.isDupe && (card.exhaustOnNextPlay || card.hasKeyword .exhaust) then
    let (next, exhausted) := exhaustCard cs reg pid card.instanceId
    let history := if exhausted.isSome then
      r.history ++ [.cardExhausted cs.roundNumber cs.currentSide pid card.instanceId] else r.history
    { r with combat := next, history }
  else
    let pile := if card.isDupe then .none else .discard
    { r with combat := cs.updatePlayer pid fun p =>
        { p with combatState := p.combatState.map fun pcs =>
            { pcs with piles := (moveCard pcs.piles card.instanceId pile).1 } } }

private def prepareAutoPlay (env : EffectEnv) (r : HeadlessCardResult) (candidate : CardInstance)
    (type : AutoPlayType) (forceExhaust : Bool) (forcedTarget : Option CreatureId := none)
    (upgradeBeforePlay : Bool := false) (skipXCapture : Bool := false) : Option CardTask × HeadlessCardResult := Id.run do
  let cs := r.combat
  let reg := env.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return (none, r)
  let pid := candidate.ownerId
  let some player := cs.findPlayer pid | return (none, r)
  let some owner := cs.findCreature player.creatureId | return (none, r)
  if owner.isDead then return (none, r)
  let some pcs := player.combatState | return (none, r)
  let some current := pcs.piles.findCard candidate.instanceId | return (none, r)
  let (cs, current) ←
    if !upgradeBeforePlay then pure (cs, current)
    else match upgradeCardWith env.upgradeSpec current with
      | .error e => return (none, { r with error := some e })
      | .ok upgraded =>
          let next := cs.updatePlayer pid fun p =>
            { p with combatState := p.combatState.map fun st =>
                { st with piles := st.piles.mapCards fun c =>
                    if c.instanceId == upgraded.instanceId then upgraded else c } }
          pure (next, upgraded)
  let reg := env.behaviorReg cs
  let card := if type == .default then { current with exhaustOnNextPlay := forceExhaust } else current
  if card.hasKeyword .unplayable || !(shouldPlay cs reg card type).1 then
    return (none, skipAutoPlay cs reg card r)
  let targets : Option (List Creature) := match (reg card.modelId).cardTargetType cs card with
    | .anyEnemy => some cs.hittableEnemies
    | .anyAlly => some (cs.allies.filter fun c => c.isAlive && c.isPlayer && c.id != owner.id)
    | _ => none
  let (picked, cs) := match targets, forcedTarget with
    | none, tid => (tid, cs)
    | some _, some tid => (some tid, cs)
    | some [], none => (none, cs)
    | some eligible, none =>
        let (i, rng) := cs.rng.nextInt eligible.length
        ((eligible[i]?).map Creature.id, { cs with rng })
  if targets.isSome && picked.isNone then return (none, skipAutoPlay cs reg card r)
  if cardSeriesNeedsHistory cs card then
    return (none, { r with error := some s!"missing combat history for card: {card.modelId.entry}" })
  match resolveCardPlaySpec env cs pid card with
  | .error e => return (none, { r with error := some e })
  | .ok spec =>
      let play : CardPlay := { cardId := card.instanceId, playerId := pid, targetId := picked, isAutoPlay := true }
      let capture := if skipXCapture then id else
        fun (c : CardInstance) => c.capturePayments pcs.energy (effectiveStarCost cs reg pcs card).toNat
      let (prepared, play, source) := enterCardPlay env cs player card play capture skipXCapture
      return (some (.startSegment play source (some spec)), { r with combat := prepared })

/-- Validate only the result for the reserved player/ID. Automatic selection never consumes a result. -/
def PendingCardChoice.selection (p : PendingCardChoice) (cs : CombatState) (stream : ChoiceStream) :
    Except String (List CardInstanceId × ChoiceStream) := do
  let pid := p.chooser
  if p.automatic then
    let current := p.action.candidates (p.behaviorReg cs) p.upgradeSpec cs pid
    unless p.candidates.all (current.contains ·) do throw "automatic choice candidate left its source pile"
    pure (p.candidates, stream)
  else
    let (result, rest) := PlayerChoiceSynchronizer.consumeFromStream pid p.choiceId stream
    if rest.any (fun (p', i, _) => p' == pid && i == p.choiceId) then
      throw s!"invalid card choice for player {pid}, choice {p.choiceId}"
    match p.action, result with
    | .choosePower cards, some (.index idx) =>
        let some (card, _, _) := cards[idx]? | throw "invalid power choice index"
        return ([card.instanceId], rest)
    | .choosePower .., _ => throw "expected power choice index"
    | .chooseOfferedCard offered canSkip _, some (.index idx) =>
        if h : idx < offered.length then
          if !canSkip && offered.isEmpty then throw s!"invalid card choice for player {pid}, choice {p.choiceId}"
          else pure ([offered[idx].instanceId], rest)
        else throw s!"invalid card choice for player {pid}, choice {p.choiceId}"
    | .chooseOfferedCard _ canSkip _, some .skipped =>
        if canSkip then pure ([], rest)
        else throw s!"invalid card choice for player {pid}, choice {p.choiceId}"
    | .chooseOfferedCard .., _ =>
        throw s!"missing or invalid card choice for player {pid}, choice {p.choiceId}"
    | _, some (.cards ids) =>
        if !p.accepts cs pid p.choiceId (.cards ids) then
          throw s!"invalid card choice for player {pid}, choice {p.choiceId}"
        pure (ids, rest)
    | _, _ =>
        throw s!"missing or invalid card choice for player {pid}, choice {p.choiceId}"

/-- `CardSelectCmd.cs:208–233,653–682`: reserve before taking all automatic
    candidates. A suspended turn stores only the unexecuted task tail. -/
private def selectTurnCards (env : EffectEnv) (r : HeadlessCardResult) (fuel : Nat)
    (pid : PlayerId) (action : CardChoiceAction) (ids : List CardInstanceId) (lo hi : Nat)
    (resume : List CardInstanceId → List CardTask) :
    Except String (List CardTask × HeadlessCardResult) := do
  let (sync, id) := r.sync.reserveChoiceId pid
  let ready := { r with sync }
  if automaticCardChoice ids lo hi then
    return applyChoiceTask env pid pid action ids (resume ids) ready
  let pending : PendingCardChoice :=
    ⟨pid, pid, id, action, ids, lo, hi, fuel, env.behaviorReg, env.upgradeSpec, resume⟩
  unless r.stream.any (fun (p, i, _) => p == pid && i == id) do
    return ([], { ready with pending := some pending })
  let (chosen, stream) ← pending.selection r.combat r.stream
  return applyChoiceTask env pid pid action chosen (resume chosen) { ready with stream }

/-- `CardFactory.cs:120–130` and `ChoicesParadox.cs:34–48`: generate all
    offered instances once; the selected instance goes through normal pile insertion. -/
private def selectTurnGrid (env : EffectEnv) (r : HeadlessCardResult) (fuel : Nat)
    (pid : PlayerId) (entries : List String) (count : Nat) (canSkip : Bool)
    (keyword : Option CardKeyword) (rest : List CardTask) :
    Except String (List CardTask × HeadlessCardResult) := do
  let some rng := r.combat.combatCardGenerationRng | throw "missing combat card generation RNG"
  let (picked, nextRng) := Rng.takeRandom entries count rng
  let mut state := { r.combat with combatCardGenerationRng := some nextRng }
  let mut cards := []
  for entry in picked do
    let (id, next) := state.allocInstanceId
    let some card := env.cardFactory entry pid id | throw s!"unmodeled generated choice card: {entry}"
    cards := keyword.elim card card.addKeyword :: cards
    state := next
  let ready := { r with combat := state }
  if cards.isEmpty then return (rest, ready)
  let offered := cards.reverse
  selectTurnCards env ready fuel pid (.chooseOfferedCard offered canSkip false)
    (offered.map (·.instanceId)) (if canSkip then 0 else 1) 1 (fun _ => rest)

private def runTurnChoice (env : EffectEnv) (r : HeadlessCardResult) (fuel : Nat)
    (request : TurnStartChoiceEffect) (rest : List CardTask) :
    Except String (List CardTask × HeadlessCardResult) := do
  let cs := r.combat
  let reg := env.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return (rest, r)
  match request with
  | .discardAndDrawAny pid =>
      let ids := CardChoiceAction.candidates reg env.upgradeSpec .discardHand cs pid
      if ids.isEmpty then return (rest, r)
      selectTurnCards env r fuel pid .discardHand ids 0 ids.length fun chosen =>
        if chosen.isEmpty then rest else .turnStep (.draw pid chosen.length) :: rest
  | .exhaustHandThen pid count effect =>
      let ids := CardChoiceAction.candidates reg env.upgradeSpec .exhaustHand cs pid
      selectTurnCards env r fuel pid .exhaustHand ids count count fun _ =>
        .turnStep (.run effect) :: rest
  | .chooseDistinctCharacterCard pid count keyword =>
      let some player := cs.findPlayer pid | throw "missing turn choice player"
      let entries := env.combatCardPool .character player (cs.players.length > 1) .all
      selectTurnGrid env r fuel pid entries count false (some keyword) rest
  | .transformHandRandom pid count =>
      let ids := CardChoiceAction.candidates reg env.upgradeSpec .transformHandRandom cs pid
      if ids.isEmpty || count == 0 then return (rest, r)
      selectTurnCards env r fuel pid .transformHandRandom ids count count (fun _ => rest)

private def cardWorkLimit : Nat := 2048

private def runCardTasksCore (env : EffectEnv) (actionOwner : PlayerId) (stepIdx : Nat)
    (deferAutomatic vakuuAutoSelect : Bool) : Nat → List CardTask → HeadlessCardResult → HeadlessCardResult
  | _, [], r =>
      match r.combat.deathEffectError with
      | some msg => { r with error := some msg, accepted := false }
      | none => r
  | 0, _ :: _, r => { r with error := some "card effect exceeded the execution limit" }
  | n + 1, .autoPlay [] _ _ _ _ _ :: rest, r => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest r
  | n + 1, .autoPlay (card :: cards) type forceExhaust forcedTarget upgradeBeforePlay skipXCapture :: rest, r =>
      let (task, next) := prepareAutoPlay env r card type forceExhaust forcedTarget upgradeBeforePlay skipXCapture
      if next.error.isSome then next
      else
        let rest := prependAutoPlay cards type forceExhaust forcedTarget upgradeBeforePlay rest skipXCapture
        runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (task.elim rest (· :: rest)) next
  | n + 1, .startSegment play source initialSpec :: rest, r =>
      let cs := r.combat
      let reg := env.behaviorReg cs
      match cs.findPlayer play.playerId with
      | some player =>
          if play.playIndex >= play.playCount || !mayStartCardSegment cs reg player.creatureId then
            runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest (finishCardSeries env play r rest.isEmpty)
          else
            let card := cs.cardAtPlayFinish play source
            let specRes : Except String CardPlaySpec := match initialSpec with
              | some spec => .ok spec
              | none => resolveCardPlaySpec env cs play.playerId card
            match specRes with
            | .error message => { r with error := some message }
            | .ok spec =>
                let (started, startedPlay) := startCardSegment cs reg card play
                let ctx := env.toEffectCtx (some startedPlay.playerId) player.creatureId
                  startedPlay.targetId (some card) (some startedPlay) none stepIdx
                let work := CardTask.runEffect startedPlay card ctx spec.effect :: rest
                let history := r.history ++ [CombatHistoryEntryEx.cardPlayStarted started.roundNumber started.currentSide startedPlay]
                runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n work { r with combat := started, history }
      | none => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest r
  | n + 1, .afterPlay play source listeners :: rest, r =>
      match runOrdinaryAfterPlay env play source r.combat listeners with
      | .error message => { r with error := some message }
      | .ok (combat, none) =>
          let after := dispatchLateAfterPlay env combat play source
          let next := { r with combat := after }
          let liveCard := ((after.findPlayer play.playerId).bind (·.combatState)).bind
            (·.piles.play.find? (·.instanceId == play.cardId))
          match liveCard.bind (fun c => c.internalData.getStr? InternalKey.transformAfterPlay) with
          | some entry =>
              match transformCombatCard env.behaviorReg after play.playerId play.cardId entry .none with
              | .error message => { next with error := some message }
              | .ok (transformed, some newId) =>
                  let gen := CombatHistoryEntryEx.cardGenerated
                    transformed.roundNumber transformed.currentSide play.playerId newId (some play.playerId)
                  let next' := { next with combat := transformed, history := next.history ++ [gen] }
                  runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest
                    (finishCardSeries env { play with cardId := newId } next' rest.isEmpty)
              | .ok (transformed, none) =>
                  let next' := { next with combat := transformed }
                  runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest
                    (finishCardSeries env play next' rest.isEmpty)
          | none =>
              if play.playIndex + 1 < play.playCount then
                let step := CardTask.startSegment { play with playIndex := play.playIndex + 1 } source
                runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (step :: rest) next
              else
                runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest (finishCardSeries env play next rest.isEmpty)
      | .ok (combat, some (cards, tail)) =>
          let work := .autoPlay cards .default false none false :: .afterPlay play source tail :: rest
          runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n work { r with combat }
  | n + 1, .runEffect play source ctx eff :: rest, r =>
      let st0 : EffectState := { combat := r.combat, stream := r.stream }
      match eff ctx st0 with
      | .done () st' =>
        if let some msg := st'.combat.deathEffectError then { r with error := some msg, accepted := false }
        else
          let next :=
            { r with
              combat := st'.combat
              history := r.history ++ st'.history
              attributions := r.attributions ++ st'.attributions
              stream := st'.stream }
          let (afterNext, work) := beginAfterPlay env stepIdx next play source
          runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (work :: rest) afterNext
      | .fail message _ => { r with error := some message }
      | .autoPlay cards tp forceExhaust forcedTarget upgradeBeforePlay st' resume =>
          let next :=
            { r with
              combat := st'.combat
              history := r.history ++ st'.history
              attributions := r.attributions ++ st'.attributions
              stream := st'.stream }
          let resumeTask := CardTask.runEffect play source ctx (fun c s => resume c s) :: rest
          runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
            (prependAutoPlay cards tp forceExhaust forcedTarget upgradeBeforePlay resumeTask) next
      | .awaitChoice req st' resume =>
          let next :=
            { r with
              combat := st'.combat
              history := r.history ++ st'.history
              attributions := r.attributions ++ st'.attributions
              stream := st'.stream }
          let cs := next.combat
          let reg := env.behaviorReg cs
          let pid := req.chooser
          if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg ||
              !((cs.findPlayer pid).bind (fun p => cs.findCreature p.creatureId)).any Creature.isAlive then
            let skipTask := CardTask.runEffect play source ctx (fun c s => resume [] c s) :: rest
            runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n skipTask next
          else
            let cs := (tryUndoReadyToEndTurn cs pid).1
            let (sync, id) := next.sync.reserveChoiceId pid
            let ids := req.action.candidates reg env.upgradeSpec cs pid
            let ready := { next with combat := cs, sync }
            let resumeFn := fun (chosen : List CardInstanceId) =>
              CardTask.runEffect play source ctx (fun c s => resume chosen c s) :: rest
            let isOffered := match req.action with | .chooseOfferedCard .. => true | _ => false
            if vakuuAutoSelect then
              let chosen := match req.action with
                | .chooseOfferedCard offered _ _ => (offered.head?.map fun c => [c.instanceId]).getD []
                | .choosePower offers => (offers.head?.map fun o => [o.1.instanceId]).getD []
                | _ => ids.take req.maximum
              let (queue, afterChoice) := applyChoiceTask env actionOwner pid req.action chosen (resumeFn chosen) ready
              runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n queue afterChoice
            else if !deferAutomatic && !isOffered && automaticCardChoice ids req.minimum req.maximum then
              let (queue, afterChoice) := applyChoiceTask env actionOwner pid req.action ids (resumeFn ids) ready
              runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n queue afterChoice
            else
              let pending : PendingCardChoice :=
                ⟨actionOwner, pid, id, req.action, ids, req.minimum, req.maximum, n, env.behaviorReg, env.upgradeSpec, resumeFn⟩
              { ready with pending := some pending }
  | n + 1, .runPotionEffect ownerPid pot target ctx eff :: rest, r =>
      let st0 : EffectState := { combat := r.combat, stream := r.stream }
      match eff ctx st0 with
      | .done () st' =>
        if let some msg := st'.combat.deathEffectError then { r with error := some msg, accepted := false }
        else
          let next :=
            { r with
              combat := st'.combat
              history := r.history ++ st'.history
              attributions := r.attributions ++ st'.attributions
              stream := st'.stream }
          runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (.afterPotion ownerPid pot target :: rest) next
      | .fail message _ => { r with error := some message }
      | .autoPlay cards tp forceExhaust forcedTarget upgradeBeforePlay st' resume =>
          let next :=
            { r with
              combat := st'.combat
              history := r.history ++ st'.history
              attributions := r.attributions ++ st'.attributions
              stream := st'.stream }
          let resumeTask := CardTask.runPotionEffect ownerPid pot target ctx (fun c s => resume c s) :: rest
          runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
            (prependAutoPlay cards tp forceExhaust forcedTarget upgradeBeforePlay resumeTask) next
      | .awaitChoice req st' resume =>
          let next :=
            { r with
              combat := st'.combat
              history := r.history ++ st'.history
              attributions := r.attributions ++ st'.attributions
              stream := st'.stream }
          let cs := next.combat
          let reg := env.behaviorReg cs
          let pid := req.chooser
          if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg ||
              !((cs.findPlayer pid).bind (fun p => cs.findCreature p.creatureId)).any Creature.isAlive then
            let skipTask := CardTask.runPotionEffect ownerPid pot target ctx (fun c s => resume [] c s) :: rest
            runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n skipTask next
          else
            let cs := (tryUndoReadyToEndTurn cs pid).1
            let (sync, id) := next.sync.reserveChoiceId pid
            let ids := req.action.candidates reg env.upgradeSpec cs pid
            let ready := { next with combat := cs, sync }
            let resumeFn := fun (chosen : List CardInstanceId) =>
              CardTask.runPotionEffect ownerPid pot target ctx (fun c s => resume chosen c s) :: rest
            let isOffered := match req.action with | .chooseOfferedCard .. => true | _ => false
            if vakuuAutoSelect then
              let chosen := match req.action with
                | .chooseOfferedCard offered _ _ => (offered.head?.map fun c => [c.instanceId]).getD []
                | .choosePower offers => (offers.head?.map fun o => [o.1.instanceId]).getD []
                | _ => ids.take req.maximum
              let (queue, afterChoice) := applyChoiceTask env actionOwner pid req.action chosen (resumeFn chosen) ready
              runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n queue afterChoice
            else if !deferAutomatic && !isOffered && automaticCardChoice ids req.minimum req.maximum then
              let (queue, afterChoice) := applyChoiceTask env actionOwner pid req.action ids (resumeFn ids) ready
              runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n queue afterChoice
            else
              let pending : PendingCardChoice :=
                ⟨actionOwner, pid, id, req.action, ids, req.minimum, req.maximum, n, env.behaviorReg, env.upgradeSpec, resumeFn⟩
              { ready with pending := some pending }
  | n + 1, .afterPotion ownerPid pot target :: rest, r =>
      let csAfterEff := r.combat
      let (afterUse, extraHist) :=
        if let some cleaned := finishDeadOwnerEffect csAfterEff ownerPid then
          (if rest.isEmpty then cleaned else csAfterEff, [])
        else
          let refs := snapshotRunListeners { players := csAfterEff.players } (some csAfterEff)
          let afterHook := refs.foldl (fun state ref =>
            if containsRunDeckListener state ref || containsListener state ref then
              let reg := env.behaviorReg state
              let effects := (reg ref.modelId).afterPotionUsed
                (resolveListenerCtx state ref) state ownerPid pot target
              executeHookEffects state reg effects
            else state) csAfterEff
          let hist := if csAfterEff.isInProgress then
            [CombatHistoryEntryEx.potionUsed csAfterEff.roundNumber csAfterEff.currentSide ownerPid pot.modelId target]
          else []
          (afterHook, hist)
      let (csChecked, outcome) :=
        if rest.isEmpty then checkWinCondition (checkAllPlayersDead afterUse) (env.behaviorReg afterUse)
        else (afterUse, r.outcome)
      let (csChecked, outcome) :=
        if rest.isEmpty && csChecked.isInProgress then
          let emptyChecked := checkForEmptyHand csChecked (env.behaviorReg csChecked) ownerPid
          checkWinCondition (checkAllPlayersDead emptyChecked) (env.behaviorReg emptyChecked)
        else (csChecked, outcome)
      runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest
        { r with combat := csChecked, history := r.history ++ extraHist, outcome := outcome }
  | n + 1, .startTurn pid baseDraw :: rest, r =>
      let cs := r.combat
      if cs.isInProgress && (cs.findPlayer pid).any (fun p =>
          p.combatState.isSome && !(cs.findCreature p.creatureId).any Creature.isDead) then
        let energized := setupPlayerTurnEnergy cs (env.behaviorReg cs) pid []
        let refs := snapshotCombatListeners energized []
        runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
          (.continueTurnSetup pid baseDraw false [] refs :: rest) { r with combat := energized }
      else runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest r
  | n + 1, .turnStep step :: rest, r =>
      let combat := executeCardPileHookSteps r.combat (env.behaviorReg r.combat) [step]
      runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest { r with combat }
  | n + 1, .turnChoice request :: rest, r =>
      match runTurnChoice env r n request rest with
      | .error msg => { r with error := some msg }
      | .ok (work, next) => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n work next
  | n + 1, .afterDrawnCard card fromHandDraw :: rest, r =>
      let cs := r.combat
      let next := dispatchAfterCardDrawnOne cs (env.behaviorReg cs) card fromHandDraw
      runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest { r with combat := next }
  | n + 1, .drawTurnCards pid remaining fromHandDraw onDone :: rest, r =>
      let cs0 := r.combat
      let reg0 := env.behaviorReg cs0
      if remaining == 0 || !cs0.isInProgress || cs0.isEnding || isCombatEnding cs0 reg0 then
        runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (onDone cs0 ++ rest) r
      else match cs0.findPlayer pid with
      | none => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (onDone cs0 ++ rest) r
      | some player =>
          if !(shouldDraw cs0 reg0 player fromHandDraw []).1 then
            runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (onDone cs0 ++ rest) r
          else match player.combatState with
          | none => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (onDone cs0 ++ rest) r
          | some pcs =>
              if pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then
                runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (onDone cs0 ++ rest) r
              else if pcs.piles.draw.isEmpty then
                if pcs.piles.discard.isEmpty then
                  runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (onDone cs0 ++ rest) r
                else
                  let (shuffled, choices) := shufflePlayerDrawWithChoices cs0 reg0 pid
                  let nextR := { r with combat := shuffled }
                  let cont : List CardTask := .drawTurnCards pid remaining fromHandDraw onDone :: rest
                  match choices with
                  | [] => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n cont nextR
                  | (spid, sCount) :: _ =>
                      let act := CardChoiceAction.moveFromPile .draw .hand .all false
                      let ids := act.candidates (env.behaviorReg shuffled) env.upgradeSpec shuffled spid
                      match selectTurnCards env nextR n spid act ids sCount sCount (fun _ => cont) with
                      | .error msg => { nextR with error := some msg }
                      | .ok (work, chosenR) =>
                          runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n work chosenR
              else match pcs.piles.draw with
              | [] => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n (onDone cs0 ++ rest) r
              | topCard :: restDraw =>
                  let moved := cs0.updatePlayer pid fun p =>
                    { p with combatState := some { pcs with piles := { pcs.piles with draw := restDraw, hand := pcs.piles.hand ++ [topCard] } } }
                  let recorded := moved.recordHistory (.cardDrawn moved.turnStamp pid topCard.instanceId fromHandDraw topCard.cardType)
                  let (afterEarly, shouldAuto) := dispatchAfterCardDrawnEarly recorded (env.behaviorReg recorded) topCard fromHandDraw
                  let hist := r.history ++ [.cardDrawn recorded.roundNumber recorded.currentSide pid topCard.instanceId fromHandDraw]
                  let nextR := { r with combat := afterEarly, history := hist }
                  let tail := CardTask.afterDrawnCard topCard fromHandDraw ::
                    .drawTurnCards pid (remaining - 1) fromHandDraw onDone :: rest
                  let work := if shouldAuto then prependAutoPlay [topCard] .default false none false tail else tail
                  runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n work nextR
  | n + 1, .continueTurnSetup pid baseDraw inStartChoices pendingEffects pendingRefs :: rest, r =>
      let cs0 := r.combat
      if !cs0.isInProgress then
        runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest r
      else if !inStartChoices then
        let reg := env.behaviorReg cs0
        match pendingEffects with
        | .choosePower offers :: effTail =>
            match preparePowerOffers env.cardFactory cs0 pid offers with
            | .error msg => { r with error := some msg }
            | .ok (allocated, cards) =>
                let (sync, id) := r.sync.reserveChoiceId pid
                let act := CardChoiceAction.choosePower cards
                let resumeFn := fun (_ : List CardInstanceId) =>
                  .continueTurnSetup pid baseDraw false effTail pendingRefs :: rest
                let pending : PendingCardChoice :=
                  ⟨pid, pid, id, act, cards.map (·.1.instanceId), 1, 1, n, env.behaviorReg, env.upgradeSpec, resumeFn⟩
                let ready := { r with combat := allocated, sync }
                match PlayerChoiceSynchronizer.consumeFromStream pid id ready.stream with
                | (none, _) => { ready with pending := some pending }
                | (some (.index idx), remaining) =>
                    if h : idx < cards.length then
                      let chosen := [cards[idx].1.instanceId]
                      let (queue, next) := applyChoiceTask env pid pid act chosen (resumeFn chosen)
                        { ready with stream := remaining }
                      runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n queue next
                    else { ready with error := some "invalid power choice index" }
                | _ => { ready with error := some "expected power choice index" }
        | .chooseDistinctFromListToHand entries count canSkip :: effTail =>
            let work := CardTask.continueTurnSetup pid baseDraw false effTail pendingRefs :: rest
            if cs0.isEnding || isCombatEnding cs0 reg [] || entries.isEmpty || count == 0 then
              runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n work r
            else
              match selectTurnGrid env r n pid entries count canSkip none work with
              | .error msg => { r with error := some msg }
              | .ok (queue, next) => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n queue next
        | .chooseDrawToHandAndRemovePower targetPid count powerOwner powerId :: effTail =>
            let cont := CardTask.turnStep (.run (.removePower powerOwner powerId)) ::
              .continueTurnSetup pid baseDraw false effTail pendingRefs :: rest
            if cs0.isEnding || isCombatEnding cs0 reg [] then
              runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n cont r
            else
              let shuffled := shuffleIfDrawEmpty cs0 reg targetPid []
              let nextR := { r with combat := shuffled }
              let act := CardChoiceAction.moveFromPile .draw .hand .all false
              let ids := act.candidates (env.behaviorReg shuffled) env.upgradeSpec shuffled targetPid
              if ids.isEmpty || count == 0 then
                runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n cont nextR
              else
                match selectTurnCards env nextR n targetPid act ids count count (fun _ => cont) with
                | .error msg => { nextR with error := some msg }
                | .ok (queue, chosenR) =>
                    runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n queue chosenR
        | eff :: effTail =>
            match applyOneBeforeHandDrawEffect cs0 reg pid [] eff with
            | .error msg => { r with error := some msg }
            | .ok cs1 =>
                runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
                  (.continueTurnSetup pid baseDraw false effTail pendingRefs :: rest)
                  { r with combat := cs1 }
        | [] =>
            match pendingRefs with
            | ref :: refTail =>
                if !cs0.isEnding && !isCombatEnding cs0 reg [] && containsListener cs0 ref then
                  match cs0.findPlayer pid with
                  | none =>
                      runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
                        (.continueTurnSetup pid baseDraw false [] refTail :: rest) r
                  | some player =>
                      let effs := (reg ref.modelId).beforeHandDraw (resolveListenerCtx cs0 ref) cs0 player
                      runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
                        (.continueTurnSetup pid baseDraw false effs refTail :: rest) r
                else
                  runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
                    (.continueTurnSetup pid baseDraw false [] refTail :: rest) r
            | [] =>
                if hasInteractiveDrawOrShuffleHook cs0 reg [] then
                  let (beforeDraw, drawCount) := preparePlayerTurnHandDraw cs0 reg pid baseDraw []
                  let work := CardTask.drawTurnCards pid drawCount true
                    (fun drawn => [.continueTurnSetup pid baseDraw true [] (snapshotCombatListeners drawn [])]) :: rest
                  runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n work { r with combat := beforeDraw }
                else
                  let drawn := drawPlayerTurnHand cs0 reg pid baseDraw []
                  runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
                    (.continueTurnSetup pid baseDraw true [] (snapshotCombatListeners drawn []) :: rest)
                    { r with combat := drawn }
      else
        let reg := env.behaviorReg cs0
        match pendingRefs with
        | ref :: refTail =>
            if cs0.isEnding || isCombatEnding cs0 reg then
              runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n
                (.continueTurnSetup pid baseDraw true [] [] :: rest) r
            else
              match runPlayerTurnStartListener cs0 reg pid ref [] with
              | .error msg => { r with error := some msg }
              | .ok (combat, requests) =>
                  let tail := CardTask.continueTurnSetup pid baseDraw true [] refTail :: rest
                  let work := requests.foldr (fun req acc => .turnChoice req :: acc) tail
                  runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n work { r with combat }
        | [] =>
            match finishPlayerTurnSetup cs0 reg pid [] with
            | .error msg => { r with error := some msg }
            | .ok combat => runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest { r with combat }
  | n + 1, .finishTurnSetup finalize :: rest, r =>
      match finalize r.combat r.stream with
      | .error msg => { r with error := some msg }
      | .ok (finalCs, fHist, fAttrs, fStrm, sideOutcome) =>
          let (checked, outcome) :=
            if sideOutcome != .ongoing then (finalCs, sideOutcome)
            else checkWinCondition (checkAllPlayersDead finalCs) (env.behaviorReg finalCs)
          runCardTasksCore env actionOwner stepIdx deferAutomatic vakuuAutoSelect n rest
            { r with
              combat := checked
              history := r.history ++ fHist
              attributions := r.attributions ++ fAttrs
              stream := fStrm
              outcome := outcome }

private def runCardTasks (env : EffectEnv) (actionOwner : PlayerId) (stepIdx : Nat)
    (deferAutomatic : Bool) (fuel : Nat) (tasks : List CardTask) (r : HeadlessCardResult) :
    HeadlessCardResult :=
  runCardTasksCore env actionOwner stepIdx deferAutomatic false fuel tasks r

/-- Resume only the suspended tail, in the original action's resume slot. -/
def resumeCardPlay (env : EffectEnv) (cs : CombatState) (p : PendingCardChoice)
    (stepIdx : Nat) (stream : ChoiceStream) (sync : PlayerChoiceSynchronizer)
    (deferAutomatic : Bool := false) : Except String HeadlessCardResult := do
  let (ids, rest) ← p.selection cs stream
  let (work, next) := applyChoiceTask env p.actionOwner p.chooser p.action ids (p.resumeTasks ids)
    { combat := cs, accepted := true, stream := rest, sync }
  pure (runCardTasks env p.actionOwner stepIdx deferAutomatic p.fuel work next)

/-- Begin paying and resolving a play. A pending choice leaves the same card in Play.
    Native queue callers defer even automatic choices to the recorded resume slot. -/
def execPlayCardHeadless (env : EffectEnv) (cs : CombatState) (pid : PlayerId)
    (cid : CardInstanceId) (targetId : Option CreatureId) (stepIdx : Nat := 0)
    (choiceStream : ChoiceStream := []) (sync : PlayerChoiceSynchronizer := {})
    (deferAutomatic : Bool := false) : HeadlessCardResult :=
  let rejected : HeadlessCardResult := { combat := cs, stream := choiceStream, sync := sync }
  let reg := env.behaviorReg cs
  match cs.findPlayer pid with
  | none => rejected
  | some player =>
      match player.combatState with
      | none => rejected
      | some pcs =>
          match pcs.piles.hand.find? (·.instanceId == cid) with
          | none => rejected
          | some card =>
              if cardSeriesNeedsHistory cs card || (!cs.historyComplete && Mechanics.melodyCostNeedsHistory card) then
                { rejected with error := some s!"missing combat history for card: {card.modelId.entry}" }
              else
                let (ok, _) := Sts2Model.Command.canPlay cs reg pid card .none []
                if !ok || ((reg card.modelId).cardTargetType cs card == .anyAlly &&
                    (livingAllyPlayer cs pid targetId).isNone) then rejected
                else match resolveCardPlaySpec env cs pid card with
                | .error e => { rejected with error := some e }
                | .ok spec =>
                  let (csSpent, eSpent, sSpent) := spendResources cs reg pid card
                  let play : CardPlay :=
                    { cardId := cid, playerId := pid, targetId, energySpent := eSpent, starsSpent := sSpent }
                  let (prepared, play, source) := enterCardPlay env csSpent player card play (·.capturePayments eSpent sSpent)
                  let preHist : List CombatHistoryEntryEx :=
                    (if eSpent > 0 then [.energySpent cs.roundNumber cs.currentSide pid eSpent] else []) ++
                    (if sSpent > 0 then [.starsModified cs.roundNumber cs.currentSide pid (-(sSpent : Int))] else [])
                  runCardTasks env pid stepIdx deferAutomatic cardWorkLimit [.startSegment play source (some spec)]
                    { combat := prepared, accepted := true, history := preHist, stream := choiceStream, sync := sync }

/-- Execute using a potion at `slotIdx`, supporting resumable `awaitChoice` and nested `autoPlay`. -/
def execUsePotionResumable (env : EffectEnv) (cs : CombatState) (pid : PlayerId)
    (slotIdx : Nat) (targetId : Option CreatureId) (stepIdx : Nat := 0)
    (choiceStream : ChoiceStream := []) (sync : PlayerChoiceSynchronizer := {})
    (deferAutomatic : Bool := false) : HeadlessCardResult :=
  let rejected : HeadlessCardResult := { combat := cs, stream := choiceStream, sync := sync }
  match cs.findPlayer pid with
  | none => rejected
  | some player =>
      if !cs.isInProgress then rejected
      else
        let resolved := do
          let pot ← player.potions[slotIdx]?.join
          let prog ← env.potionEffect pot.modelId
          if prog.usage == PotionUsage.automatic then none
          else
            let target ← resolvePotionTarget cs player.creatureId prog.targetType targetId
            pure (pot, prog, target)
        match resolved with
        | some (pot, prog, target) =>
            let csConsumed := cs.updatePlayer pid fun p =>
              { p with potions := p.potions.zipIdx.map fun (opt, idx) => if idx == slotIdx then none else opt }
            let beforeRefs := snapshotRunListeners { players := csConsumed.players } (some csConsumed)
            let csBefore := beforeRefs.foldl (fun state ref =>
              if containsRunDeckListener state ref || containsListener state ref then
                let reg := env.behaviorReg state
                let effects := (reg ref.modelId).beforePotionUsed
                  (resolveListenerCtx state ref) state pid pot target
                executeHookEffects state reg effects
              else state) csConsumed
            let recipient := match prog.targetType with
              | .anyPlayer | .anyAlly | .self =>
                  target.bind (csBefore.findCreature ·) |>.bind (·.playerId)
              | _ => some pid
            let applier := if prog.powerFromTarget then target else none
            let ctx := env.toEffectCtx recipient player.creatureId target none none applier stepIdx (some pid)
            runCardTasks env pid stepIdx deferAutomatic cardWorkLimit
              [.runPotionEffect pid pot target ctx prog.effect]
              { combat := csBefore, accepted := true, stream := choiceStream, sync := sync }
        | none => rejected

/-- Execute using a potion at `slotIdx` headlessly (synchronous wrapper over `execUsePotionResumable`). -/
def execUsePotionHeadless (env : EffectEnv) (cs : CombatState) (pid : PlayerId)
    (slotIdx : Nat) (targetId : Option CreatureId) (stepIdx : Nat := 0)
    (choiceStream : ChoiceStream := []) :
    CombatState × Bool × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream × CombatOutcome :=
  let r := execUsePotionResumable env cs pid slotIdx targetId stepIdx choiceStream
  (r.combat, r.accepted && r.error.isNone, r.history, r.attributions, r.stream, r.outcome)

def runAutoPhaseAction (env : EffectEnv) (cs : CombatState) (stepIdx : Nat) (stream : ChoiceStream)
    (act : AutoPhaseAction) :
    Except String (CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream) := do
  let runBatch (s : CombatState) (strm : ChoiceStream) (cards : List CardInstance) :
      Except String (CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream) := do
    if cards.isEmpty then return (s, [], [], strm)
    let res := runCardTasks env (cards.head!.ownerId) stepIdx false cardWorkLimit
      [.autoPlay cards .default false none false] { combat := s, accepted := true, stream := strm }
    if let some err := res.error then throw err
    if let some _ := res.pending then throw "unexpected pending choice in auto phase"
    return (res.combat, res.history, res.attributions, res.stream)
  match act with
  | .autoPlayCard pid cid =>
      let card? := ((cs.findPlayer pid).bind (·.combatState)).bind (·.piles.findCard cid)
      match card? with
      | none => return (cs, [], [], stream)
      | some card => runBatch cs stream [card]
  | .autoPlayDrawTop pid count =>
      let reg := env.behaviorReg cs
      if count == 0 || !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then
        return (cs, [], [], stream)
      let (reserved, cards) ← reserveDrawTopForAutoPlay cs reg pid count none
      runBatch reserved stream cards
  | .autoPlayRandomHandAttack pid count =>
      let mut s := cs
      let mut hist : List CombatHistoryEntryEx := []
      let mut attrs : List DamageAttribution := []
      let mut strm := stream
      for _ in [:count] do
        let reg := env.behaviorReg s
        if s.isInProgress && !s.isEnding && !isCombatEnding s reg then
          if let some player := s.findPlayer pid then
            if (s.findCreature player.creatureId).any Creature.isAlive then
              let hand := (player.combatState.map (·.piles.hand)).getD []
              let candidates := hand.filter fun c => c.cardType == .attack && !c.hasKeyword .unplayable
              let (nextS, picked?) ← sampleCombatCard s candidates
              s := nextS
              if let some card := picked? then
                let (s1, h1, a1, strm1) ← runBatch s strm [card]
                s := s1; hist := hist ++ h1; attrs := attrs ++ a1; strm := strm1
      return (s, hist, attrs, strm)
  | .autoPlayLowestCostHand pid count =>
      let mut s := cs
      let mut hist : List CombatHistoryEntryEx := []
      let mut attrs : List DamageAttribution := []
      let mut strm := stream
      for _ in [:count] do
        let reg := env.behaviorReg s
        if s.isInProgress && !s.isEnding && !isCombatEnding s reg then
          if let some player := s.findPlayer pid then
            if (s.findCreature player.creatureId).any Creature.isAlive then
              let hand := (player.combatState.map (·.piles.hand)).getD []
              let playable := hand.filter fun c => !c.hasKeyword .unplayable
              let costKey (c : CardInstance) : Int :=
                if c.energyCost.costsX then 999999999 else c.energyCost.getResolved c.isCanonical
              let minCost? := playable.foldl (fun best c =>
                let k := costKey c
                some (best.elim k (min · k))) none
              let candidates := match minCost? with
                | none => []
                | some minK => playable.filter fun c => costKey c == minK
              let (nextS, picked?) ← sampleCombatCard s candidates
              s := nextS
              if let some card := picked? then
                let (s1, h1, a1, strm1) ← runBatch s strm [card]
                s := s1; hist := hist ++ h1; attrs := attrs ++ a1; strm := strm1
      return (s, hist, attrs, strm)
  | .autoPlayLastTurnAttackDupe pid =>
      let some player := cs.findPlayer pid | return (cs, [], [], stream)
      let some pcs := player.combatState | return (cs, [], [], stream)
      if pcs.turnNumber == 1 then return (cs, [], [], stream)
      let lastMatch : Option (CardInstanceId × Option CardInstance) := cs.history.foldl (fun acc entry =>
        match entry with
        | .cardPlayFinished stamp play _ kind _ =>
            if play.playerId == pid &&
                stamp.happenedLastPlayerTurn pid pcs.turnNumber &&
                kind == .attack &&
                !play.cardSnapshot.any (·.isDupe) then
              some (play.cardId, play.cardSnapshot)
            else acc
        | _ => acc) none
      match lastMatch with
      | none => return (cs, [], [], stream)
      | some (cid, snap?) =>
          let template? := (pcs.piles.findCard cid).orElse fun _ =>
            snap?.map fun c => c.endOfTurnCleanup.afterCardPlayedCleanup
          match template? with
          | none => return (cs, [], [], stream)
          | some template =>
              let (dupe, allocated) := allocCombatCardDupe cs template pid
              let withDupe := allocated.updatePlayer pid fun p =>
                { p with combatState := p.combatState.map fun st =>
                    { st with piles.play := st.piles.play ++ [dupe] } }
              runBatch withDupe stream [dupe]
  | .autoPlayWhisperingEarring pid maxCards =>
      let startTurn := ((cs.findPlayer pid).bind (·.combatState)).elim 0 (·.turnNumber)
      let mut s := cs
      let mut hist : List CombatHistoryEntryEx := []
      let mut attrs : List DamageAttribution := []
      let mut strm := stream
      for _ in [:maxCards] do
        let reg := env.behaviorReg s
        if !s.isInProgress || s.isEnding || isCombatEnding s reg then break
        if s.turnReady.any (fun r => r.playerId == pid && r.readyToEnd) then break
        let some player := s.findPlayer pid | break
        let some owner := s.findCreature player.creatureId | break
        if owner.isDead then break
        let some pcs := player.combatState | break
        if pcs.turnNumber != startTurn then break
        let some card := pcs.piles.hand.find? (fun c => (Sts2Model.Command.canPlay s reg pid c .none []).1)
          | break
        let (target?, sTarget) := match (reg card.modelId).cardTargetType s card with
          | .anyEnemy => (s.hittableEnemies.head?.map Creature.id, s)
          | .anyAlly =>
              let allies := s.allies.filter fun (c : Creature) => c.isAlive && c.isPlayer && c.id != owner.id
              let (picked, nextRng) := s.rng.nextItem allies
              (picked.map Creature.id, { s with rng := nextRng })
          | .anyPlayer => (some owner.id, s)
          | _ => (none, s)
        let (csSpent, eSpent, sSpent) := spendResources sTarget reg pid card
        let preHist : List CombatHistoryEntryEx :=
          (if eSpent > 0 then [CombatHistoryEntryEx.energySpent sTarget.roundNumber sTarget.currentSide pid eSpent] else []) ++
          (if sSpent > 0 then [CombatHistoryEntryEx.starsModified sTarget.roundNumber sTarget.currentSide pid (-(sSpent : Int))] else [])
        let csCaptured := modifyCardInPiles csSpent pid card.instanceId (·.capturePayments eSpent sSpent)
        let cardCaptured := ((csCaptured.findPlayer pid).bind (·.combatState)).bind
          (·.piles.findCard card.instanceId) |>.getD (card.capturePayments eSpent sSpent)
        let res := runCardTasksCore env pid stepIdx false true cardWorkLimit
          [.autoPlay [cardCaptured] .default false target? false true]
          { combat := csCaptured, accepted := true, history := preHist, stream := strm }
        if let some err := res.error then throw err
        if let some _ := res.pending then throw "unexpected pending choice in Whispering Earring auto phase"
        s := res.combat; hist := hist ++ res.history; attrs := attrs ++ res.attributions; strm := res.stream
      return (s, hist, attrs, strm)

private def runAutoPhasePass (env : EffectEnv) (cs : CombatState) (pid : PlayerId)
    (stepIdx : Nat) (stream : ChoiceStream)
    (hook : HookBehavior → ListenerCtx → CombatState → Player → List AutoPhaseAction) :
    Except String (CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream) := do
  let mut s := cs
  let mut hist : List CombatHistoryEntryEx := []
  let mut attrs : List DamageAttribution := []
  let mut strm := stream
  for ref in snapshotCombatListeners cs do
    if containsListener s ref then
      let reg := env.behaviorReg s
      if !s.isInProgress || s.isEnding || isCombatEnding s reg then
        pure ()
      else if let some player := s.findPlayer pid then
        let actions := hook (reg ref.modelId) (resolveListenerCtx s ref) s player
        for act in actions do
          let (s1, h1, a1, strm1) ← runAutoPhaseAction env s stepIdx strm act
          s := s1; hist := hist ++ h1; attrs := attrs ++ a1; strm := strm1
  return (s, hist, attrs, strm)

def runAutoPrePlayPhase (env : EffectEnv) (cs : CombatState) (pid : PlayerId)
    (stepIdx : Nat := 0) (stream : ChoiceStream := []) :
    Except String (CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream) := do
  let reg := env.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then
    return (cs, [], [], stream)
  let s0 := setPlayerPhase cs pid .autoPrePlay
  let (s1, h1, a1, strm1) ← runAutoPhasePass env s0 pid stepIdx stream HookBehavior.afterAutoPrePlayEarly
  let (s2, h2, a2, strm2) ← runAutoPhasePass env s1 pid stepIdx strm1 HookBehavior.afterAutoPrePlay
  let (s3, h3, a3, strm3) ← runAutoPhasePass env s2 pid stepIdx strm2 HookBehavior.afterAutoPrePlayLate
  let s4 := if s3.isInProgress then setPlayerPhase s3 pid .play else s3
  let s5 := if s4.isInProgress then checkForEmptyHand s4 (env.behaviorReg s4) pid else s4
  return (s5, h1 ++ h2 ++ h3, a1 ++ a2 ++ a3, strm3)

def runAutoPostPlayPhase (env : EffectEnv) (cs : CombatState)
    (stepIdx : Nat := 0) (stream : ChoiceStream := []) :
    Except String (CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream) := do
  let mut s := cs
  let mut hist : List CombatHistoryEntryEx := []
  let mut attrs : List DamageAttribution := []
  let mut strm := stream
  for p in cs.players do
    let reg := env.behaviorReg s
    if s.isInProgress && !s.isEnding && !isCombatEnding s reg &&
        (s.findCreature p.creatureId).any Creature.isAlive then
      let s0 := setPlayerPhase s p.playerId .autoPostPlay
      let (s1, h1, a1, strm1) ← runAutoPhasePass env s0 p.playerId stepIdx strm HookBehavior.afterAutoPostPlay
      let s2 := if s1.isInProgress then setPlayerPhase s1 p.playerId .«end» else s1
      s := s2; hist := hist ++ h1; attrs := attrs ++ a1; strm := strm1
  return (s, hist, attrs, strm)

private def rollEnemyMove (cs : CombatState) (enemy : Creature) (bp : MonsterBlueprint)
    (mi : MonsterInfo) : Except String (StateId × MonsterStateMachine × Rng) := do
  let baseSm := bp.stateMachine
  let runtimeSm :=
    { baseSm with
      currentStateId := if mi.currentMoveId == "" then baseSm.initialStateId else mi.currentMoveId
      performedFirstMove := !mi.stateLog.isEmpty
      stateLog := mi.stateLog }
  let rng := cs.monsterAiRng.getD cs.rng
  if mi.nextMoveId != "" then return (mi.nextMoveId, runtimeSm, rng)
  let some rolled := MonsterStateMachine.rollMoveFuel 16 runtimeSm cs enemy rng
    | throw s!"missing or invalid monster move state: {bp.modelId.entry}"
  if bp.preRollMoves && cs.monsterAiRng.isNone && rolled.2.2.counter != rng.counter then
    throw "missing MonsterAi stream"
  return rolled

/-- Publish moves in enemy order so a later roll can inspect earlier teammates' intents. -/
def prepareEnemyIntents (env : EffectEnv) (cs : CombatState) : Except String CombatState :=
  cs.enemies.foldlM (fun state initial => do
    let some enemy := state.findCreature initial.id | return state
    let some mi := enemy.monster | return state
    let some bp := env.monsterBlueprint mi.modelId | return state
    if !bp.preRollMoves || !enemy.isAlive || mi.spawnedThisTurn || mi.nextMoveId != "" then
      return state
    let (moveId, sm, rng) ← rollEnemyMove state enemy bp mi
    let some move := bp.moveEffects moveId | throw s!"unmodeled monster move: {mi.modelId.entry}/{moveId}"
    let log := if sm.stateLog.isEmpty then [moveId] else sm.stateLog
    let planned :=
      { mi with nextMoveId := moveId, stateLog := log, intendsToAttack := move.isAttackIntent }
    let rolled := { state with monsterAiRng := state.monsterAiRng.map (fun _ => rng) }
    return rolled.updateCreature enemy.id fun c =>
      { c with monster := some planned }) cs

/-- `CombatManager.cs:799,899–945`: one setup per player, then the shared
    side lifecycle. A suspended choice captures the remaining players too. -/
private def setupTurns (env : EffectEnv) (cs : CombatState) (players : List PlayerId)
    (baseDraw stepIdx : Nat) (choiceStream : ChoiceStream) (sync : PlayerChoiceSynchronizer)
    (deferAutomatic finishLifecycle : Bool) : Except String HeadlessCardResult := do
  let pid :: _ := players |
    let (checked, outcome) := checkWinCondition (checkAllPlayersDead cs) (env.behaviorReg cs)
    return { combat := checked, accepted := true, stream := choiceStream, sync, outcome }
  let finalize : CombatState → ChoiceStream →
      Except String (CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream × CombatOutcome) :=
    if !finishLifecycle then fun s strm => pure (s, [], [], strm, .ongoing)
    else fun s strm => do
      let activeCreatures := players.filterMap fun id => (s.findPlayer id).map (·.creatureId)
      let (started, outcome) := runSideTurnStartLifecycle s (env.behaviorReg s) .player [] (some activeCreatures)
      if let some msg := started.deathEffectError then throw msg
      if outcome != .ongoing || !started.isInProgress then return (started, [], [], strm, outcome)
      let (ready, history, attrs, stream) ← started.players.foldlM
        (fun (acc, hAcc, aAcc, s0) p => do
          if players.contains p.playerId && acc.isInProgress && (acc.findCreature p.creatureId).any Creature.isAlive then
            let (s1, h1, a1, s2) ← runAutoPrePlayPhase env acc p.playerId stepIdx s0
            return (s1, hAcc ++ h1, aAcc ++ a1, s2)
          else return (acc, hAcc, aAcc, s0))
        (started, [], [], strm)
      return (ready, history, attrs, stream, .ongoing)
  let tasks := players.foldr (fun p rest => CardTask.startTurn p baseDraw :: rest)
    [CardTask.finishTurnSetup finalize]
  let res := runCardTasks env pid stepIdx deferAutomatic cardWorkLimit tasks
    { combat := cs, accepted := true, stream := choiceStream, sync }
  if let some err := res.error then throw err
  return res

/-- End the round and run enemy AI, retaining the next turn's choice continuation. -/
def execEnemyTurnResumable (env : EffectEnv) (cs : CombatState) (stepIdx : Nat := 0)
    (choiceStream : ChoiceStream := []) (sync : PlayerChoiceSynchronizer := {})
    (deferPlayerSetup : Bool := false) :
    Except String HeadlessCardResult := do
  let result := fun combat history attributions stream outcome =>
    ({ combat, accepted := true, history, attributions, stream, sync, outcome } : HeadlessCardResult)
  if !cs.isInProgress then return result cs [] [] choiceStream .ongoing
  else
    let cs ← prepareEnemyIntents env cs
    let (csPost, postHist, postAttrs, postStream) ←
      if cs.currentSide == .player then runAutoPostPlayPhase env cs stepIdx choiceStream
      else pure (cs, [], [], choiceStream)
    if let some msg := csPost.deathEffectError then throw msg
    let (csPostChecked, postOutcome) := checkWinCondition (checkAllPlayersDead csPost) (env.behaviorReg csPost)
    if !csPostChecked.isInProgress then
      return result csPostChecked postHist postAttrs postStream postOutcome
    let reg := env.behaviorReg csPostChecked
    let (csSide, outcome) ← runSideTurnEndLifecycle csPostChecked reg .player []
    if let some msg := csSide.deathEffectError then throw msg
    if !csSide.isInProgress then
      return result csSide postHist postAttrs postStream outcome
    else if csSide.currentSide == .player then
      let extraPids := csSide.players.filterMap fun p =>
        let oldTurn := ((csPostChecked.findPlayer p.playerId).bind (·.combatState)).elim 0 (·.turnNumber)
        let newTurn := p.combatState.elim 0 (·.turnNumber)
        if newTurn > oldTurn then some p.playerId else none
      let activePids := if extraPids.isEmpty then csSide.players.map (·.playerId) else extraPids
      let csExtraMarked := csSide.players.foldl (fun acc p =>
        if activePids.contains p.playerId then acc else setReadyToEndTurn acc p.playerId false) csSide
      if deferPlayerSetup then return result csExtraMarked postHist postAttrs postStream .ongoing
      let next ← setupTurns env csExtraMarked activePids 5 stepIdx postStream sync false true
      return { next with history := postHist ++ next.history, attributions := postAttrs ++ next.attributions }
    else if csSide.currentSide != .enemy then
      return result csSide postHist postAttrs postStream outcome
    else
        let (csEnemyStart, outcome) := runSideTurnStartLifecycle csSide (env.behaviorReg csSide) .enemy []
        if let some msg := csEnemyStart.deathEffectError then throw msg
        if !csEnemyStart.isInProgress then return result csEnemyStart postHist postAttrs postStream outcome
        else
          let canActDead (cs : CombatState) (c : Creature) : Bool :=
            c.monster.any fun m =>
              m.nextMoveId == "REVIVE_MOVE" ||
              (!shouldCreatureBeRemovedFromCombatAfterDeath cs (env.behaviorReg cs) c [] &&
                (m.nextMoveId == "DEAD_MOVE" || m.currentMoveId == "DEAD_MOVE" ||
                  (env.monsterBlueprint m.modelId).any fun bp =>
                    (bp.stateMachine.nodes m.nextMoveId).any fun node =>
                      match node.kind with
                      | .move _ _ mandatory => mandatory
                      | _ => false))
          let livingEnemyIds := (csEnemyStart.enemies.filter fun c =>
            (c.isAlive || canActDead csEnemyStart c) && !c.monster.any (·.spawnedThisTurn)).map (·.id)
          let (csAfterMonsters, mHist, mAttrs, stream', moveOutcome) ←
            livingEnemyIds.foldlM (fun acc@(s, hAcc, aAcc, strm, _) eid => do
              if !s.isInProgress then return acc
              else
                match s.findCreature eid with
                | none => return acc
                | some enemy =>
                    let revivingMove := enemy.monster.any (·.nextMoveId == "REVIVE_MOVE")
                    if (enemy.isDead && !canActDead s enemy) || enemy.monster.any (·.spawnedThisTurn) then return acc
                    else if revivingMove then
                      let modelId := (enemy.monster.map (·.modelId)).getD enemy.modelId
                      let mi := enemy.monster.getD { modelId := modelId }
                      let baseInit := (env.monsterBlueprint modelId).elim mi.currentMoveId (·.stateMachine.initialStateId)
                      let cleared := s.updateCreature eid fun c =>
                        { c with
                          powers := c.powers.map fun p =>
                            { p with internalData := p.internalData.erase InternalKey.illusionReviving }
                          monster := c.monster.map fun m =>
                            { m with
                              currentMoveId := "REVIVE_MOVE"
                              nextMoveId := mi.stunFollowUp.getD baseInit
                              stunFollowUp := none
                              stunMoveId := none
                              intendsToAttack := false } }
                      let healed := healWithHooks cleared (env.behaviorReg cleared) eid
                        (Dec.ofNat (enemy.maxHp - enemy.currentHp)) []
                      let targets := healed.allCreatures.filterMap fun c => if c.isPlayer then some c.id else none
                      let moveEntry := CombatHistoryEntryEx.monsterPerformedMove
                        healed.roundNumber .enemy eid modelId "REVIVE_MOVE" targets
                      let (checked, outcome) :=
                        checkWinCondition (checkAllPlayersDead healed) (env.behaviorReg healed)
                      return (checked, hAcc ++ [moveEntry], aAcc, strm, outcome)
                    else
                      let modelId := (enemy.monster.map (·.modelId)).getD enemy.modelId
                      match env.monsterBlueprint modelId with
                      | none => return acc
                      | some bp =>
                          let baseSm := bp.stateMachine
                          let mi := enemy.monster.getD { modelId := modelId }
                          let pastLog := mi.stateLog
                          let (moveId, sm', rng') ← rollEnemyMove s enemy bp mi
                          let stunned := moveId == "STUNNED"
                          let nextLog := if stunned || (bp.preRollMoves && mi.nextMoveId != "" &&
                              pastLog.getLast? == some moveId) then pastLog
                            else if sm'.stateLog.length == pastLog.length then pastLog ++ [moveId] else sm'.stateLog
                          let withRng := if s.monsterAiRng.isSome then { s with monsterAiRng := some rng' }
                                         else { s with rng := rng' }
                          let sRng := withRng.updateCreature eid fun c =>
                            let mi' : MonsterInfo :=
                              { (c.monster.getD { modelId := modelId }) with
                                currentMoveId := moveId
                              , nextMoveId := if stunned then mi.stunFollowUp.getD baseSm.initialStateId else ""
                              , stunFollowUp := none
                              , stunMoveId := none
                              , intendsToAttack := false
                              , stateLog := nextLog }
                            { c with monster := some mi' }
                          let defaultPlayerCid :=
                            (sRng.allies.find? (fun c => c.isAlive && c.isPlayer)).map (·.id)
                          let moveOpt := if stunned then mi.stunMoveId.bind bp.moveEffects else bp.moveEffects moveId
                          if sRng.shuffleRng.isNone && moveOpt.any (·.requiresShuffleRng) then
                            throw "missing Shuffle stream for enemy card placements"
                          let moveEff : EffectM Unit := moveOpt.elim (pure ()) (·.effect)
                          let moved ← EffectM.runSync (env.toEffectCtx none eid defaultPlayerCid (stepIdx := stepIdx))
                            { combat := sRng, stream := strm } moveEff
                          let sMoved := moved.combat
                          if let some msg := sMoved.deathEffectError then throw msg
                          let targets := sRng.allCreatures.filterMap fun c => if c.isPlayer then some c.id else none
                          let moveEntry := CombatHistoryEntryEx.monsterPerformedMove
                            sRng.roundNumber .enemy eid modelId moveId targets
                          let (checked, outcome) :=
                            checkWinCondition (checkAllPlayersDead sMoved) (env.behaviorReg sMoved)
                          return (checked, hAcc ++ [moveEntry] ++ moved.history,
                            aAcc ++ moved.attributions, moved.stream, outcome))
            (csEnemyStart, postHist, postAttrs, postStream, .ongoing)
          let (csChecked, outcome) := if moveOutcome != .ongoing then (csAfterMonsters, moveOutcome)
            else checkWinCondition (checkAllPlayersDead csAfterMonsters) (env.behaviorReg csAfterMonsters)
          if outcome != .ongoing || !csChecked.isInProgress then
            return result csChecked mHist mAttrs stream' outcome
          else
            let (csEnemyEnd, outcome) ← runSideTurnEndLifecycle csChecked (env.behaviorReg csChecked) .enemy []
            if let some msg := csEnemyEnd.deathEffectError then throw msg
            if !csEnemyEnd.isInProgress then
              return result csEnemyEnd mHist mAttrs stream' outcome
            else
              let csNextRound ← prepareEnemyIntents env (endEnemyTurn csEnemyEnd (env.behaviorReg csEnemyEnd) [])
              if deferPlayerSetup then return result csNextRound mHist mAttrs stream' .ongoing
              let next ← setupTurns env csNextRound (csNextRound.players.map (·.playerId)) 5 stepIdx stream' sync false true
              return { next with history := mHist ++ next.history, attributions := mAttrs ++ next.attributions }

/-- A synchronous round requires every nonautomatic turn choice in the supplied stream. -/
def execEnemyTurnHeadless (env : EffectEnv) (cs : CombatState) (stepIdx : Nat := 0)
    (choiceStream : ChoiceStream := []) :
    Except String (CombatState × List CombatHistoryEntryEx × List DamageAttribution × ChoiceStream × CombatOutcome) := do
  let r ← execEnemyTurnResumable env cs stepIdx choiceStream
  if let some p := r.pending then throw s!"missing card choice for player {p.chooser}, choice {p.choiceId}"
  return (r.combat, r.history, r.attributions, r.stream, r.outcome)

/-- Resumable player-turn setup supporting choices both before and after drawing. -/
def setupPlayerTurnResumable (env : EffectEnv) (cs : CombatState) (pid : PlayerId)
    (baseDraw : Nat := 5) (stepIdx : Nat := 0) (choiceStream : ChoiceStream := [])
    (sync : PlayerChoiceSynchronizer := {}) (deferAutomatic : Bool := false)
    (finishOpeningLifecycle : Bool := false) : Except String HeadlessCardResult :=
  setupTurns env cs [pid] baseDraw stepIdx choiceStream sync deferAutomatic finishOpeningLifecycle

/-- Stop before per-player setup so independent queues can reach their
    first pause in seat order (CombatManager.cs:793–805). -/
def prepareCombatOpening (env : EffectEnv) (cs : CombatState) (rs : RunState)
    (afterCreatureAdded : CombatState → CombatState) : Except String CombatState := do
  let roomType :=
    if rs.currentRoom == .monster || rs.currentRoom == .elite || rs.currentRoom == .boss then rs.currentRoom
    else cs.roomType
  let cs := { cs with
    roomType := roomType
    isDread := cs.isDread || rs.isDread
    combatEnergyCostsRng := some (cs.combatEnergyCostsRng.getD rs.rngSet.combatEnergyCosts)
    combatCardSelectionRng := some (cs.combatCardSelectionRng.getD rs.rngSet.combatCardSelection)
    combatCardGenerationRng := some (cs.combatCardGenerationRng.getD rs.rngSet.combatCardGeneration) }
  let opening := runCombatOpeningHooks cs rs env.behaviorReg afterCreatureAdded
  if let some msg := opening.deathEffectError then throw msg
  prepareEnemyIntents env (prepareSideTurn opening (env.behaviorReg opening) .player)

/-- Resumable combat entry, including turn setup for each player and auto-pre-play. -/
def beginCombatResumable (env : EffectEnv) (cs : CombatState) (rs : RunState)
    (afterCreatureAdded : CombatState → CombatState := id)
    (choiceStream : ChoiceStream := []) (sync : PlayerChoiceSynchronizer := {}) :
    Except String HeadlessCardResult := do
  let start ← prepareCombatOpening env cs rs afterCreatureAdded
  setupTurns env start (start.players.map (·.playerId)) 5 0 choiceStream sync false true

end Sts2Model.Combat
