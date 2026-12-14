/-
  Card pile movement, drawing, shuffling, resource spending, CanPlay validation,
  deck-to-combat cloning, and card play resolution.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Commands/CardCmd.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Commands/CardPileCmd.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models/CardModel.cs` (`CanPlay`, `SpendResources`, `OnPlayWrapper`)
-/
import Sts2Model.Core.Rng
import Sts2Model.Model.State
import Sts2Model.Hook.Pipeline
import Sts2Model.Command.HookEffects
import Sts2Model.Command.PowerCmd

namespace Sts2Model.Command

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def insertNewCombatCard (cs : CombatState) (reg : BehaviorRegistry)
    (card : CardInstance) (pile : PileType) (pos : CardPilePosition)
    (modSubscribers : List (ModId × ModelId)) : Option CombatState := Id.run do
  if cs.isEnding || isCombatEnding cs reg modSubscribers then return none
  let some player := cs.findPlayer card.ownerId | return none
  let some pcs := player.combatState | return none
  if !(cs.findCreature player.creatureId).any Creature.isAlive then return none
  let dest := if pile == .hand && pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then .discard else pile
  let cards := pcs.piles.getPile dest
  let (s, inserted) :=
    if pos == .random then
      let (index, nextRng) := (cs.shuffleRng.getD cs.rng).nextInt (cards.length + 1)
      let s := if cs.shuffleRng.isSome then { cs with shuffleRng := some nextRng }
               else { cs with rng := nextRng }
      (s, cards.insertIdx index card)
    else (cs, insertIntoPileList pos card cards)
  return some (s.updatePlayer card.ownerId fun p =>
    { p with combatState := some { pcs with piles := pcs.piles.setPile dest inserted } })

/-- Copy a mutable combat card before the source's post-play cleanup.
    `CardModel.CreateClone` clears `DeckVersion` and `ExhaustOnNextPlay`. -/
def allocCombatCardClone (cs : CombatState) (card : CardInstance)
    (cost : Option Int := none) : CardInstance × CombatState :=
  let (instanceId, state) := cs.allocInstanceId
  let energyCost := cost.elim card.energyCost fun c => card.energyCost.setThisCombat c
  ({ card with instanceId, deckVersionId := none, energyCost, exhaustOnNextPlay := false }, state)

/-- `CardModel.CreateDupe`: clone for `newOwner`, mark as dupe, and strip `Exhaust`. -/
def allocCombatCardDupe (cs : CombatState) (card : CardInstance)
    (newOwner : PlayerId) : CardInstance × CombatState :=
  let (clone, allocated) := allocCombatCardClone cs card
  let dupe := ({ clone with ownerId := newOwner, isDupe := true }).removeKeyword .exhaust
  (dupe, allocated)

private def dispatchCardEnteredCombat (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (card : CardInstance) (subs : List (ModId × ModelId)) (isClone : Bool := false) : CombatState :=
  runSnapshotHooks (snapshotCombatListeners cs subs) cs fun current ref =>
    let current := if isClone then current else swordSageCardEntered current ref card
    let reg := behaviorReg current
    executeHookEffects current reg
      ((reg ref.modelId).afterCardEnteredCombat (resolveListenerCtx current ref) current card isClone)
      subs

/-- Record an allocated combat card before trying to insert it, then snapshot the generation listeners.
    The caller checks `IsInProgress` once before starting the batch, as in `CardPileCmd.AddGeneratedCardsToCombat`. -/
def finishGeneratedCardFuel : Nat → (CombatState → BehaviorRegistry) → CombatState →
    CardInstance → Option PlayerId → PileType → CardPilePosition →
    List (ModId × ModelId) → Bool → CombatState
  | genFuel, behaviorReg, cs, card, creator, pile, pos, modSubscribers, isClone =>
      let recorded := cs.recordHistory (.cardGenerated cs.roundNumber cs.currentSide card.modelId creator)
      let inserted := (insertNewCombatCard recorded (behaviorReg recorded) card pile pos modSubscribers).elim recorded fun s =>
        dispatchCardEnteredCombat behaviorReg s card modSubscribers isClone
      if !inserted.isInProgress || inserted.isEnding || isCombatEnding inserted (behaviorReg inserted) modSubscribers then inserted
      else runSnapshotHooks (snapshotCombatListeners inserted modSubscribers) inserted fun current ref =>
        let reg := behaviorReg current
        let ctx := resolveListenerCtx current ref
        let creatorP := creator.bind current.findPlayer
        let effects := (reg ref.modelId).afterCardGenerated ctx card creatorP
        let afterEff := executeHookEffects current reg effects modSubscribers
        match genFuel with
        | 0 => afterEff
        | k + 1 =>
            let steps := (reg ref.modelId).afterCardGeneratedPile (resolveListenerCtx afterEff ref) afterEff card
              (creator.bind afterEff.findPlayer)
            steps.foldl (fun st step =>
              match step with
              | .generateGuarded oid pid flagKey recipient entry gPile gPos count stepCreator =>
                  let flagged := st.patchPowerData oid pid [(flagKey, some (.bool true))]
                  let added := count.fold (fun _ _ acc =>
                    if !acc.isInProgress || acc.isEnding || isCombatEnding acc (behaviorReg acc) modSubscribers then acc
                    else match makeCardFromReg (behaviorReg acc) entry recipient acc.nextInstanceId with
                      | none => acc
                      | some c => finishGeneratedCardFuel k behaviorReg acc.allocInstanceId.2 c stepCreator gPile gPos modSubscribers false) flagged
                  added.patchPowerData oid pid [(flagKey, none)]) afterEff

def finishGeneratedCard (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (card : CardInstance) (creator : Option PlayerId) (pile : PileType)
    (pos : CardPilePosition) (modSubscribers : List (ModId × ModelId) := [])
    (isClone : Bool := false) : CombatState :=
  finishGeneratedCardFuel 4 behaviorReg cs card creator pile pos modSubscribers isClone

private def dispatchCardGenerated (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (card : CardInstance) (creator : Option PlayerId) (subs : List (ModId × ModelId)) : CombatState :=
  runSnapshotHooks (snapshotCombatListeners cs subs) cs fun current ref =>
    let reg := behaviorReg current
    let ctx := resolveListenerCtx current ref
    let effects := (reg ref.modelId).afterCardGenerated ctx card (creator.bind current.findPlayer)
    let afterEff := executeHookEffects current reg effects subs
    let steps := (reg ref.modelId).afterCardGeneratedPile (resolveListenerCtx afterEff ref) afterEff card
      (creator.bind afterEff.findPlayer)
    steps.foldl (fun st step =>
      match step with
      | .generateGuarded oid pid flagKey recipient entry gPile gPos count stepCreator =>
          let flagged := st.patchPowerData oid pid [(flagKey, some (.bool true))]
          let added := count.fold (fun _ _ acc =>
            if !acc.isInProgress || acc.isEnding || isCombatEnding acc (behaviorReg acc) subs then acc
            else match makeCardFromReg (behaviorReg acc) entry recipient acc.nextInstanceId with
              | none => acc
              | some c => finishGeneratedCardFuel 3 behaviorReg acc.allocInstanceId.2 c stepCreator gPile gPos subs false) flagged
          added.patchPowerData oid pid [(flagKey, none)]) afterEff

/-- Add an existing combat instance to the bottom of the hand or, when full, discard. -/
def moveExistingCardToHand (piles : PlayerPiles) (cid : CardInstanceId) : PlayerPiles × Option CardInstance :=
  moveCard piles cid (if piles.hand.length < PlayerPiles.maxCardsInHand then .hand else .discard)

/-- Remove a card from all combat piles (used for Power cards and dupes after play).
    Ref: `CardPileCmd.RemoveFromCombat`. -/
def removeCardFromCombat (piles : PlayerPiles) (cid : CardInstanceId) : PlayerPiles × Option CardInstance :=
  moveCard piles cid .none

/-- Recycle the discard pile. With a run shuffle stream, apply the modeled fields of
    `CardModel.CompareTo` before shuffling (`CardPileCmd.Shuffle` → `StableShuffle`).
    The v1 replay path retains its original unsorted contract. -/
def shuffleDiscardIntoDraw (piles : PlayerPiles) (rng : Rng) (stable : Bool := false) : PlayerPiles × Rng :=
  let cards := if stable then (piles.discard ++ piles.draw).mergeSort stableCombatCardOrder
               else piles.draw ++ piles.discard
  let (shuffled, rng') := Rng.unstableShuffle cards rng
  ({ piles with draw := shuffled, discard := [] }, rng')

/-- `PerfectFit.ModifyShuffleOrder` (`PerfectFit.cs:10–17`): on non-initial shuffles,
    each `PERFECT_FIT`-enchanted card present in the shuffled draw pile moves to index 0. -/
def applyPerfectFitShuffleOrder (cards : List CardInstance) : List CardInstance :=
  let isPerfectFit (c : CardInstance) : Bool :=
    c.enchantment.any (·.modelId == ModelId.mkEnchantment "PERFECT_FIT")
  let perfect := cards.filter isPerfectFit
  let rest := cards.filter (fun c => !isPerfectFit c)
  perfect.reverse ++ rest

/-- Unconditionally shuffle discard + draw into draw and dispatch `AfterShuffle`,
    returning any interactive Draw→Hand selection requests (e.g. `StratagemPower`).
    Ref: `CardPileCmd.Shuffle`. -/
def shufflePlayerDrawWithChoices (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState × List (PlayerId × Nat) := Id.run do
  let some player := cs.findPlayer pid | return (cs, [])
  let some pcs := player.combatState | return (cs, [])
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg modSubscribers then return (cs, [])
  let stable := cs.shuffleRng.isSome
  let (rawPiles, rng) := shuffleDiscardIntoDraw pcs.piles (cs.shuffleRng.getD cs.rng) stable
  let piles := { rawPiles with draw := applyPerfectFitShuffleOrder rawPiles.draw }
  let next := cs.updatePlayer pid fun p => { p with combatState := some { pcs with piles } }
  let shuffled := if stable then { next with shuffleRng := some rng } else { next with rng }
  let mut state := shuffled
  let mut choices : List (PlayerId × Nat) := []
  for ref in snapshotCombatListeners shuffled modSubscribers do
    if containsListener state ref then
      let effects := (reg ref.modelId).afterShuffle (resolveListenerCtx state ref) player
      for effect in effects do
        match effect with
        | .run hook => state := executeHookEffects state reg [hook] modSubscribers
        | .generateInDraw entry position =>
            if state.isInProgress then
              if let some card := makeCardFromReg reg entry pid state.nextInstanceId then
                state := finishGeneratedCard (fun _ => reg) state.allocInstanceId.2 card
                  (some pid) .draw position modSubscribers
        | .chooseDrawToHand targetPid count =>
            if count > 0 then choices := choices ++ [(targetPid, count)]
  return (state, choices)

/-- Unconditionally shuffle discard + draw into draw and dispatch `AfterShuffle`.
    Ref: `CardPileCmd.Shuffle`. -/
def shufflePlayerDraw (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  (shufflePlayerDrawWithChoices cs reg pid modSubscribers).1

/-- True iff any live combat listener has an interactive draw/shuffle hook (`Hellraiser`, `Stratagem`). -/
def hasInteractiveDrawOrShuffleHook (cs : CombatState) (reg : BehaviorRegistry)
    (modSubscribers : List (ModId × ModelId) := []) : Bool :=
  (snapshotCombatListeners cs modSubscribers).any fun ref =>
    let b := reg ref.modelId
    b.hasInteractiveDrawHook || b.hasInteractiveShuffleHook

/-- Recycle an empty draw pile, then resolve its listeners before the caller
    attempts to draw or reserve the next card. This is not the opening shuffle. -/
def shuffleIfDrawEmpty (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  match (cs.findPlayer pid).bind (·.combatState) with
  | none => cs
  | some pcs =>
      if !pcs.piles.draw.isEmpty || pcs.piles.discard.isEmpty then cs
      else shufflePlayerDraw cs reg pid modSubscribers

private def takeDrawTopToHand (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (pcs : PlayerCombatState) (modSubscribers : List (ModId × ModelId)) :
    CombatState × Option CardInstance :=
  let take := fun (state : CombatState) (playerState : PlayerCombatState) =>
    match playerState.piles.draw with
    | [] => (state, none)
    | top :: draw =>
        let next := state.updatePlayer pid fun p =>
          let piles := { playerState.piles with draw, hand := playerState.piles.hand ++ [top] }
          { p with combatState := some { playerState with piles } }
        (next, some top)
  if !pcs.piles.draw.isEmpty then take cs pcs
  else if pcs.piles.discard.isEmpty then (cs, none)
  else
    let shuffled := shuffleIfDrawEmpty cs reg pid modSubscribers
    if shuffled.isEnding || isCombatEnding shuffled reg modSubscribers then (shuffled, none)
    else match (shuffled.findPlayer pid).bind (·.combatState) with
      | some live =>
          if live.piles.hand.length ≥ PlayerPiles.maxCardsInHand then (shuffled, none)
          else take shuffled live
      | none => (shuffled, none)

/-- Upgrade a card using an explicit upgrade lookup, or reject an unmodeled upgrade. -/
def upgradeCardWith (lookup : CardUpgradeLookup) (card : CardInstance) : Except String CardInstance := do
  let error := s!"unmodeled card upgrade: {card.modelId.entry}"
  unless card.modelId.category == "CARD" do throw error
  let some (maxLevel, ops) := lookup card.modelId.entry | throw error
  if card.upgradeLevel ≥ maxLevel then return card
  let some ops := ops | throw error
  if card.hasStarCostX && ops.any (fun | .stars _ => true | _ => false) then throw error
  return card.applyUpgradeProgram ops

/-- Eligibility for a simulated upgrade picker. An unknown definition is not
    silently excluded: if selected, `upgradeCardWith` reports the unsupported rule. -/
def canOfferCardUpgradeWith (lookup : CardUpgradeLookup) (card : CardInstance) : Bool :=
  (lookup card.modelId.entry).all (fun (maxLevel, _) => card.upgradeLevel < maxLevel)

/-- `CardModel.DowngradeInternal` (`CardModel.cs:2336–2358`): resets canonical upgraded fields while
    preserving non-upgrade keywords and enchantments. -/
def downgradeCardWith (factory : CardFactory) (lookup : CardUpgradeLookup) (card : CardInstance) :
    Except String CardInstance := do
  if card.upgradeLevel == 0 then return card
  let some base := factory card.modelId.entry card.ownerId card.instanceId
    | throw s!"unknown card for downgrade: {card.modelId.entry}"
  let some (_, some ops) := lookup card.modelId.entry
    | throw s!"unmodeled card downgrade: {card.modelId.entry}"
  let upgraded := base.applyUpgradeProgram ops
  let localKeys := base.keywords.filter fun k => !upgraded.hasKeyword k || card.hasKeyword k
  let added := card.keywords.filter fun k => !upgraded.hasKeyword k && !base.hasKeyword k
  return { card with
    upgradeLevel := 0, baseDamage := base.baseDamage, baseBlock := base.baseBlock
    baseStarCost := base.baseStarCost, keywords := localKeys ++ added
    energyCost := { card.energyCost with baseCost := card.energyCost.canonical } }

/-- Upgrade the selected original instances in pile order, without moving them or writing to Deck. -/
def upgradeCombatPileCards (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (piles : List PileType) (select : CardInstance → Bool) :
    Except String CombatState := do
  if cs.isEnding || isCombatEnding cs reg then return cs
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return cs
  let upgraded ← piles.foldlM (fun (state : PlayerPiles) pile => do
    let cards ← (state.getPile pile).mapM fun c =>
      if select c then upgradeCardWith (upgradeSpecFromReg reg) c else pure c
    return state.setPile pile cards) pcs.piles
  return cs.updatePlayer pid fun p => { p with combatState := some { pcs with piles := upgraded } }

/-- `CardCmd.Upgrade` may run on the new instance either side of the transform callbacks. -/
inductive ReplacementUpgrade where
  | none
  | beforeTransform
  | afterTransform
  deriving Repr, DecidableEq

private def unsupportedReplacementHook (cs : CombatState) (owner : CreatureId)
    (card : CardInstance) : Option String :=
  cs.allCreatures.findSome? fun c => c.powers.findSome? fun power =>
    let entry := power.modelId.entry
    let triggers : Bool := match entry with
      | "HEX_POWER" | "RINGING_POWER" => c.id == owner
      | "TANGLED_POWER" => c.id == owner && card.cardType == .attack
      | "SOULBOUND_POWER" => card.modelId == ModelId.mkCard "SOUL" && power.applierId.all (· == owner)
      | _ => false
    if triggers then some entry else none

/-- The single-card combat overload of `CardCmd.Transform`: allocate a fresh instance,
    replace at the current index, record generation, then dispatch entry and generation callbacks. -/
def transformCombatCard (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState) (pid : PlayerId)
    (cid : CardInstanceId) (entry : String) (upgrade : ReplacementUpgrade) :
    Except String (CombatState × Option CardInstanceId) := do
  let (fresh, allocated) := cs.allocInstanceId
  let reg := behaviorReg allocated
  let some card := makeCardFromReg reg entry pid fresh
    | throw s!"unmodeled replacement card: {entry}"
  if allocated.isEnding || isCombatEnding allocated reg then return (allocated, none)
  let some player := allocated.findPlayer pid | throw s!"missing replacement owner: {pid}"
  let some pcs := player.combatState | throw s!"missing replacement owner's combat piles: {pid}"
  let location := ([PileType.hand, .draw, .discard, .exhaust, .play]).findSome? fun pile => do
    let cards := pcs.piles.getPile pile
    let idx ← cards.findFinIdx? (·.instanceId == cid)
    some (pile, cards, idx.val, cards[idx.val]'idx.isLt)
  let some (pile, cards, idx, old) := location | throw s!"card to transform has no combat pile: {cid}"
  unless old.ownerId == pid do throw s!"card to transform has a different owner: {cid}"
  if let some hook := unsupportedReplacementHook allocated player.creatureId card then
    throw s!"unmodeled combat replacement hook: {hook}"
  let card ← if upgrade == .beforeTransform then upgradeCardWith (upgradeSpecFromReg reg) card else pure card
  let piles := pcs.piles.setPile pile (cards.set idx card)
  let inserted := allocated.updatePlayer pid fun p => { p with combatState := some { pcs with piles } }
  let recorded := inserted.recordHistory (.cardGenerated inserted.roundNumber inserted.currentSide card.modelId (some pid))
  let entered := dispatchCardEnteredCombat behaviorReg recorded card []
  -- For these combat replacements the original pile-change and transform callbacks only affect UI.
  let notified := dispatchCardGenerated behaviorReg entered card (some pid) []
  if upgrade != .afterTransform then return (notified, some fresh)
  let places := ((notified.findPlayer pid).bind (·.combatState)).bind (·.piles.findPileOf fresh)
  match places with
  | none => throw s!"replacement card has no combat pile: {fresh}"
  | some actual =>
      let next ← upgradeCombatPileCards notified (behaviorReg notified) pid [actual] (·.instanceId == fresh)
      return (next, some fresh)

/-- `RunRngSet.CombatCardSelection.NextItem`: an empty set consumes nothing;
    every nonempty set, including a singleton, consumes one sample in pile order. -/
def sampleCombatCard (cs : CombatState) (candidates : List CardInstance) :
    Except String (CombatState × Option CardInstance) := do
  if candidates.isEmpty then return (cs, none)
  let some rng := cs.combatCardSelectionRng | throw "missing combat card selection RNG"
  let (index, next) := rng.nextInt candidates.length
  return ({ cs with combatCardSelectionRng := some next }, candidates[index]?)

/-- `ListExtensions.StableShuffle(rng)`: sort deterministically, then Fisher-Yates shuffle. -/
def stableShuffleCombatCards (cs : CombatState) (candidates : List CardInstance) :
    Except String (CombatState × List CardInstance) := do
  let some rng := cs.combatCardSelectionRng | throw "missing combat card selection RNG"
  let (shuffled, next) := Rng.unstableShuffle (candidates.mergeSort stableCombatCardOrder) rng
  return ({ cs with combatCardSelectionRng := some next }, shuffled)

/-- `IEnumerableExtensions.TakeRandom(count, rng)`: Fisher-Yates shuffle, then take `count`. -/
def takeRandomCombatCards (cs : CombatState) (candidates : List CardInstance) (count : Nat) :
    Except String (CombatState × List CardInstance) := do
  let some rng := cs.combatCardSelectionRng | throw "missing combat card selection RNG"
  let (shuffled, next) := Rng.unstableShuffle candidates rng
  return ({ cs with combatCardSelectionRng := some next }, shuffled.take count)

/-- Reserve the entire batch before playing any of it. The optional modification
    runs on the reserved cards while they still belong to Draw. -/
def reserveDrawTopForAutoPlay (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId) (count : Nat)
    (modify : Option (CardInstance → Except String CardInstance) := none)
    (modSubscribers : List (ModId × ModelId) := []) :
    Except String (CombatState × List CardInstance) := do
  if count == 0 then return (cs, [])
  let modifyBatch (batch : List CardInstance) : Except String (List CardInstance) :=
    match modify with
    | none => .ok batch
    | some f => batch.mapM f
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return (cs, [])
  let (first, draw) := pcs.piles.draw.splitAt count
  let first ← modifyBatch first
  let remaining := count - first.length
  let reserved := cs.updatePlayer pid fun p =>
    { p with combatState := some { pcs with piles := { pcs.piles with draw, play := pcs.piles.play ++ first } } }
  if remaining == 0 || pcs.piles.discard.isEmpty then return (reserved, first)
  let recycled := shuffleIfDrawEmpty reserved reg pid modSubscribers
  if recycled.isEnding || isCombatEnding recycled reg modSubscribers then return (recycled, first)
  let some pcs := (recycled.findPlayer pid).bind (·.combatState) | return (reserved, first)
  let (second, draw) := pcs.piles.draw.splitAt remaining
  let second ← modifyBatch second
  return (recycled.updatePlayer pid fun p =>
    { p with combatState := some { pcs with piles := { pcs.piles with draw, play := pcs.piles.play ++ second } } },
    first ++ second)

private def drawCardsLoop (reg : BehaviorRegistry) (pid : PlayerId)
    (fromHandDraw : Bool) (modSubscribers : List (ModId × ModelId))
    (turn : CombatTurnStamp)
    (onNestedDraw : CombatState → PlayerId → Nat → CombatState) :
    Nat → CombatState → List CardInstance → CombatState × List CardInstance
  | 0, state, drawn => (state, drawn)
  | n + 1, state, drawn =>
      match state.findPlayer pid with
      | none => (state, drawn)
      | some pl =>
          match pl.combatState with
          | none => (state, drawn)
          | some pcs =>
              if pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then
                (state, drawn)
              else
                let (state', top) := takeDrawTopToHand state reg pid pcs modSubscribers
                match top with
                | none => (state', drawn)
                | some topCard =>
                    let recorded := state'.recordHistory (.cardDrawn turn pid topCard.instanceId fromHandDraw topCard.cardType)
                    let notified := runSnapshotHooks (snapshotCombatListeners recorded modSubscribers) recorded fun s ref =>
                      let ctx := resolveListenerCtx s ref
                      let hook := reg ref.modelId
                      let afterEff := executeHookEffects s reg (hook.afterCardDrawn ctx s topCard fromHandDraw) modSubscribers
                      let steps := hook.afterCardDrawnPile (resolveListenerCtx afterEff ref) afterEff topCard fromHandDraw
                      steps.foldl (fun acc step =>
                        match step with
                        | .draw dPid dCount => onNestedDraw acc dPid dCount
                        | .run eff => executeHookEffects acc reg [eff] modSubscribers
                        | _ => acc) afterEff
                    if n > 0 && (!notified.isInProgress || notified.isEnding ||
                        isCombatEnding notified reg modSubscribers) then (notified, topCard :: drawn)
                    else
                      drawCardsLoop reg pid fromHandDraw modSubscribers turn onNestedDraw n notified (topCard :: drawn)

/-- Draw up to `count` cards respecting hand limit (`maxCardsInHand = 10`),
    auto-shuffling discard into draw when draw is empty, checking `Hook.ShouldDraw`,
    and supporting bounded nested draws from `afterCardDrawnPile` (`Pagestorm`, `Iteration`).
    Purely structural recursion on `depth` and `count` for Lean kernel reducibility.
    Ref: `CardPileCmd.Draw`. -/
def drawCardsDepth : Nat → CombatState → BehaviorRegistry → PlayerId →
    Nat → Bool → List (ModId × ModelId) → CombatState × List CardInstance
  | 0, cs, _, _, _, _, _ => (cs, [])
  | depth + 1, cs, reg, pid, count, fromHandDraw, modSubscribers =>
      if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg modSubscribers then (cs, [])
      else match cs.findPlayer pid with
      | none => (cs, [])
      | some player =>
          if !(shouldDraw cs reg player fromHandDraw modSubscribers).1 then (cs, [])
          else
            let (next, drawn) := drawCardsLoop reg pid fromHandDraw modSubscribers cs.turnStamp
              (fun acc dPid dCount => (drawCardsDepth depth acc reg dPid dCount false modSubscribers).1)
              count cs []
            (next, drawn.reverse)

/-- Draw up to `count` cards respecting hand limit (`maxCardsInHand = 10`),
    auto-shuffling discard into draw when draw is empty, and checking `Hook.ShouldDraw`.
    Ref: `CardPileCmd.Draw`. -/
def drawCards (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (count : Nat) (fromHandDraw : Bool := false)
    (modSubscribers : List (ModId × ModelId) := []) :
    CombatState × List CardInstance :=
  drawCardsDepth 8 cs reg pid count fromHandDraw modSubscribers

/-- Run `Hook.AfterCardDrawnEarly` listeners on a freshly drawn card (`HellraiserPower`).
    Returns `(updatedState, shouldAutoPlay)`. -/
def dispatchAfterCardDrawnEarly (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance)
    (fromHandDraw : Bool) (modSubscribers : List (ModId × ModelId) := []) : CombatState × Bool :=
  (snapshotCombatListeners cs modSubscribers).foldl (fun (s, autoPlay) ref =>
    if !containsListener s ref then (s, autoPlay)
    else match (reg ref.modelId).afterCardDrawnEarlyAutoPlay (resolveListenerCtx s ref) s card fromHandDraw with
      | none => (s, autoPlay)
      | some (oid, pid, patches, trigger) =>
          (s.patchPowerData oid pid patches, autoPlay || trigger)) (cs, false)

/-- Run ordinary `Hook.AfterCardDrawn` + `afterCardDrawnPile` listeners for a single drawn card. -/
def dispatchAfterCardDrawnOne (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance)
    (fromHandDraw : Bool) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  runSnapshotHooks (snapshotCombatListeners cs modSubscribers) cs fun s ref =>
    let ctx := resolveListenerCtx s ref
    let hook := reg ref.modelId
    let afterEff := executeHookEffects s reg (hook.afterCardDrawn ctx s card fromHandDraw) modSubscribers
    let steps := hook.afterCardDrawnPile (resolveListenerCtx afterEff ref) afterEff card fromHandDraw
    steps.foldl (fun acc step =>
      match step with
      | .draw dPid dCount => (drawCards acc reg dPid dCount false modSubscribers).1
      | .run eff => executeHookEffects acc reg [eff] modSubscribers
      | _ => acc) afterEff

/-- Resolve the entire series before its first BeforeCardPlayed. Only modifiers
    that changed the count receive the consumption callback, in listener order. -/
def resolveCardPlayCount (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance)
    (play : CardPlay) (subs : List (ModId × ModelId) := []) : CombatState × CardPlay :=
  let targetType := (reg card.modelId).cardTargetType cs card
  let (count, changed) := (snapshotCombatListeners cs subs).foldl (fun (count, changed) ref =>
    let next := (reg ref.modelId).modifyCardPlayCount (resolveListenerCtx cs ref) cs card targetType play count
    (next, if next == count then changed else ref :: changed)) (1 + card.enchantedReplayCount, ([] : List ListenerRef))
  let next := runSnapshotHooks changed.reverse cs fun s ref =>
    executeHookEffects s reg ((reg ref.modelId).afterModifyingCardPlayCount (resolveListenerCtx s ref) card) subs
  (next, { play with playCount := count.toNat })

/-- Execute pile effects within the current listener before advancing to the next. -/
def executeCardPileHookSteps (cs : CombatState) (reg : BehaviorRegistry) (steps : List CardPileHookStep)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  steps.foldl (fun s step => match step with
    | .draw pid count => (drawCards s reg pid count false modSubscribers).1
    | .run effect => executeHookEffects s reg [effect] modSubscribers
    | .generateInHand pid entry =>
        if !s.isInProgress || s.isEnding || isCombatEnding s reg modSubscribers ||
            !((s.findPlayer pid).bind (fun p => s.findCreature p.creatureId)).any Creature.isAlive then s
        else match makeCardFromReg reg entry pid s.nextInstanceId with
        | none => s
        | some c => finishGeneratedCard (fun _ => reg) s.allocInstanceId.2 c none .hand .bottom modSubscribers
    | .generateCards pid entry pile pos count creator =>
        Id.run do
          let mut st := s
          for _ in [:count] do
            if !st.isInProgress || st.isEnding || isCombatEnding st reg modSubscribers then break
            if let some c := makeCardFromReg reg entry pid st.nextInstanceId then
              st := finishGeneratedCard (fun _ => reg) st.allocInstanceId.2 c creator pile pos modSubscribers
          return st
    | .cloneToHand source extraKeywords =>
        if !s.isInProgress then s
        else
          let card := ((s.findPlayer source.ownerId).bind (·.combatState)).bind
            (fun pcs => pcs.piles.findCard source.instanceId) |>.getD source
          let (clone, allocated) := allocCombatCardClone s card
          let clone := extraKeywords.foldl CardInstance.addKeyword clone
          finishGeneratedCard (fun _ => reg) allocated clone (some card.ownerId) .hand .bottom modSubscribers
            (isClone := true)
    | .gainEnergyByPlayCount pid cid amount =>
        match ((s.findPlayer pid).bind (·.combatState)).bind (·.piles.findCard cid) with
        | none => s
        | some card =>
            let (s1, play) := resolveCardPlayCount s reg card { cardId := cid, playerId := pid } modSubscribers
            play.playCount.fold (fun _ _ acc => gainPlayerEnergy acc reg pid (Dec.ofNat amount) modSubscribers) s1
    | .moveZeroCostDrawToHand pid count =>
        if !s.isInProgress || s.isEnding || isCombatEnding s reg modSubscribers then s
        else match s.combatCardSelectionRng, s.findPlayer pid with
        | some rng0, some player =>
            if !(s.findCreature player.creatureId).any Creature.isAlive then s
            else match player.combatState with
            | none => s
            | some pcs =>
                let zeroCost := pcs.piles.draw.filter fun c =>
                  !c.energyCost.costsX && c.energyCost.getWithModifiers c.isCanonical CostModifiers.localOnly == 0
                let (innate, nonInnate) := zeroCost.partition (·.hasKeyword .innate)
                let (shufNonInnate, rng1) := Rng.unstableShuffle (nonInnate.mergeSort stableCombatCardOrder) rng0
                let (shufInnate, rng2) := Rng.unstableShuffle (innate.mergeSort stableCombatCardOrder) rng1
                let chosen := (shufNonInnate ++ shufInnate).take count
                let withRng := { s with combatCardSelectionRng := some rng2 }
                chosen.foldl (fun acc card =>
                  acc.updatePlayer pid fun p =>
                    { p with combatState := p.combatState.map fun st =>
                        { st with piles := (moveExistingCardToHand st.piles card.instanceId).1 } }) withRng
        | _, _ => s
    | .generateDistinctFromList pid entries count pile pos freeThisTurn withReplacement =>
        if !s.isInProgress || s.isEnding || isCombatEnding s reg modSubscribers || entries.isEmpty || count == 0 then s
        else match s.combatCardGenerationRng with
        | none => s
        | some genRng => Id.run do
            let (picked, nextRng) :=
              if withReplacement then
                Id.run do
                  let mut rng := genRng
                  let mut acc : Array String := #[]
                  for _ in [:count] do
                    let (item?, r1) := rng.nextItem entries
                    rng := r1
                    if let some e := item? then acc := acc.push e
                  return (acc.toList, rng)
              else Rng.takeRandom entries count genRng
            let mut allocated := { s with combatCardGenerationRng := some nextRng }
            let mut cards : Array CardInstance := #[]
            for entry in picked do
              if let some card := makeCardFromReg reg entry pid allocated.nextInstanceId then
                cards := cards.push (if freeThisTurn then card.setToFreeThisTurn else card)
                allocated := allocated.allocInstanceId.2
            return cards.foldl (fun current card =>
              finishGeneratedCard (fun _ => reg) current card (some pid) pile pos modSubscribers) allocated
    | .pullAndUpgradeRandomDiscardAttacks pid count =>
        if !s.isInProgress || s.isEnding || isCombatEnding s reg modSubscribers || count == 0 then s
        else match s.combatCardSelectionRng, s.findPlayer pid with
        | some rng0, some player =>
            if !(s.findCreature player.creatureId).any Creature.isAlive then s
            else match player.combatState with
            | none => s
            | some pcs =>
                let attacks := pcs.piles.discard.filter (·.cardType == .attack)
                let (shuffled, nextRng) := Rng.unstableShuffle attacks rng0
                let chosen := shuffled.take count
                let withRng := { s with combatCardSelectionRng := some nextRng }
                chosen.foldl (fun acc card =>
                  let moved := acc.updatePlayer pid fun p =>
                    { p with combatState := p.combatState.map fun st =>
                        { st with piles := (moveExistingCardToHand st.piles card.instanceId).1 } }
                  modifyCardInPiles moved pid card.instanceId fun c => (tryUpgradeCard reg c).getD c) withRng
        | _, _ => s
    | .transformRandomHandCards pid fromEntry toEntry count =>
        if !s.isInProgress || s.isEnding || isCombatEnding s reg modSubscribers || count == 0 then s
        else match s.combatCardSelectionRng, s.findPlayer pid with
        | some rng0, some player =>
            if !(s.findCreature player.creatureId).any Creature.isAlive then s
            else match player.combatState with
            | none => s
            | some pcs =>
                let matching := pcs.piles.hand.filter (·.modelId == ModelId.mkCard fromEntry)
                if matching.isEmpty then s
                else
                  let (shuffled, nextRng) := Rng.unstableShuffle (matching.mergeSort stableCombatCardOrder) rng0
                  let chosen := shuffled.take count
                  let withRng := { s with combatCardSelectionRng := some nextRng }
                  chosen.foldl (fun acc card =>
                    match transformCombatCard (fun _ => reg) acc pid card.instanceId toEntry .none with
                    | .ok (next, _) => next
                    | .error msg => { acc with deathEffectError := some msg }) withRng
        | _, _ => s) cs

/-- `CombatManager.CheckForEmptyHand`: dispatch `AfterHandEmptied` when `player`'s hand is empty. -/
def checkForEmptyHand (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg modSubscribers then cs
  else match cs.findPlayer pid with
    | none => cs
    | some player =>
        match player.combatState with
        | none => cs
        | some pcs =>
            if !pcs.piles.hand.isEmpty then cs
            else runSnapshotHooks (snapshotCombatListeners cs modSubscribers) cs fun s ref =>
              match s.findPlayer pid with
              | none => s
              | some livePlayer =>
                  executeCardPileHookSteps s reg
                    ((reg ref.modelId).afterHandEmptied (resolveListenerCtx s ref) s livePlayer)
                    modSubscribers

/-- The `CardCmd.Discard` batch opens once, then moves and notifies for each instance
    in order. A mid-batch win suppresses later moves and new dispatches, not the
    discard entries for the batch that was already issued. -/
def discardCombatCards (cs : CombatState) (behaviorReg : CombatState → BehaviorRegistry)
    (cards : List CardInstance) (subs : List (ModId × ModelId) := []) :
    CombatState × List CardInstance × List CardInstance :=
  if cards.isEmpty || !cs.isInProgress || cs.isEnding || isCombatEnding cs (behaviorReg cs) subs then (cs, [], [])
  else
    let (next, sly) := cards.foldl (fun (state, sly) card =>
      let ongoing := state.isInProgress && !state.isEnding && !isCombatEnding state (behaviorReg state) subs
      let player := state.findPlayer card.ownerId
      let alive := (player.bind (state.findCreature ∘ Player.creatureId)).any Creature.isAlive
      let eligible := ((player.bind (·.combatState)).bind fun pcs =>
        pcs.piles.hand.find? (·.instanceId == card.instanceId)).any CardInstance.isSlyThisTurn
      let sly := if eligible then card :: sly else sly
      let moved := if ongoing && alive then discardCard state card.ownerId card.instanceId else state
      let logged := moved.recordHistory (.cardDiscarded moved.turnStamp card.ownerId card.instanceId)
      let next := if !ongoing then logged
        else runSnapshotHooks (snapshotCombatListeners logged subs) logged fun s ref =>
          let reg := behaviorReg s
          executeHookEffects s reg ((reg ref.modelId).afterCardDiscarded (resolveListenerCtx s ref) s card) subs
      (next, sly)) (cs, [])
    (next, cards, sly.reverse)

/-- Move to Exhaust before notifying listeners, for both normal and Ethereal exhaust. -/
def exhaustCard (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId) (cid : CardInstanceId)
    (causedByEthereal : Bool := false) (modSubscribers : List (ModId × ModelId) := []) :
    CombatState × Option CardInstance := Id.run do
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg modSubscribers then return (cs, none)
  let some player := cs.findPlayer pid | return (cs, none)
  if !(cs.findCreature player.creatureId).any Creature.isAlive then return (cs, none)
  let some pcs := player.combatState | return (cs, none)
  let (piles, card) := moveCard pcs.piles cid .exhaust .bottom
  let some exhausted := card | return (cs, none)
  let moved := cs.updatePlayer pid fun p => { p with combatState := some { pcs with piles } }
  let recorded := moved.recordHistory (.cardExhausted moved.turnStamp player.creatureId cid)
  let next := runSnapshotHooks (snapshotCombatListeners recorded modSubscribers) recorded fun s ref =>
    let hook := reg ref.modelId
    let ctx := resolveListenerCtx s ref
    let next := executeHookEffects s reg (hook.afterCardExhausted ctx s exhausted causedByEthereal) modSubscribers
    executeCardPileHookSteps next reg (hook.afterCardExhaustedPile ctx s exhausted causedByEthereal) modSubscribers
  return (next, some exhausted)

/-- Target validity matching `CardModel.IsValidTarget`. -/
def isValidCardTarget (cs : CombatState) (owner : Player) (card : CardInstance)
    (targetId : Option CreatureId) : Bool :=
  let ownerSide := (cs.findCreature owner.creatureId).map (·.side) |>.getD .player
  match targetId with
  | none => card.targetType != .anyEnemy && card.targetType != .anyAlly
  | some tid =>
      match cs.findCreature tid with
      | none => false
      | some t =>
          if !t.isAlive then false
          else match card.targetType with
            | .anyEnemy => t.side != ownerSide
            | .anyAlly  => t.side == ownerSide
            | _         => false

/-- Evaluate effective energy cost of `card` including local & global combat hooks. -/
def effectiveEnergyCost (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance)
    (modSubscribers : List (ModId × ModelId) := []) : Int :=
  card.energyCost.getWithModifiers card.isCanonical CostModifiers.all fun localAmt =>
    (modifyEnergyCostInCombat cs reg card (Dec.ofInt localAmt) modSubscribers).truncate

/-- Evaluate effective star cost of `card`. Ref: `CardModel.GetStarCostWithModifiers`. -/
def effectiveStarCost (cs : CombatState) (reg : BehaviorRegistry) (pcs : PlayerCombatState)
    (card : CardInstance) (modSubscribers : List (ModId × ModelId) := []) : Int :=
  if card.hasStarCostX then (pcs.stars : Int)
  else (modifyStarCost cs reg card (Dec.ofInt card.currentStarCost) modSubscribers).truncate

/-- Full `CardModel.CanPlay` check. Ref: `CardModel.cs` lines 1887-1917. -/
def canPlay (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (card : CardInstance) (autoPlay : AutoPlayType := .none)
    (modSubscribers : List (ModId × ModelId) := []) : Bool × UnplayableReason :=
  match cs.findPlayer pid with
  | none => (false, UnplayableReason.none)
  | some player =>
      match player.combatState with
      | none => (false, UnplayableReason.none)
      | some pcs =>
          let unplayableKw := card.hasKeyword .unplayable ||
            (match card.affliction with | some a => a.preventsPlay | none => false)
          let eCost : Int :=
            if card.energyCost.costsX then (pcs.energy : Int)
            else effectiveEnergyCost cs reg card modSubscribers
          let sCost : Int := effectiveStarCost cs reg pcs card modSubscribers
          let excessWithStars := shouldPayExcessEnergyCostWithStars cs reg player modSubscribers
          let (_, _, resReason) := pcs.checkResourcesFor eCost sCost excessWithStars
          let noLivingAllies :=
            (reg card.modelId).cardTargetType cs card == .anyAlly &&
              cs.allies.countP (fun c => c.isPlayer && c.isAlive) ≤ 1
          let blockedByHook := !(shouldPlay cs reg card autoPlay modSubscribers).1
          let blockedByCardLogic := !(reg card.modelId).cardIsPlayable cs card
          let reason : UnplayableReason :=
            { hasUnplayableKeyword := unplayableKw
            , blockedByHook := blockedByHook
            , blockedByCardLogic := blockedByCardLogic
            , energyCostTooHigh := resReason.energyCostTooHigh
            , starCostTooHigh := resReason.starCostTooHigh
            , noLivingAllies := noLivingAllies }
          (reason.isPlayable, reason)

/-- Spend energy & stars for `card`, returning `(updatedCombatState, energySpent, starsSpent)`.
    Guaranteed never to underflow when `canPlay` held. Ref: `CardModel.SpendResources`. -/
def spendResources (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (card : CardInstance) (modSubscribers : List (ModId × ModelId) := []) :
    CombatState × Nat × Nat :=
  match cs.findPlayer pid with
  | none => (cs, 0, 0)
  | some player =>
      match player.combatState with
      | none => (cs, 0, 0)
      | some pcs =>
          let eCost : Int :=
            if card.energyCost.costsX then (pcs.energy : Int)
            else effectiveEnergyCost cs reg card modSubscribers
          let sCost : Int := effectiveStarCost cs reg pcs card modSubscribers
          let excessWithStars := shouldPayExcessEnergyCostWithStars cs reg player modSubscribers
          let (eReq, sReq, _) := pcs.checkResourcesFor eCost sCost excessWithStars
          let eSpent := min pcs.energy eReq
          let sSpent := min pcs.stars sReq
          let pcs' := (pcs.loseEnergy eSpent).loseStars sSpent
          let cs1 := cs.updatePlayer pid (fun p => { p with combatState := some pcs' })
          let turn := cs1.turnStamp
          let cs2 := if eSpent > 0 then cs1.recordHistory (.energySpent turn pid eSpent) else cs1
          let csAfterEnergy := runSnapshotHooks (snapshotCombatListeners cs2 modSubscribers) cs2 fun acc ref =>
            let effects := (reg ref.modelId).afterEnergySpent (resolveListenerCtx acc ref) acc card eSpent
            executeHookEffects acc reg effects modSubscribers
          let cs3 := if sSpent > 0 then csAfterEnergy.recordHistory (.starsModified turn pid (-(sSpent : Int))) else csAfterEnergy
          let next := if sSpent == 0 then cs3
            else runSnapshotHooks (snapshotCombatListeners cs3 modSubscribers) cs3 fun acc ref =>
              match acc.findPlayer pid with
              | none => acc
              | some spender =>
                  let effects := (reg ref.modelId).afterStarsSpent (resolveListenerCtx acc ref) spender sSpent
                  executeHookEffects acc reg effects modSubscribers
          (next, eSpent, sSpent)

/-- Populate the draw pile with fresh instances linked to the permanent deck,
    as in `Player.PopulateCombatState`. Ordinary combat clones have no such link. -/
def cloneDeckForCombat (player : Player) (baseInstanceId : Nat := 10000) : PlayerPiles × Nat :=
  let cards := player.deck.zipIdx.map fun (card, i) =>
    { card with
      instanceId := baseInstanceId + i, ownerId := player.playerId, deckVersionId := some card.instanceId
      isCanonical := false, isDupe := false
      energyCost := { card.energyCost with capturedXValue := 0, localModifiers := [] }
      temporaryStarCosts := [], exhaustOnNextPlay := false, affliction := none }
  ({ draw := cards }, baseInstanceId + cards.length)

/-- Resolve the destination before `OnPlay`. Only modifiers that changed the
    location receive a callback, in their original iteration order. -/
def resolveCardPlayResultLocation (cs : CombatState) (reg : BehaviorRegistry) (player : Player)
    (card : CardInstance) (play : CardPlay) (subs : List (ModId × ModelId) := []) :
    CombatState × CardPlay :=
  let (cs0, initial) := (reg card.modelId).getCardPlayResultLocation cs { play with resultPile := card.defaultResultPile }
  let (final, modifiers) := (snapshotCombatListeners cs0 subs).foldl (fun (current, changed) ref =>
    let location := (reg ref.modelId).modifyCardPlayResultLocation (resolveListenerCtx cs0 ref) player card current
    if location == (current.resultPile, current.resultPosition) then (current, changed)
    else ({ current with resultPile := location.1, resultPosition := location.2 }, ref :: changed)) (initial, [])
  let next := runSnapshotHooks modifiers.reverse cs0 fun s ref =>
    executeHookEffects s reg ((reg ref.modelId).afterModifyingCardPlayResultLocation (resolveListenerCtx s ref)) subs
  (next, final)

/-- Final movement shared by ordinary and resumable play. -/
def movePlayedCard (cs : CombatState) (reg : BehaviorRegistry) (play : CardPlay)
    (subs : List (ModId × ModelId) := []) : CombatState × Option CardInstance := Id.run do
  let some pcs := (cs.findPlayer play.playerId).bind (·.combatState) | return (cs, none)
  -- CardCmd.Exhaust and CardPileCmd.Add decline a combat pile move as
  -- combat ends. CardModel still clears costs after attempting the move.
  if play.resultPile.isCombatPile && (cs.isEnding || isCombatEnding cs reg subs) then
    let next := cs.updatePlayer play.playerId fun p =>
      { p with combatState := some { pcs with piles.play := pcs.piles.play.map fun c =>
          if c.instanceId == play.cardId then c.afterCardPlayedCleanup else c } }
    return (next, none)
  if let some destPid := play.resultPlayer then
    if destPid != play.playerId && play.resultPile != .none then
      if let some destPlayer := cs.findPlayer destPid then
        if (cs.findCreature destPlayer.creatureId).any Creature.isAlive then
          if let some destPcs := destPlayer.combatState then
            let (removed, rest) := removeCardById play.cardId pcs.piles.play
            if let some card := removed then
              let s1 := cs.updatePlayer play.playerId fun p =>
                { p with combatState := some { pcs with piles := { pcs.piles with play := rest } } }
              let card' := { card.afterCardPlayedCleanup with ownerId := destPid }
              let dest := if play.resultPile == .hand && destPcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand
                then .discard else play.resultPile
              let (s2, destPiles) :=
                if !dest.isCombatPile then (s1, destPcs.piles)
                else
                  let cards := destPcs.piles.getPile dest
                  if play.resultPosition == .random then
                    let (index, rng) := (s1.shuffleRng.getD s1.rng).nextInt (cards.length + 1)
                    let s2 := if s1.shuffleRng.isSome then { s1 with shuffleRng := some rng } else { s1 with rng }
                    (s2, destPcs.piles.setPile dest (cards.insertIdx index card'))
                  else
                    (s1, destPcs.piles.setPile dest (insertIntoPileList play.resultPosition card' cards))
              return (s2.updatePlayer destPid fun p => { p with combatState := some { destPcs with piles := destPiles } }, none)
  if play.resultPile == .exhaust then
    unless pcs.piles.play.any (·.instanceId == play.cardId) do return (cs, none)
    let (next, exhausted) := exhaustCard cs reg play.playerId play.cardId false subs
    let next := if exhausted.isNone then next else next.updatePlayer play.playerId fun p =>
      { p with combatState := p.combatState.map fun st =>
          { st with piles.exhaust := st.piles.exhaust.map fun c =>
              if c.instanceId == play.cardId then c.afterCardPlayedCleanup else c } }
    return (next, exhausted)
  let (removed, rest) := removeCardById play.cardId pcs.piles.play
  let some card := removed | return (cs, none)
  let piles := { pcs.piles with play := rest }
  let dest := if play.resultPile == .hand && pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand
    then .discard else play.resultPile
  let (state, piles) :=
    if !dest.isCombatPile then (cs, piles)
    else
      let cards := piles.getPile dest
      let card := card.afterCardPlayedCleanup
      if play.resultPosition == .random then
        let (index, rng) := (cs.shuffleRng.getD cs.rng).nextInt (cards.length + 1)
        let state := if cs.shuffleRng.isSome then { cs with shuffleRng := some rng } else { cs with rng }
        (state, piles.setPile dest (cards.insertIdx index card))
      else (cs, piles.setPile dest (insertIntoPileList play.resultPosition card cards))
  return (state.updatePlayer play.playerId fun p => { p with combatState := some { pcs with piles } }, none)

/-- Echo Form needs the owner's earlier first-segment starts, not completions. -/
def cardSeriesNeedsHistory (cs : CombatState) (card : CardInstance) : Bool :=
  !cs.historyComplete &&
    ((cs.findPlayer card.ownerId).bind fun p => cs.findCreature p.creatureId).any
      (fun c => c.hasPower (ModelId.mkPower "ECHO_FORM_POWER"))

/-- Edge check before starting a segment. -/

def mayStartCardSegment (cs : CombatState) (reg : BehaviorRegistry) (actor : CreatureId)
    (subs : List (ModId × ModelId) := []) : Bool :=
  cs.isInProgress && !cs.isEnding && !isCombatEnding cs reg subs &&
    (cs.findCreature actor).any Creature.isAlive

/-- Capture only amounts requested by `BeforeCardPlayed` listeners. The play
    carries this snapshot through any suspended choices. -/
def captureCardPlayObservers (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance)
    (play : CardPlay) (subs : List (ModId × ModelId) := []) : CombatState × CardPlay :=
  let play := { play with playId := some cs.history.size }
  let (started, revAmounts) := (snapshotCombatListeners cs subs).foldl (fun (state, amounts) ref =>
    if !containsListener state ref then (state, amounts) else
    let ctx := resolveListenerCtx state ref
    let hook := reg ref.modelId
    let captured := match ref with
      | .power _ id _ => (hook.captureBeforeCardPlayed ctx state card).elim amounts (fun n => (id, n) :: amounts)
      | _ => amounts
    (executeHookEffects state reg (hook.beforeCardPlayed ctx state card play) subs, captured)) (cs, [])
  (started, { play with capturedPowerAmounts := revAmounts.reverse })

/-- Each segment gets its own identity, while captured resources and the
    destination remain those of the entire play series. -/
def startCardSegment (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance)
    (play : CardPlay) (subs : List (ModId × ModelId) := []) : CombatState × CardPlay :=
  let (started, play) := captureCardPlayObservers cs reg card play subs
  (started.recordHistory (.cardPlayStarted started.turnStamp { play with kind := card.cardType } card.tags), play)

inductive CardEnchantmentReceipt where
  | block (owner : CreatureId) (amount : Int)
  | selfDamage (owner : CreatureId) (amount : Dec) (props : ValueProp) (results : List DamageResult)
  | draw (owner : PlayerId) (cards : List CardInstance)

/-- Resolve the attached enchantment's `OnPlay` after the card body, using
    the same CardPlay so powered Block listeners see the correct segment. -/
def runCardEnchantmentOnPlay (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance)
    (play : CardPlay) (subs : List (ModId × ModelId) := []) : CombatState × Option CardEnchantmentReceipt := Id.run do
  let some enchantment := card.enchantment | return (cs, none)
  if enchantment.modelId == ModelId.mkEnchantment "SWIFT" then
    if enchantment.disabled then return (cs, none)
    let (next, drawn) := drawCards cs reg card.ownerId enchantment.amount.toNat false subs
    return (next, if drawn.isEmpty then none else some (.draw card.ownerId drawn))
  if enchantment.modelId == ModelId.mkEnchantment "SOWN" then
    if enchantment.disabled then return (cs, none)
    return (gainPlayerEnergy cs reg card.ownerId (Dec.ofInt enchantment.amount) subs, none)
  if enchantment.modelId == ModelId.mkEnchantment "MOMENTUM" then
    return (executeHookEffects cs reg [.advanceMomentum card.ownerId card.instanceId enchantment.amount] subs, none)
  if let some block := enchantment.onPlayBlock then
    let some owner := cs.findPlayer card.ownerId | return (cs, none)
    let (next, gained) := gainBlock cs reg owner.creatureId block BlockProps.card (some card) subs (some play)
    return (next, if gained > Dec.zero then some (.block owner.creatureId gained.truncate) else none)
  if enchantment.modelId == ModelId.mkEnchantment "INKY" then
    if enchantment.disabled then return (cs, none)
    let some owner := cs.findPlayer card.ownerId | return (cs, none)
    let targets :=
      if (reg card.modelId).cardTargetType cs card == .allEnemies then
        cs.hittableEnemies.map (·.id)
      else play.targetId.toList
    let weakTmpl : PowerInstance :=
      { instanceId := 0, modelId := ModelId.mkPower "WEAK_POWER", ownerId := 0,
        powerType := .debuff, stackType := .counter }
    let next := targets.foldl (fun state tid =>
      let applied := (applyPower state reg { weakTmpl with ownerId := tid } tid
        (Dec.ofInt enchantment.amount) (some owner.creatureId) subs).1
      drainPowerReactions applied reg subs (some fun s p n => (drawCards s reg p n false subs).1)) cs
    return (next, none)
  if enchantment.modelId == ModelId.mkEnchantment "CORRUPTED" then
    let some owner := cs.findPlayer card.ownerId | return (cs, none)
    let amount := Dec.ofNat 2
    let props := DamageProps.cardHpLoss
    let (next, damaged) := damageSingleTarget cs reg owner.creatureId amount props
      (some owner.creatureId) (some card) .all subs
    return (next, some (.selfDamage owner.creatureId amount props damaged))
  return (cs, none)

/-- Run an ordinary after-play listener against the current played instance. -/
def runAfterCardPlayedListener (cs : CombatState) (reg : BehaviorRegistry) (ref : ListenerRef)
    (source : CardInstance) (play : CardPlay) (subs : List (ModId × ModelId) := []) :
    Except String CombatState := do
  let hook := reg ref.modelId
  let ctx := resolveListenerCtx cs ref
  let card := cs.cardAtPlayFinish play source
  let ordinary := executeHookEffects cs reg (hook.afterCardPlayed ctx cs card play) subs
  let next := executeCardPileHookSteps ordinary reg (hook.afterCardPlayedPile ctx cs card play) subs
  if !hook.afterCardPlayedUpgrade ctx card || next.isEnding || isCombatEnding next reg subs then
    return next
  let some pcs := (next.findPlayer play.playerId).bind (·.combatState) | return next
  let some i := pcs.piles.play.findFinIdx? (·.instanceId == play.cardId) | return next
  let current := pcs.piles.play[i.val]'i.isLt
  let upgraded ← upgradeCardWith (upgradeSpecFromReg reg) current
  if upgraded.upgradeLevel == current.upgradeLevel then return next
  let piles := { pcs.piles with play := pcs.piles.play.set i.val upgraded }
  return next.updatePlayer play.playerId fun p => { p with combatState := some { pcs with piles } }

def runAfterCardPlayedLateListener (cs : CombatState) (reg : BehaviorRegistry) (ref : ListenerRef)
    (source : CardInstance) (play : CardPlay) (subs : List (ModId × ModelId) := []) : CombatState :=
  let card := cs.cardAtPlayFinish play source
  executeHookEffects cs reg ((reg ref.modelId).afterCardPlayedLate (resolveListenerCtx cs ref) cs card play) subs

/-- Observe a finished play in the state-only transition API. The resumable executor
    also handles listeners that await a nested auto-play before the next observer. -/
def dispatchAfterCardPlayed (cs : CombatState) (reg : BehaviorRegistry) (card : CardInstance) (play : CardPlay)
    (modSubscribers : List (ModId × ModelId) := []) : Except String CombatState := do
  if !cs.isInProgress || !((cs.findPlayer play.playerId).bind (fun p => cs.findCreature p.creatureId)).any Creature.isAlive then
    return cs
  let ordinary ← (snapshotCombatListeners cs modSubscribers).foldlM (fun acc ref =>
    if containsListener acc ref then runAfterCardPlayedListener acc reg ref card play modSubscribers
    else .ok acc) cs
  return runSnapshotHooks (snapshotCombatListeners ordinary modSubscribers) ordinary fun acc ref =>
    runAfterCardPlayedLateListener acc reg ref card play modSubscribers

private def playSegments (reg : BehaviorRegistry) (actor : CreatureId) (source : CardInstance)
    (effectFn : CombatState → CardPlay → CombatState) (subs : List (ModId × ModelId)) :
    Nat → CombatState → CardPlay → Except String CombatState
  | 0, cs, _ => .ok cs
  | n + 1, cs, play => do
      if !mayStartCardSegment cs reg actor subs then return cs
      let card := cs.cardAtPlayFinish play source
      let (started, startedPlay) := startCardSegment cs reg card play subs
      let after := effectFn started startedPlay
      if (after.findCreature actor).any Creature.isDead then return after
      let played := after.cardAtPlayFinish startedPlay card
      let (enchanted, _) := runCardEnchantmentOnPlay after reg played startedPlay subs
      if (enchanted.findCreature actor).any Creature.isDead then return enchanted
      let finished := enchanted.recordCardPlayFinished startedPlay played
      let observed ← dispatchAfterCardPlayed finished reg played startedPlay subs
      playSegments reg actor source effectFn subs n observed { play with playIndex := play.playIndex + 1 }

/-- Execute full card play transition (`Hand -> Play -> AfterPlayCleanup -> ResultPile`).
    Ref: `CardModel.OnPlayWrapper`. -/
def playCard (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (cid : CardInstanceId) (targetId : Option CreatureId := none)
    (effectFn : CombatState → CardPlay → CombatState := fun s _ => s)
    (modSubscribers : List (ModId × ModelId) := []) :
    CombatState × Bool :=
  match cs.findPlayer pid with
  | none => (cs, false)
  | some player =>
      match player.combatState with
      | none => (cs, false)
      | some pcs =>
          match pcs.piles.findCard cid with
          | none => (cs, false)
          | some card =>
              let (ok, _) := canPlay cs reg pid card .none modSubscribers
              if !ok || cardSeriesNeedsHistory cs card then (cs, false)
              else
                let (csSpent, eSpent, sSpent) := spendResources cs reg pid card modSubscribers
                -- Move Hand -> Play
                let csInPlay := csSpent.updatePlayer pid fun p =>
                  match p.combatState with
                  | none => p
                  | some pSt =>
                      let (piles', _) := moveCard pSt.piles cid .play .bottom (·.capturePayments eSpent sSpent)
                      { p with
                        combatState := some { pSt with
                          piles := piles'
                          playedTagsThisTurn := pSt.playedTagsThisTurn ++ card.tags } }
                let playInfo : CardPlay :=
                  { cardId := cid
                  , playerId := pid
                  , targetId := targetId
                  , energySpent := eSpent
                  , starsSpent := sSpent }
                let (resolved, playInfo) := resolveCardPlayResultLocation csInPlay reg player card playInfo modSubscribers
                let (prepared, playInfo) := resolveCardPlayCount resolved reg card playInfo modSubscribers
                match playSegments reg player.creatureId card effectFn modSubscribers playInfo.playCount prepared playInfo with
                | .error _ => (cs, false)
                | .ok observed =>
                    if (observed.findCreature player.creatureId).any Creature.isDead then (observed, true)
                    else ((movePlayedCard observed reg playInfo modSubscribers).1, true)

/-- Generate and insert `count` cards into `pid`'s `pile` with full `afterCardEnteredCombat` / `afterCardGenerated` hooks. -/
def addGeneratedCardsFull (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (pid : PlayerId) (entry : String) (pile : PileType) (pos : CardPilePosition)
    (count : Nat) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  -- PersonalHivePower.cs:29–37 adds one card at a time; its hooks can allocate other IDs.
  Id.run do
    let mut state := cs
    for _ in [:count] do
      let reg := behaviorReg state
      if !state.isInProgress || state.isEnding || isCombatEnding state reg modSubscribers then break
      if let some card := makeCardFromReg reg entry pid state.nextInstanceId then
        state := finishGeneratedCard behaviorReg state.allocInstanceId.2 card none pile pos modSubscribers
    return state

end Sts2Model.Command
