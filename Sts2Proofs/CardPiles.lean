/-
  Formal proofs of CardPile disjointness, total card conservation under moves/shuffles,
  Deck vs combat pile isolation, CanPlay resource sufficiency, and Canonical immutability.
  All theorems proved in Lean 4 kernel with zero `sorry`.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Entities.Cards/CardPile.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Commands/CardPileCmd.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models/CardModel.cs`
-/
import Sts2Model.Command.CardCmd
import Sts2Model.Content.Registry
import Sts2Model.Run.Acquisition

namespace Sts2Proofs

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Content

/-- All 5 combat piles contain pairwise disjoint card instance IDs with no duplicates. -/
def CombatPileInvariant (p : PlayerPiles) : Prop :=
  (p.allCards.map (·.instanceId)).Nodup

/-- A live damage adjustment leaves both the combat identity and permanent link intact. -/
theorem addCombatBaseDamage_preserves_identity (card : CardInstance) (delta : Dec) :
    let next := card.addCombatBaseDamage delta
    (next.instanceId, next.modelId, next.ownerId, next.deckVersionId, next.upgradeLevel) =
      (card.instanceId, card.modelId, card.ownerId, card.deckVersionId, card.upgradeLevel) := rfl

/-- An upgrade cannot change the instance used by a reserved auto-play or card choice. -/
theorem upgradeProgram_preserves_card_identity (card : CardInstance) (ops : List UpgradeInstruction) :
    let next := card.applyUpgradeProgram ops
    (next.instanceId, next.modelId, next.ownerId) = (card.instanceId, card.modelId, card.ownerId) := by
  have h (c : CardInstance) : ∀ work : List UpgradeInstruction,
      let next := work.foldl CardInstance.applyUpgradeOp c
      (next.instanceId, next.modelId, next.ownerId) = (c.instanceId, c.modelId, c.ownerId) := by
    intro work
    induction work generalizing c with
    | nil => rfl
    | cons op rest ih =>
        simp only [List.foldl_cons]
        rw [ih]
        cases op <;> simp [CardInstance.applyUpgradeOp, CardInstance.addKeyword, CardInstance.removeKeyword]
        all_goals split <;> simp
  exact h { card with upgradeLevel := card.upgradeLevel + 1 } ops

/-- The terminal check wins even when a selected card's upgrade rule is missing. -/
theorem upgradeCombatPileCards_ending (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (piles : List PileType) (select : CardInstance → Bool) (ending : isCombatEnding cs reg = true) :
    upgradeCombatPileCards cs reg pid piles select = .ok cs := by
  simp [upgradeCombatPileCards, ending]
  rfl

/-- `TransformTo` allocates before `CardCmd.Transform` rejects the ending battle. -/
theorem transformCombatCard_ending_allocates_without_inserting
    (reg : CombatState → BehaviorRegistry) (cs : CombatState) (pid : PlayerId) (cid : CardInstanceId)
    (entry : String) (upgrade : ReplacementUpgrade) (replacement : CardInstance)
    (known : makeCardFromReg (reg cs.allocInstanceId.2) entry pid cs.nextInstanceId = some replacement)
    (ending : cs.isEnding = true) :
    transformCombatCard reg cs pid cid entry upgrade = .ok (cs.allocInstanceId.2, none) := by
  simp only [CombatState.allocInstanceId] at known
  simp only [transformCombatCard, CombatState.allocInstanceId, known]
  simp [ending]
  rfl

/-- A disabled Swift or Sown cannot run a draw or energy command. -/
theorem disabled_resourceEnchantments_skip_command (cs : CombatState) (reg : BehaviorRegistry)
    (card : CardInstance) (play : CardPlay) (subs : List (ModId × ModelId))
    (entry : String) (hEntry : entry = "SWIFT" ∨ entry = "SOWN") (amount : Int) :
    (runCardEnchantmentOnPlay cs reg
      { card with enchantment := some { modelId := ModelId.mkEnchantment entry, amount, disabled := true } }
      play subs).1 = cs := by
  rcases hEntry with rfl | rfl <;> rfl

theorem countMatching_eq_allCards (p : PlayerPiles) (pred : CardInstance → Bool) :
    p.countMatching pred = p.allCards.countP pred := by
  simp [PlayerPiles.countMatching, PlayerPiles.allCards, List.countP_append, Nat.add_assoc]

theorem removeCardById_none {cid : CardInstanceId} {xs : List CardInstance}
    (h : (removeCardById cid xs).1 = none) :
    (removeCardById cid xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      unfold removeCardById at h ⊢
      split at h
      · cases h
      · rename_i hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [ih h]

theorem removeCardById_some_perm {cid : CardInstanceId} {xs : List CardInstance} {c : CardInstance}
    (h : (removeCardById cid xs).1 = some c) :
    xs.Perm (c :: (removeCardById cid xs).2) ∧ c.instanceId = cid := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
      unfold removeCardById at h ⊢
      split at h
      · rename_i heq
        simp only [heq, ↓reduceIte]
        cases h
        exact ⟨List.Perm.refl _, beq_iff_eq.mp heq⟩
      · rename_i hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have ih' := ih h
        refine ⟨?_, ih'.2⟩
        exact (ih'.1.cons hd).trans (List.Perm.swap c hd _)

theorem removeCardById_some_length {cid : CardInstanceId} {xs : List CardInstance} {c : CardInstance}
    (h : (removeCardById cid xs).1 = some c) :
    (removeCardById cid xs).2.length + 1 = xs.length := by
  have hp := (removeCardById_some_perm h).1.length_eq
  simp only [List.length_cons] at hp
  omega

theorem insertIntoPileList_perm (pos : CardPilePosition) (c : CardInstance) (xs : List CardInstance) :
    (insertIntoPileList pos c xs).Perm (c :: xs) := by
  cases pos with
  | top => exact List.Perm.refl _
  | none => exact List.perm_append_singleton c xs
  | bottom => exact List.perm_append_singleton c xs
  | random => exact List.perm_append_singleton c xs

theorem insertIntoPileList_length (pos : CardPilePosition) (c : CardInstance) (xs : List CardInstance) :
    (insertIntoPileList pos c xs).length = xs.length + 1 := by
  cases pos <;> simp [insertIntoPileList]

private theorem setPile_getPile_perm (p : PlayerPiles) (pt : PileType) (cs : List CardInstance)
    (hCombat : pt.isCombatPile = true) :
    (p.setPile pt cs).allCards.Perm (cs ++ (p.setPile pt []).allCards) := by
  cases pt <;> try cases hCombat
  · -- draw
    simp only [PlayerPiles.setPile, PlayerPiles.allCards]
    have h1 : (p.hand ++ cs ++ p.discard ++ p.exhaust ++ p.play).Perm
              ((p.hand ++ cs) ++ (p.discard ++ p.exhaust ++ p.play)) := by
      simp only [List.append_assoc]; exact List.Perm.refl _
    have h2 : ((p.hand ++ cs) ++ (p.discard ++ p.exhaust ++ p.play)).Perm
              ((cs ++ p.hand) ++ (p.discard ++ p.exhaust ++ p.play)) :=
      List.Perm.append_right _ List.perm_append_comm
    have h3 : ((cs ++ p.hand) ++ (p.discard ++ p.exhaust ++ p.play)).Perm
              (cs ++ (p.hand ++ [] ++ p.discard ++ p.exhaust ++ p.play)) := by
      simp only [List.append_nil, List.append_assoc]; exact List.Perm.refl _
    exact h1.trans (h2.trans h3)
  · -- hand
    simp only [PlayerPiles.setPile, PlayerPiles.allCards, List.nil_append, List.append_assoc]
    exact List.Perm.refl _
  · -- discard
    simp only [PlayerPiles.setPile, PlayerPiles.allCards]
    have h1 : (p.hand ++ p.draw ++ cs ++ p.exhaust ++ p.play).Perm
              ((p.hand ++ p.draw ++ cs) ++ (p.exhaust ++ p.play)) := by
      simp only [List.append_assoc]; exact List.Perm.refl _
    have h2 : ((p.hand ++ p.draw ++ cs) ++ (p.exhaust ++ p.play)).Perm
              ((cs ++ (p.hand ++ p.draw)) ++ (p.exhaust ++ p.play)) := by
      apply List.Perm.append_right
      simpa only [List.append_assoc] using (List.perm_append_comm : ((p.hand ++ p.draw) ++ cs).Perm (cs ++ (p.hand ++ p.draw)))
    have h3 : ((cs ++ (p.hand ++ p.draw)) ++ (p.exhaust ++ p.play)).Perm
              (cs ++ (p.hand ++ p.draw ++ [] ++ p.exhaust ++ p.play)) := by
      simp only [List.append_nil, List.append_assoc]; exact List.Perm.refl _
    exact h1.trans (h2.trans h3)
  · -- exhaust
    simp only [PlayerPiles.setPile, PlayerPiles.allCards]
    have h1 : (p.hand ++ p.draw ++ p.discard ++ cs ++ p.play).Perm
              ((p.hand ++ p.draw ++ p.discard ++ cs) ++ p.play) := by
      simp only [List.append_assoc]; exact List.Perm.refl _
    have h2 : ((p.hand ++ p.draw ++ p.discard ++ cs) ++ p.play).Perm
              ((cs ++ (p.hand ++ p.draw ++ p.discard)) ++ p.play) := by
      apply List.Perm.append_right
      simpa only [List.append_assoc] using (List.perm_append_comm : ((p.hand ++ p.draw ++ p.discard) ++ cs).Perm (cs ++ (p.hand ++ p.draw ++ p.discard)))
    have h3 : ((cs ++ (p.hand ++ p.draw ++ p.discard)) ++ p.play).Perm
              (cs ++ (p.hand ++ p.draw ++ p.discard ++ [] ++ p.play)) := by
      simp only [List.append_nil, List.append_assoc]; exact List.Perm.refl _
    exact h1.trans (h2.trans h3)
  · -- play
    simp only [PlayerPiles.setPile, PlayerPiles.allCards]
    have h1 : (p.hand ++ p.draw ++ p.discard ++ p.exhaust ++ cs).Perm
              (cs ++ (p.hand ++ p.draw ++ p.discard ++ p.exhaust)) :=
      List.perm_append_comm
    simpa [List.append_nil, List.append_assoc] using h1

private theorem allCards_perm_of_setPile (p : PlayerPiles) (pt : PileType)
    (hCombat : pt.isCombatPile = true) :
    p.allCards.Perm (p.getPile pt ++ (p.setPile pt []).allCards) := by
  have h := setPile_getPile_perm p pt (p.getPile pt) hCombat
  have hid : p.setPile pt (p.getPile pt) = p := by
    cases pt <;> first | rfl | cases hCombat
  rw [hid] at h
  exact h

private theorem setPile_setPile_empty (p : PlayerPiles) (pt : PileType) (cs : List CardInstance) :
    (p.setPile pt cs).setPile pt [] = p.setPile pt [] := by
  cases pt <;> rfl

/-- Moving a card between combat piles preserves `totalCount`.
    Ref: `CardPileCmd.Add` + `RemoveFromCurrentPile`. -/
theorem moveCard_totalCount (piles : PlayerPiles) (cid : CardInstanceId) (destPile : PileType)
    (pos : CardPilePosition) (tr : CardInstance → CardInstance)
    (hDest : destPile.isCombatPile = true)
    (hFound : (moveCard piles cid destPile pos tr).2.isSome = true) :
    (moveCard piles cid destPile pos tr).1.totalCount = piles.totalCount := by
  unfold moveCard at hFound ⊢
  cases hFind : piles.findPileOf cid with
  | none => rw [hFind] at hFound
  | some srcPile =>
      rw [hFind] at hFound
      dsimp only at hFound ⊢
      cases hRem : (removeCardById cid (piles.getPile srcPile)).1 with
      | none => rw [hRem] at hFound
      | some card =>
          dsimp only
          have hSrcCombat : srcPile.isCombatPile = true := by
            unfold PlayerPiles.findPileOf at hFind
            split at hFind
            · cases hFind; rfl
            · split at hFind
              · cases hFind; rfl
              · split at hFind
                · cases hFind; rfl
                · split at hFind
                  · cases hFind; rfl
                  · split at hFind
                    · cases hFind; rfl
                    · cases hFind
          have hCond : (destPile == .none || destPile == .deck) = false := by
            cases destPile <;> first | rfl | cases hDest
          rw [hCond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hpSrc := (allCards_perm_of_setPile piles srcPile hSrcCombat).length_eq
          have hp1 := (setPile_getPile_perm piles srcPile (removeCardById cid (piles.getPile srcPile)).2 hSrcCombat).length_eq
          have hpDst := (allCards_perm_of_setPile (piles.setPile srcPile (removeCardById cid (piles.getPile srcPile)).2) destPile hDest).length_eq
          have hp2 := (setPile_getPile_perm (piles.setPile srcPile (removeCardById cid (piles.getPile srcPile)).2) destPile (insertIntoPileList pos (tr card) ((piles.setPile srcPile (removeCardById cid (piles.getPile srcPile)).2).getPile destPile)) hDest).length_eq
          have hRemLen := removeCardById_some_length hRem
          have hInsLen := insertIntoPileList_length pos (tr card) ((piles.setPile srcPile (removeCardById cid (piles.getPile srcPile)).2).getPile destPile)
          have hTotal : ∀ q : PlayerPiles, q.totalCount = q.allCards.length := by
            intro q; simp [PlayerPiles.totalCount, PlayerPiles.allCards, List.length_append, Nat.add_assoc]
          rw [hTotal, hTotal]
          simp only [List.length_append] at hpSrc hp1 hpDst hp2
          omega

theorem moveExistingCardToHand_totalCount (piles : PlayerPiles) (cid : CardInstanceId)
    (found : (moveExistingCardToHand piles cid).2.isSome = true) :
    (moveExistingCardToHand piles cid).1.totalCount = piles.totalCount := by
  by_cases room : piles.hand.length < PlayerPiles.maxCardsInHand
  · simp [moveExistingCardToHand, room] at found ⊢
    exact moveCard_totalCount piles cid .hand .bottom id rfl found
  · simp [moveExistingCardToHand, room] at found ⊢
    exact moveCard_totalCount piles cid .discard .bottom id rfl found

/-- Moving a card between combat piles with an ID-preserving transform preserves `CombatPileInvariant`. -/
theorem moveCard_preserves_invariant (piles : PlayerPiles) (cid : CardInstanceId) (destPile : PileType)
    (pos : CardPilePosition) (tr : CardInstance → CardInstance)
    (hId : ∀ c, (tr c).instanceId = c.instanceId)
    (hDest : destPile.isCombatPile = true)
    (hInv : CombatPileInvariant piles) :
    CombatPileInvariant (moveCard piles cid destPile pos tr).1 := by
  unfold CombatPileInvariant at *
  unfold moveCard
  cases hFind : piles.findPileOf cid with
  | none => exact hInv
  | some srcPile =>
      dsimp only
      cases hRem : (removeCardById cid (piles.getPile srcPile)).1 with
      | none => exact hInv
      | some card =>
          dsimp only
          have hSrcCombat : srcPile.isCombatPile = true := by
            unfold PlayerPiles.findPileOf at hFind
            split at hFind
            · cases hFind; rfl
            · split at hFind
              · cases hFind; rfl
              · split at hFind
                · cases hFind; rfl
                · split at hFind
                  · cases hFind; rfl
                  · split at hFind
                    · cases hFind; rfl
                    · cases hFind
          have hCond : (destPile == .none || destPile == .deck) = false := by
            cases destPile <;> first | rfl | cases hDest
          rw [hCond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          let piles1 := piles.setPile srcPile (removeCardById cid (piles.getPile srcPile)).2
          let dstList := insertIntoPileList pos (tr card) (piles1.getPile destPile)
          have hpSrc := allCards_perm_of_setPile piles srcPile hSrcCombat
          have hp1 := setPile_getPile_perm piles srcPile (removeCardById cid (piles.getPile srcPile)).2 hSrcCombat
          have hpRem := (removeCardById_some_perm hRem).1
          -- piles.allCards ~ card :: piles1.allCards
          have hCardPiles1 : piles.allCards.Perm (card :: piles1.allCards) := by
            have ha := hpSrc.trans (List.Perm.append_right _ hpRem)
            have hb : (card :: (removeCardById cid (piles.getPile srcPile)).2 ++ (piles.setPile srcPile []).allCards).Perm
                      (card :: piles1.allCards) := by
              change (card :: ((removeCardById cid (piles.getPile srcPile)).2 ++ (piles.setPile srcPile []).allCards)).Perm (card :: piles1.allCards)
              exact List.Perm.cons card hp1.symm
            exact ha.trans hb
          have hpDst := allCards_perm_of_setPile piles1 destPile hDest
          have hp2 := setPile_getPile_perm piles1 destPile dstList hDest
          have hInsPerm := insertIntoPileList_perm pos (tr card) (piles1.getPile destPile)
          have hpOut : (piles1.setPile destPile dstList).allCards.Perm (tr card :: piles1.allCards) := by
            have hA := hp2.trans (List.Perm.append_right _ hInsPerm)
            have hB : ((tr card :: piles1.getPile destPile) ++ (piles1.setPile destPile []).allCards).Perm
                      (tr card :: piles1.allCards) :=
              List.Perm.cons (tr card) hpDst.symm
            exact hA.trans hB
          have hIdsIn : (piles.allCards.map (·.instanceId)).Perm (card.instanceId :: piles1.allCards.map (·.instanceId)) :=
            hCardPiles1.map (·.instanceId)
          have hIdsOut : ((piles1.setPile destPile dstList).allCards.map (·.instanceId)).Perm
              ((tr card).instanceId :: piles1.allCards.map (·.instanceId)) :=
            hpOut.map (·.instanceId)
          rw [hId card] at hIdsOut
          have hNodupMid : (card.instanceId :: piles1.allCards.map (·.instanceId)).Nodup :=
            hIdsIn.nodup_iff.mp hInv
          exact hIdsOut.nodup_iff.mpr hNodupMid

/-- Shuffling discard into draw preserves total combat card count and `CombatPileInvariant`.
    Ref: `CardPileCmd.Shuffle`. -/
theorem shuffleDiscardIntoDraw_totalCount (piles : PlayerPiles) (rng : Rng) (stable : Bool := false) :
    (shuffleDiscardIntoDraw piles rng stable).1.totalCount = piles.totalCount := by
  cases stable <;> simp [shuffleDiscardIntoDraw, PlayerPiles.totalCount, Rng.unstableShuffle_length] <;> omega

theorem shuffleDiscardIntoDraw_preserves_invariant (piles : PlayerPiles) (rng : Rng)
    (hInv : CombatPileInvariant piles) :
    CombatPileInvariant (shuffleDiscardIntoDraw piles rng).1 := by
  unfold CombatPileInvariant shuffleDiscardIntoDraw PlayerPiles.allCards at *
  dsimp only
  have hShuf := Rng.unstableShuffle_perm (piles.draw ++ piles.discard) rng
  have hAllPerm :
      (piles.hand ++ (Rng.unstableShuffle (piles.draw ++ piles.discard) rng).1 ++ [] ++ piles.exhaust ++ piles.play).Perm
      (piles.hand ++ piles.draw ++ piles.discard ++ piles.exhaust ++ piles.play) := by
    have hMid := List.Perm.append_right (piles.exhaust ++ piles.play) hShuf
    have hLeft := List.Perm.append_left piles.hand hMid
    simpa only [List.append_nil, List.append_assoc] using hLeft
  exact (hAllPerm.map (·.instanceId)).nodup_iff.mpr hInv

/-- Population creates one combat instance per deck card, linking in original deck order. -/
theorem cloneDeckForCombat_preserves_deck (player : Player) (baseId : Nat) :
    (cloneDeckForCombat player baseId).1.draw.length = player.deck.length ∧
    (cloneDeckForCombat player baseId).1.hand = [] ∧
    (cloneDeckForCombat player baseId).1.discard = [] ∧
    (cloneDeckForCombat player baseId).1.exhaust = [] ∧
    (cloneDeckForCombat player baseId).1.play = [] := by
  simp [cloneDeckForCombat]

/-- An ordinary clone preserves the attached enchantment, not its link to a permanent card. -/
theorem combatClone_keeps_enchantment_without_deckVersion (cs : CombatState)
    (card : CardInstance) (cost : Option Int) :
    let clone := (allocCombatCardClone cs card cost).1
    clone.enchantment = card.enchantment ∧ clone.deckVersionId = none :=
  ⟨rfl, rfl⟩

/-- A free play does not discard older star modifiers that survive the corresponding expiry event. -/
theorem freeCardCleanup_preserves_older_star_costs (card : CardInstance) :
    card.setToFreeThisTurn.endOfTurnCleanup.temporaryStarCosts = card.endOfTurnCleanup.temporaryStarCosts ∧
    card.setToFreeThisTurn.afterCardPlayedCleanup.temporaryStarCosts = card.afterCardPlayedCleanup.temporaryStarCosts :=
  ⟨rfl, rfl⟩

/-- If `canPlay` succeeds, `checkResourcesFor` guarantees `energy` and `stars` never underflow.
    Ref: `CardModel.CanPlay` & `CardModel.SpendResources`. -/
theorem canPlay_implies_sufficient_resources (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (card : CardInstance) (autoPlay : AutoPlayType)
    (modSubscribers : List (ModId × ModelId))
    (player : Player) (pcs : PlayerCombatState)
    (hFind : cs.findPlayer pid = some player)
    (hPcs : player.combatState = some pcs)
    (hCan : (canPlay cs reg pid card autoPlay modSubscribers).1 = true) :
    let eCost : Int :=
      if card.energyCost.costsX then (pcs.energy : Int)
      else effectiveEnergyCost cs reg card modSubscribers
    let sCost : Int := effectiveStarCost cs reg pcs card modSubscribers
    let excessWithStars := shouldPayExcessEnergyCostWithStars cs reg player modSubscribers
    let (eReq, sReq, _) := pcs.checkResourcesFor eCost sCost excessWithStars
    eReq ≤ pcs.energy ∧ sReq ≤ pcs.stars := by
  unfold canPlay at hCan
  rw [hFind] at hCan
  dsimp only at hCan
  rw [hPcs] at hCan
  dsimp only at hCan
  unfold UnplayableReason.isPlayable UnplayableReason.none at hCan
  have heq := beq_iff_eq.mp hCan
  dsimp only at heq ⊢
  injection heq with _ _ _ hE hS _
  simp only [PlayerCombatState.checkResourcesFor] at hE hS ⊢
  constructor
  · exact Nat.le_of_not_gt (fun h => by rw [decide_eq_true h] at hE; cases hE)
  · exact Nat.le_of_not_gt (fun h => by rw [decide_eq_true h] at hS; cases hS)

/-- `CanonicalModel` can never be marked mutable; cloning via `.toMutable` produces a distinct `MutableModel`
    preserving `modelId`. Ref: `AbstractModel.IsCanonical` / `ToMutable`. -/
theorem canonicalModel_toMutable_preserves_id {α : Type} (c : CanonicalModel α) :
    c.isCanonical = true ∧
    c.isMutable = false ∧
    c.toMutable.isMutable = true ∧
    c.toMutable.isCanonical = false ∧
    c.toMutable.modelId = c.modelId := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Closing combat prevents both the pile move and all after-exhaust effects. -/
theorem exhaustCard_stopped_noop (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (cid : CardInstanceId) (ethereal : Bool)
    (mods : List (ModId × ModelId))
    (h : cs.isInProgress = false ∨ isCombatEnding cs reg mods = true) :
    exhaustCard cs reg pid cid ethereal mods = (cs, none) := by
  rcases h with stopped | ending
  · simp [exhaustCard, stopped]
  · simp [exhaustCard, ending]

/-- With no combat piles to receive the card, finalization cannot move it or advance RNG. -/
theorem movePlayedCard_missing_combat_noop (cs : CombatState) (reg : BehaviorRegistry) (play : CardPlay)
    (subs : List (ModId × ModelId))
    (h : (cs.findPlayer play.playerId).bind (·.combatState) = none) :
    movePlayedCard cs reg play subs = (cs, none) := by
  simp [movePlayedCard, h]

/-- A completed play cannot fire observers after the combat stopped. -/
theorem dispatchAfterCardPlayed_stopped_noop (cs : CombatState) (reg : BehaviorRegistry)
    (card : CardInstance) (play : CardPlay) (mods : List (ModId × ModelId))
    (h : cs.isInProgress = false) :
    dispatchAfterCardPlayed cs reg card play mods = .ok cs := by
  simp [dispatchAfterCardPlayed, h] <;> rfl

/-- A generation event contributes only to its creator and for its own card model. -/
theorem countGeneratedCards_record (cs : CombatState) (model newModel : ModelId)
    (player : PlayerId) (creator : Option PlayerId) :
    (cs.recordHistory (.cardGenerated cs.roundNumber cs.currentSide newModel creator)).countGeneratedCards player (some model) =
      cs.countGeneratedCards player (some model) + if creator == some player && model == newModel then 1 else 0 := by
  simp [CombatState.recordHistory, CombatState.countGeneratedCards, Array.countP_push]

/-- A turn stamp cannot match after a tracked player advances an extra turn,
    even when the global round and side have not changed. -/
theorem matchesTurnStamp_player_turn_changed (cs : CombatState) (stamp : CombatTurnStamp)
    (pid : PlayerId) (old : Nat) (pcs : PlayerCombatState)
    (hRound : cs.roundNumber = stamp.round) (hSide : cs.currentSide = stamp.side)
    (hMember : (pid, old) ∈ stamp.playerTurns)
    (hState : (cs.findPlayer pid).bind (·.combatState) = some pcs) (hChanged : pcs.turnNumber ≠ old) :
    cs.matchesTurnStamp stamp = false := by
  cases h : cs.matchesTurnStamp stamp with
  | false => rfl
  | true =>
      have hTurns : stamp.playerTurns.all (fun (p, t) =>
          ((cs.findPlayer p).bind (·.combatState)).any (·.turnNumber == t)) = true := by
        simpa [CombatState.matchesTurnStamp, hRound, hSide] using h
      have hMatch := List.all_eq_true.mp hTurns (pid, old) hMember
      simp [hState, hChanged] at hMatch

/-- Cards always carry the actual star payment into their effect, including a new zero payment. -/
theorem capturePayments_lastStarsSpent (card : CardInstance) (energy stars : Nat) :
    (card.capturePayments energy stars).lastStarsSpent = stars := by
  by_cases h : card.lastStarsSpent = stars <;>
    simp [CardInstance.capturePayments, h] <;> split <;> simp [h]

/-- A combat clone gets the next ID and copies upgrade and local costs.
    Its permanent deck reference and one-shot exhaust flag are cleared. -/
theorem allocCombatCardClone_preserves_card (cs : CombatState) (card : CardInstance) :
    allocCombatCardClone cs card =
      ({ card with instanceId := cs.nextInstanceId, deckVersionId := none, exhaustOnNextPlay := false },
       { cs with nextInstanceId := cs.nextInstanceId + 1 }) := rfl

theorem unexhaustedCardIds_exhaust_irrelevant (p : PlayerPiles) (pred : CardInstance → Bool)
    (cards : List CardInstance) :
    ({ p with exhaust := cards } : PlayerPiles).unexhaustedCardIds pred =
      p.unexhaustedCardIds pred := rfl

/-- Turn cleanup drops only temporary Sly; the canonical keyword remains. -/
theorem isSlyAfterTurnCleanup (card : CardInstance) :
    card.endOfTurnCleanup.isSlyThisTurn = card.hasKeyword .sly := rfl

/-- A ready arrow can change only the default discard result, not an exhaust or removal. -/
theorem trickShot_preserves_nonDiscard (cs : CombatState) (play : CardPlay)
    (h : play.resultPile ≠ .discard) :
    (vanillaBehaviorRegistry cs (ModelId.mkCard "TRICK_SHOT")).getCardPlayResultLocation cs play = (cs, play) := by
  change (if play.resultPile == .discard &&
    ((cs.findPlayer play.playerId).bind (·.combatState)).any (·.arrows.any ArrowSlot.isAvailable)
    then (cs, { play with resultPile := .hand }) else (cs, play)) = (cs, play)
  simp [h]

/-- Even when distinct saved properties compare equal, a return consumes exactly
    one snapshot and synchronizes the relic display with the remaining count. -/
theorem removeStoredCard_consumes_one (relic : RelicInstance) (chosen : CardInstance)
    (present : chosen ∈ relic.storedCards) :
    let next := Sts2Model.Run.removeStoredCard relic chosen
    next.storedCards.length + 1 = relic.storedCards.length ∧
      next.counter = Int.ofNat next.storedCards.length := by
  refine ⟨?_, rfl⟩
  simp only [Sts2Model.Run.removeStoredCard]
  rw [List.length_eraseP_of_mem present]
  · have := List.length_pos_of_mem present
    omega
  · simp

end Sts2Proofs
