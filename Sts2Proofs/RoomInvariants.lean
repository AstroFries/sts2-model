/-
  Room action invariants moved out of `Sts2Model.Run.RoomActions`
  to keep `Sts2Model` strictly acyclic and free of proof dependencies.
-/
import Sts2Model.Run.Rooms
import Sts2Model.Content.Relics.Run
import Sts2Proofs.CardPiles
import Sts2Model.Content.Encounters.SeededRun

namespace Sts2Proofs

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Run Sts2Model.Content

private theorem mixedClassGroup_length {spec : CardUpgradeLookup}
    {pools : List (List RewardCardCandidate)} {act : Nat} {odds : CardRarityOddsF32}
    {rng next : Rng} {cards : List CardInstance}
    {finish : RolledRewardCard → Rng → Except String (CardInstance × Rng)}
    (h : rollMixedClassRewards.group spec act odds finish pools rng = .ok (cards, next)) :
    cards.length = 3 := by
  simp only [rollMixedClassRewards.group, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  rfl

/-- A successful pickup cannot leave a partial group or omit the second choice. -/
theorem rollMixedClassRewards_shape {spec : CardUpgradeLookup}
    {pools : List (List RewardCardCandidate)} {act : Nat} {odds : CardRarityOddsF32}
    {nc rewards nc' rewards' : Rng} {groups : List (List CardInstance)}
    {finish : RolledRewardCard → Rng → Except String (CardInstance × Rng)}
    (h : rollMixedClassRewards spec pools act odds nc rewards finish = .ok (groups, nc', rewards')) :
    groups.map List.length = [3, 3] := by
  simp only [rollMixedClassRewards, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i a ha
    obtain ⟨first, mid⟩ := a
    split at h
    · cases h
    · rename_i b hb
      obtain ⟨second, finalRng⟩ := b
      cases h
      simp only [List.map_cons, List.map_nil, mixedClassGroup_length ha, mixedClassGroup_length hb]

/-- Only the two child seeds come from NonCombatGeneration, irrespective of
    the number of classes or the rarity and upgrade rolls on Rewards. -/
theorem rollMixedClassRewards_nonCombat {spec : CardUpgradeLookup}
    {pools : List (List RewardCardCandidate)} {act : Nat} {odds : CardRarityOddsF32}
    {nc rewards nc' rewards' : Rng} {groups : List (List CardInstance)}
    {finish : RolledRewardCard → Rng → Except String (CardInstance × Rng)}
    (h : rollMixedClassRewards spec pools act odds nc rewards finish = .ok (groups, nc', rewards')) :
    nc' = nc.nextULong.2.nextULong.2 ∧ nc'.counter = nc.counter + 2 := by
  simp only [rollMixedClassRewards, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  exact ⟨rfl, rfl⟩

private theorem rollPotionCandidate_mem {pool : List RewardPotionCandidate}
    {rng next : Rng} {picked : RewardPotionCandidate}
    (h : rollPotionCandidate pool rng = .ok (picked, next)) : picked ∈ pool := by
  unfold rollPotionCandidate at h
  split at h
  dsimp only at h
  split at h
  · cases h
    exact (List.mem_filter.mp (List.getElem_mem _)).1
  · cases h

private theorem rollDistinctPotions_go_spec {pool result : List RewardPotionCandidate}
    {count : Nat} {rng next : Rng}
    (h : rollDistinctPotions.go pool count rng = .ok (result, next)) :
    result.length = count ∧ result ⊆ pool ∧ (result.map RewardPotionCandidate.modelId).Nodup := by
  induction count generalizing pool rng result with
  | zero =>
    rw [rollDistinctPotions.go] at h
    cases h
    simp
  | succ n ih =>
    rw [rollDistinctPotions.go] at h
    cases hp : rollPotionCandidate pool rng with
    | error err => rw [hp] at h; cases h
    | ok pair =>
      obtain ⟨picked, afterPick⟩ := pair
      simp only [hp, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · rename_i pair hr
        obtain ⟨rest, finalRng⟩ := pair
        cases h
        obtain ⟨hlen, hsub, hnodup⟩ := ih hr
        have remaining (p : RewardPotionCandidate) (hm : p ∈ rest) :
            p ∈ pool ∧ p.modelId ≠ picked.modelId := by
          have hs := hsub hm
          split at hs
          · have : rest = [] := List.length_eq_zero_iff.mp (by omega)
            simp [this] at hm
          · simpa using hs
        refine ⟨by simp [hlen], ?_, List.nodup_cons.mpr ⟨?_, hnodup⟩⟩
        · intro p hm
          rcases List.mem_cons.mp hm with rfl | ht
          · exact rollPotionCandidate_mem hp
          · exact (remaining p ht).1
        · intro hm
          obtain ⟨p, ht, heq⟩ := List.mem_map.mp hm
          exact (remaining p ht).2 heq

theorem rollDistinctPotions_length {pool result : List RewardPotionCandidate}
    {count : Nat} {rng next : Rng}
    (h : rollDistinctPotions pool count rng = .ok (result, next)) :
    result.length = count := by
  unfold rollDistinctPotions at h
  split at h
  · exact (rollDistinctPotions_go_spec h).1
  · cases h

theorem rollDistinctPotions_subset {pool result : List RewardPotionCandidate}
    {count : Nat} {rng next : Rng}
    (h : rollDistinctPotions pool count rng = .ok (result, next)) :
    result ⊆ pool := by
  unfold rollDistinctPotions at h
  split at h
  · exact (rollDistinctPotions_go_spec h).2.1
  · cases h

theorem rollDistinctPotions_nodup {pool result : List RewardPotionCandidate}
    {count : Nat} {rng next : Rng}
    (h : rollDistinctPotions pool count rng = .ok (result, next)) :
    (result.map RewardPotionCandidate.modelId).Nodup := by
  unfold rollDistinctPotions at h
  split at h
  · exact (rollDistinctPotions_go_spec h).2.2
  · cases h

/-- At Weary Traveler a reset visit leaves exactly one fifth of max HP missing,
    rounded up, independently of the incoming HP. -/
theorem ancient_reset_missing_hp (spec : AncientSpec) (asc hp cap : Nat)
    (reset : spec.resetHpBeforeHeal = true) (weary : 2 ≤ asc) :
    cap - spec.entryHp asc hp cap = (cap + 4) / 5 := by
  simp [AncientSpec.entryHp, reset, ancientEntryHp, Nat.not_lt.mpr weary]
  omega

/-- Keeping existing HP cannot make the player worse off than resetting it. -/
theorem ancient_entry_hp_bounds (spec : AncientSpec) (asc hp cap : Nat) :
    cap * 4 / 5 ≤ spec.entryHp asc hp cap ∧ spec.entryHp asc hp cap ≤ cap := by
  constructor
  · unfold AncientSpec.entryHp ancientEntryHp
    split <;> omega
  · exact ancientEntryHp_le_maxHp _ _ _

theorem merchantRemovalPrice_step (ascension times : Nat) :
    merchantRemovalPrice ascension (times + 1) =
      merchantRemovalPrice ascension times + (if ascension ≥ 6 then 50 else 25) := by
  by_cases h : ascension ≥ 6 <;> simp [merchantRemovalPrice, h, Nat.mul_add, Nat.add_assoc]

theorem removeMerchantCard_used (p : Player) (stock : MerchantStock) (cid : CardInstanceId)
    (ascension times gold : Nat) (h : stock.removalUsed = true) :
    removeMerchantCard p stock cid ascension times gold = .error "merchant removal already used" := by
  simp [removeMerchantCard, h]

theorem removeMerchantCard_insufficientGold (p : Player) (stock : MerchantStock) (cid : CardInstanceId)
    (ascension times gold : Nat) (unused : stock.removalUsed = false)
    (short : gold < merchantRemovalPrice ascension times) :
    removeMerchantCard p stock cid ascension times gold = .error "insufficient gold for merchant removal" := by
  simp [removeMerchantCard, unused, short]

theorem restSiteBaseHeal_le_maxHp (hp maxHp : Nat) : restSiteBaseHeal hp maxHp ≤ maxHp :=
  Nat.min_le_right _ _

private theorem upgradeCard_keeps_id (spec : CardUpgradeLookup) {card upgraded : CardInstance}
    (h : Sts2Model.Command.upgradeCardWith spec card = .ok upgraded) : upgraded.instanceId = card.instanceId := by
  simp only [Sts2Model.Command.upgradeCardWith, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h <;> first | rfl | exact congrArg Prod.fst (Sts2Proofs.upgradeProgram_preserves_card_identity _ _)

private theorem smithDeckCard_keeps_id (spec : CardUpgradeLookup) (card : CardInstance) (result : Option CardInstance)
    (h : smithDeckCard spec card = .ok result) :
    ∃ edited, result = some edited ∧ edited.instanceId = card.instanceId := by
  unfold smithDeckCard at h
  split at h
  · cases hc : Sts2Model.Command.upgradeCardWith spec card with
    | error err => rw [hc] at h; cases h
    | ok upgraded =>
        rw [hc] at h
        cases h
        exact ⟨upgraded, rfl, upgradeCard_keeps_id spec hc⟩
  · cases h

private theorem editDeckCard_keeps_ids (cid : CardInstanceId)
    (update : CardInstance → Except String (Option CardInstance))
    (keepId : ∀ card result, update card = .ok result →
      ∃ edited, result = some edited ∧ edited.instanceId = card.instanceId)
    (deck : List CardInstance) {editedDeck : List CardInstance}
    (h : editDeckCard cid update deck = .ok editedDeck) :
    editedDeck.map CardInstance.instanceId = deck.map CardInstance.instanceId := by
  induction deck generalizing editedDeck with
  | nil => simp [editDeckCard] at h
  | cons card cards ih =>
      rw [editDeckCard] at h
      split at h
      · cases hu : update card with
        | error err => rw [hu] at h; cases h
        | ok result =>
            obtain ⟨edited, hr, hid⟩ := keepId card result hu
            rw [hu, hr] at h
            cases h
            simp [hid]
      · cases ht : editDeckCard cid update cards with
        | error err => rw [ht] at h; cases h
        | ok tail =>
            rw [ht] at h
            cases h
            simp [ih ht]

/-- Smithing changes neither the permanent IDs nor their deck order. -/
theorem smithRestSiteCard_keeps_ids (spec : CardUpgradeLookup) (p p' : Player) (cid : CardInstanceId)
    (h : smithRestSiteCard spec p cid = .ok p') :
    p'.deck.map CardInstance.instanceId = p.deck.map CardInstance.instanceId := by
  cases hd : editDeckCard cid (smithDeckCard spec) p.deck with
  | error err => rw [smithRestSiteCard, hd] at h; cases h
  | ok deck =>
      rw [smithRestSiteCard, hd] at h
      cases h
      exact editDeckCard_keeps_ids cid (smithDeckCard spec) (smithDeckCard_keeps_id spec) p.deck hd

theorem restSiteHealWithRelics_le_maxHp (runRelics : RunRelicRegistry) (p : Player) (hp maxHp : Nat) :
    restSiteHealWithRelics runRelics p hp maxHp ≤ maxHp := by
  unfold restSiteHealWithRelics
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem membershipCard_and_courier_discount_stack (p : Player) (base : Nat)
    (hActive : p.isActiveForHooks = true)
    (hRelics : p.relics =
      [{ modelId := ModelId.mkRelic "MEMBERSHIP_CARD", isMelted := false },
       { modelId := ModelId.mkRelic "THE_COURIER", isMelted := false }]) :
    effectiveMerchantPrice vanillaRunRelicRegistry p base =
      (((Dec.ofNat base).mul (Dec.ofScaled 5 1)).mul (Dec.ofScaled 8 1)).truncate.toNat := by
  have hMem : (vanillaRunRelicRegistry (ModelId.mkRelic "MEMBERSHIP_CARD")).merchantPriceMultiplier =
      Dec.ofScaled 5 1 := by decide
  have hCour : (vanillaRunRelicRegistry (ModelId.mkRelic "THE_COURIER")).merchantPriceMultiplier =
      Dec.ofScaled 8 1 := by decide
  simp [effectiveMerchantPrice, hActive, hRelics, hMem, hCour]

theorem obtainRunRelicWithHp_gainMaxHp_bounds (runRelics : RunRelicRegistry) (nav nextNav : RunNavigationState)
    (hp maxHp nextHp nextMaxHp delta : Nat) (healFull : Bool) (rarity : RelicRarity)
    (pid : PlayerId) (mid : ModelId)
    (hRarity : (runRelics mid).rarity = some rarity)
    (hPickup : (runRelics mid).pickup = .gainMaxHp delta healFull)
    (hOk : obtainRunRelicWithHp runRelics nav hp maxHp pid mid none = .ok (nextNav, nextHp, nextMaxHp)) :
    nextMaxHp = maxHp + delta ∧ nextHp ≤ nextMaxHp ∧ (hp = 0 → nextHp = 0) := by
  unfold obtainRunRelicWithHp obtainRunRelicWithState at hOk
  cases hOwner : nav.runState.players.find? (·.playerId == pid) with
  | none =>
      simp [Except.map, hRarity, hPickup, hOwner] at hOk
  | some owner =>
      simp only [Except.map, hRarity, hPickup, hOwner, bind, Except.bind, pure, Except.pure,
        Option.isNone_none, ↓reduceIte] at hOk
      cases hOk
      cases hp with
      | zero => simp
      | succ hp' => cases healFull <;> simp <;> omega

theorem juzuBracelet_blocks_monster_and_elite (p : Player) (r : RelicInstance)
    (base : List RoomType) (hActive : p.isActiveForHooks = true)
    (hMem : r ∈ p.relics) (hNotMelted : r.isMelted = false)
    (hId : r.modelId = ModelId.mkRelic "JUZU_BRACELET") :
    RoomType.monster ∈ effectiveUnknownRoomBlacklist vanillaRunRelicRegistry [p] base ∧
    RoomType.elite ∈ effectiveUnknownRoomBlacklist vanillaRunRelicRegistry [p] base := by
  have hJuzu : (vanillaRunRelicRegistry (ModelId.mkRelic "JUZU_BRACELET")).unknownRoomBlacklist =
      [.monster, .elite] := by decide
  have hSub : ∀ {acc : List RoomType} {xs : List RelicInstance},
      r ∈ xs → r.isMelted = false → r.modelId = ModelId.mkRelic "JUZU_BRACELET" →
      RoomType.monster ∈ xs.foldl (fun inner x =>
        if x.isMelted then inner else inner ++ (vanillaRunRelicRegistry x.modelId).unknownRoomBlacklist) acc ∧
      RoomType.elite ∈ xs.foldl (fun inner x =>
        if x.isMelted then inner else inner ++ (vanillaRunRelicRegistry x.modelId).unknownRoomBlacklist) acc := by
    intro acc xs hIn hNM hMid
    induction xs generalizing acc with
    | nil => cases hIn
    | cons x tx ih =>
        rcases List.mem_cons.mp hIn with rfl | hTail
        · simp only [List.foldl_cons, hNM, Bool.false_eq_true, ↓reduceIte, hMid, hJuzu]
          have hAccMon : RoomType.monster ∈ acc ++ [RoomType.monster, RoomType.elite] := by simp
          have hAccEl : RoomType.elite ∈ acc ++ [RoomType.monster, RoomType.elite] := by simp
          have hMono : ∀ (ys : List RelicInstance) (init : List RoomType) (rt : RoomType),
              rt ∈ init →
              rt ∈ ys.foldl (fun inner y =>
                if y.isMelted then inner else inner ++ (vanillaRunRelicRegistry y.modelId).unknownRoomBlacklist) init := by
            intro ys
            induction ys with
            | nil => intro init rt h; exact h
            | cons y ys' ihy =>
                intro init rt h
                apply ihy
                dsimp only
                split <;> simp [h]
          exact ⟨hMono tx _ _ hAccMon, hMono tx _ _ hAccEl⟩
        · exact ih hTail
  simp only [effectiveUnknownRoomBlacklist, List.foldl_cons, List.foldl_nil, hActive,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply List.foldlRecOn (motive := fun xs => RoomType.monster ∈ xs ∧ RoomType.elite ∈ xs)
  · exact hSub hMem hNotMelted hId
  · intro acc h card _
    split
    · split
      · exact ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2⟩
      · exact h
    · exact h

theorem bowlerHat_and_dragonFruit_gold_gain (p : Player) (amount currentHp maxHp : Nat)
    (hActive : p.isActiveForHooks = true)
    (hRelics : p.relics =
      [{ modelId := ModelId.mkRelic "BOWLER_HAT", isMelted := false },
       { modelId := ModelId.mkRelic "DRAGON_FRUIT", isMelted := false }])
    (hAmt : 0 < amount) (hHp : 0 < currentHp) :
    applyRunGoldGain vanillaRunRelicRegistry p amount currentHp maxHp =
      (((Dec.ofNat amount).mul (Dec.ofScaled 125 2)).truncate.toNat,
       min (maxHp + 1) (currentHp + 1), maxHp + 1) := by
  have hBowlMul : (vanillaRunRelicRegistry (ModelId.mkRelic "BOWLER_HAT")).goldGainMultiplier =
      Dec.ofScaled 125 2 := by decide
  have hBowlHp : (vanillaRunRelicRegistry (ModelId.mkRelic "BOWLER_HAT")).afterGoldGainedMaxHp = 0 := by decide
  have hDragMul : (vanillaRunRelicRegistry (ModelId.mkRelic "DRAGON_FRUIT")).goldGainMultiplier =
      Dec.one := by decide
  have hDragHp : (vanillaRunRelicRegistry (ModelId.mkRelic "DRAGON_FRUIT")).afterGoldGainedMaxHp = 1 := by decide
  have hPos : Dec.zero < (Dec.ofNat amount).mul (Dec.ofScaled 125 2) := by
    have hPow : Dec.pow10 2 = 100 := by decide
    have hPow0 : Dec.pow10 0 = 1 := by decide
    change (Dec.zero.mantissa : Int) * Dec.pow10 2 <
      ((amount : Int) * 125) * Dec.pow10 0
    rw [hPow, hPow0]
    simp [Dec.zero]
    omega
  have hMulOne : ((Dec.ofNat amount).mul (Dec.ofScaled 125 2)).mul Dec.one =
      (Dec.ofNat amount).mul (Dec.ofScaled 125 2) := by
    simp [Dec.mul, Dec.one]
  have hNe : (currentHp == 0) = false := by
    cases currentHp with
    | zero => omega
    | succ _ => rfl
  simp only [applyRunGoldGain, applyRunGoldGainDec, hActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hRelics, List.foldl_cons, List.foldl_nil, hBowlMul, hDragMul, hBowlHp, hDragHp,
    Nat.zero_add, hMulOne, hPos, decide_true, Bool.not_true, ↓reduceIte, hNe]

theorem miniatureTent_keeps_remaining_rest_options (p : Player) (r : RelicInstance)
    (hActive : p.isActiveForHooks = true) (hMem : r ∈ p.relics) (hNotMelted : r.isMelted = false)
    (hId : r.modelId = ModelId.mkRelic "MINIATURE_TENT") :
    shouldDisableRemainingRestSiteOptions vanillaRunRelicRegistry p = false := by
  have hTent : (vanillaRunRelicRegistry (ModelId.mkRelic "MINIATURE_TENT")).keepRemainingRestSiteOptions =
      true := by decide
  have hAny : p.relics.any (fun x => !x.isMelted && (vanillaRunRelicRegistry x.modelId).keepRemainingRestSiteOptions) =
      true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, by simp [hNotMelted, hId, hTent]⟩
  simp [shouldDisableRemainingRestSiteOptions, hActive, hAny]

theorem girya_lift_bounded_by_three (p : Player) (r : RelicInstance)
    (hActive : p.isActiveForHooks = true) (hRelics : p.relics = [r])
    (hId : r.modelId = ModelId.mkRelic "GIRYA")
    (hMax : 3 ≤ r.internalData.getNatD InternalKey.giryaLifts 0) :
    liftRestSiteRelic vanillaRunRelicRegistry p = .error "rest site lift option is not available" := by
  have hGirya : (vanillaRunRelicRegistry (ModelId.mkRelic "GIRYA")).restSiteLiftMax =
      some (3, InternalKey.giryaLifts) := by decide
  have hNotLt : ¬ r.internalData.getNatD InternalKey.giryaLifts 0 < 3 := Nat.not_lt.mpr hMax
  unfold liftRestSiteRelic
  cases hMelted : r.isMelted <;>
    simp [hActive, hRelics, hId, hGirya, hMelted, hNotLt, List.findIdx?, List.findIdx?.go] <;>
    rfl

-- ============================================================================
-- Act Room Drawing & Encounter Bag Invariants
-- ============================================================================

theorem swapToOrCreateAtIndex_length {α : Type} [BEq α]
    (xs : List α) (target : α) (desiredIndex : Nat) :
    (swapToOrCreateAtIndex xs target desiredIndex).length = xs.length := by
  unfold swapToOrCreateAtIndex
  split
  · cases xs.findIdx? (· == target) with
    | none => simp [List.length_set]
    | some pos =>
        dsimp only
        split <;> simp [List.length_set]
  · rfl

theorem swapToOrCreateAtIndex_places_target {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (target : α) (desiredIndex : Nat) (hIdx : desiredIndex < xs.length) :
    (swapToOrCreateAtIndex xs target desiredIndex)[desiredIndex]? = some target := by
  unfold swapToOrCreateAtIndex
  simp only [hIdx, ↓reduceDIte]
  cases hFind : xs.findIdx? (· == target) with
  | none =>
      simp [hIdx]
  | some pos =>
      obtain ⟨hPos, hEqBool, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hFind
      have hTarget : xs[pos] = target := beq_iff_eq.mp hEqBool
      dsimp only
      simp only [hPos, ↓reduceDIte]
      by_cases hSame : pos = desiredIndex
      · subst hSame
        simp [hPos, hTarget]
      · simp [hIdx, hTarget, List.getElem_set_ne hSame]

private theorem foldl_swap_length {α : Type} [BEq α]
    (overrides : List (Nat × α)) (xs : List α) :
    (overrides.foldl (fun acc (idx, t) => swapToOrCreateAtIndex acc t idx) xs).length = xs.length := by
  induction overrides generalizing xs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      rw [ih, swapToOrCreateAtIndex_length]

private theorem grabBag_foldl_add_length {α : Type}
    (xs : List α) (b : GrabBag α) :
    (xs.foldl (fun acc x => acc.add x 1.0) b).entries.length = b.entries.length + xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp only [GrabBag.add, List.length_append, List.length_cons, List.length_nil]
      omega

theorem grabBag_ofUniformList_nonempty {α : Type} {xs : List α} (h : xs ≠ []) :
    (GrabBag.ofUniformList xs).entries ≠ [] := by
  have hLen := grabBag_foldl_add_length xs GrabBag.empty
  change (GrabBag.ofUniformList xs).entries.length = 0 + xs.length at hLen
  intro hEmpty
  rw [hEmpty] at hLen
  cases xs with
  | nil => contradiction
  | cons _ _ => simp at hLen

private theorem scanWeightIdx_lt {α : Type} (target : Float) :
    ∀ (xs : List (α × Float)) (acc : Float) (start idx : Nat),
      GrabBag.scanWeightIdx target xs acc start = some idx →
      idx < start + xs.length
  | [], _, _, _, h => by simp [GrabBag.scanWeightIdx] at h
  | (_, w) :: rest, acc, start, idx, h => by
      unfold GrabBag.scanWeightIdx at h
      dsimp only at h
      split at h
      · cases h; simp
      · have ih := scanWeightIdx_lt target rest (acc + w) (start + 1) idx h
        simp only [List.length_cons]; omega

theorem grabAndRemove_unconditional_nonempty {α : Type}
    (b : GrabBag α) (rng : Rng) (h : b.entries ≠ []) :
    (b.grabAndRemove rng none).1.isSome = true := by
  have hNotEmpty : b.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
  have hPosLen : 0 < b.entries.length := by
    cases hE : b.entries with
    | nil => exact False.elim (h hE)
    | cons _ _ => simp
  unfold GrabBag.grabAndRemove
  simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
  dsimp only [GrabBag.grabIndexOnce]
  cases hIdx : GrabBag.scanWeightIdx ((rng.nextDouble).1 * b.totalWeight) b.entries 0.0 0 with
  | none =>
      have hSub : b.entries.length - 1 < b.entries.length := Nat.sub_lt hPosLen (by decide)
      dsimp only [Option.getD]
      rw [List.getElem?_eq_getElem hSub]
      rfl
  | some idx =>
      have hLt : idx < b.entries.length := by
        have := scanWeightIdx_lt ((rng.nextDouble).1 * b.totalWeight) b.entries 0.0 0 idx hIdx
        omega
      dsimp only [Option.getD]
      rw [List.getElem?_eq_getElem hLt]
      rfl

private theorem grabAndRemove_none_preserves_entries {α : Type}
    (b b' : GrabBag α) (rng rng' : Rng) (pred : Option (α → Bool)) (fuel : Nat)
    (h : b.grabAndRemove rng pred fuel = (none, b', rng')) :
    b'.entries = b.entries := by
  unfold GrabBag.grabAndRemove at h
  split at h
  · cases h; rfl
  · cases pred with
    | none =>
        dsimp only at h
        split at h <;> cases h <;> rfl
    | some p =>
        dsimp only at h
        split at h
        · cases h; rfl
        · split at h
          · split at h <;> cases h <;> rfl
          · cases h; rfl

theorem addWithoutRepeatingTags_nonempty_length
    (acc : List EncounterSpec) (bag : GrabBag EncounterSpec) (rng : Rng)
    (h : bag.entries ≠ []) :
    (addWithoutRepeatingTags acc bag rng).1.length = acc.length + 1 := by
  unfold addWithoutRepeatingTags
  dsimp only
  cases hPick : bag.grabAndRemove rng (some (fun e => match acc.getLast? with
      | none => true
      | some prev => !e.sharesTagsWith prev && e.id != prev.id)) with
  | mk picked rest =>
      cases rest with
      | mk bag1 rng1 =>
          cases picked with
          | some e =>
              simp only [List.length_append, List.length_cons, List.length_nil]
          | none =>
              have hBag1 : bag1.entries ≠ [] := by
                rw [grabAndRemove_none_preserves_entries bag bag1 rng rng1 _ _ hPick]
                exact h
              have hSome := grabAndRemove_unconditional_nonempty bag1 rng1 hBag1
              cases hFall : bag1.grabAndRemove rng1 none with
              | mk fallback rest2 =>
                  cases fallback with
                  | none => simp [hFall] at hSome
                  | some e => simp only [List.length_append, List.length_cons, List.length_nil]

theorem drawEncountersFromPool_length (pool : List EncounterSpec) (hPool : pool ≠ []) :
    ∀ (n : Nat) (acc : List EncounterSpec) (bag : GrabBag EncounterSpec) (rng : Rng),
      (drawEncountersFromPool pool n acc bag rng).1.length = acc.length + n
  | 0, acc, _, _ => rfl
  | n + 1, acc, bag, rng => by
      unfold drawEncountersFromPool
      dsimp only
      have hBag0 : (if bag.isEmpty then GrabBag.ofUniformList pool else bag).entries ≠ [] := by
        split
        · exact grabBag_ofUniformList_nonempty hPool
        · rename_i hNE
          intro hEmp
          apply hNE
          exact List.isEmpty_iff.mpr hEmp
      rw [drawEncountersFromPool_length pool hPool n _ _ _]
      rw [addWithoutRepeatingTags_nonempty_length _ _ _ hBag0]
      omega

private theorem applyDiscovery_normal_len (spec : ActRosterSpec) (unlock : ActUnlockContext) (r : ActRoomSet) :
    (applyDiscoveryOrderModifications spec unlock r).normalEncounters.length = r.normalEncounters.length := by
  unfold applyDiscoveryOrderModifications
  dsimp only
  by_cases hRun : unlock.numberOfRuns = 0
  · simp [hRun, foldl_swap_length]
  · simp [hRun]

private theorem applyDiscovery_elite_len (spec : ActRosterSpec) (unlock : ActUnlockContext) (r : ActRoomSet) :
    (applyDiscoveryOrderModifications spec unlock r).eliteEncounters.length = r.eliteEncounters.length := by
  unfold applyDiscoveryOrderModifications
  dsimp only
  by_cases hRun : unlock.numberOfRuns = 0
  · simp [hRun, foldl_swap_length]
  · simp [hRun]

private theorem applyDoubleBoss_normal_len (spec : ActRosterSpec) (r : ActRoomSet) (rng : Rng) :
    (applyDoubleBoss spec r rng).1.normalEncounters.length = r.normalEncounters.length := rfl

private theorem applyDoubleBoss_elite_len (spec : ActRosterSpec) (r : ActRoomSet) (rng : Rng) :
    (applyDoubleBoss spec r rng).1.eliteEncounters.length = r.eliteEncounters.length := rfl

theorem generateActRooms_lengths (spec : ActRosterSpec) (unlock : ActUnlockContext) (rng : Rng)
    (isMultiplayer isBlitz isDoubleBoss : Bool)
    (hWeak : spec.weakEncounters ≠ [])
    (hReg : spec.regularEncounters ≠ [])
    (hElite : spec.eliteEncounters ≠ [])
    (hNumWeak : (if isBlitz then 1 else spec.numberOfWeakEncounters) ≤
      spec.baseNumberOfRooms - (if isMultiplayer then 1 else 0)) :
    (generateActRooms spec unlock rng isMultiplayer isBlitz isDoubleBoss).1.normalEncounters.length =
      spec.baseNumberOfRooms - (if isMultiplayer then 1 else 0) ∧
    (generateActRooms spec unlock rng isMultiplayer isBlitz isDoubleBoss).1.eliteEncounters.length = 15 := by
  unfold generateActRooms
  cases isDoubleBoss with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, applyDiscovery_normal_len, applyDiscovery_elite_len,
        List.length_map, drawEncountersFromPool_length _ hReg, drawEncountersFromPool_length _ hWeak,
        drawEncountersFromPool_length _ hElite, List.length_nil, Nat.zero_add]
      exact ⟨by omega, trivial⟩
  | true =>
      simp only [↓reduceIte, applyDoubleBoss_normal_len, applyDoubleBoss_elite_len,
        applyDiscovery_normal_len, applyDiscovery_elite_len, List.length_map,
        drawEncountersFromPool_length _ hReg, drawEncountersFromPool_length _ hWeak,
        drawEncountersFromPool_length _ hElite, List.length_nil, Nat.zero_add]
      exact ⟨by omega, trivial⟩

private theorem applyDoubleBoss_distinct (spec : ActRosterSpec) (r : ActRoomSet) (rng : Rng) (b : String)
    (hBoss : r.boss = some b)
    (hCand : spec.bossEncounters.filter (fun e => e.id != b) ≠ []) :
    ∃ b2, (applyDoubleBoss spec r rng).1.secondBoss = some b2 ∧ b2 ≠ b := by
  unfold applyDoubleBoss
  have hFn : (fun e : EncounterSpec => (some e.id != some b)) = (fun e => (e.id != b)) := by
    funext e
    rfl
  have hFilt : spec.bossEncounters.filter (fun e => some e.id != r.boss) =
      spec.bossEncounters.filter (fun e => e.id != b) := by
    rw [hBoss, hFn]
  rw [hFilt]
  cases hC : spec.bossEncounters.filter (fun e => e.id != b) with
  | nil => exact False.elim (hCand hC)
  | cons hd tl =>
      have hLt : (rng.nextInt (hd :: tl).length).1 < (hd :: tl).length := Rng.nextInt_lt rng (by simp)
      let picked := (hd :: tl)[(rng.nextInt (hd :: tl).length).1]
      have hMem : picked ∈ spec.bossEncounters.filter (fun e => e.id != b) := by
        rw [hC]
        exact List.getElem_mem hLt
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hMem
      refine ⟨picked.id, ?_, hMem.2⟩
      simp only [Rng.nextItem, Option.map_eq_some_iff]
      exact ⟨picked, List.getElem?_eq_getElem hLt, rfl⟩

theorem generateActRooms_doubleBoss_distinct
    (spec : ActRosterSpec) (unlock : ActUnlockContext) (rng : Rng)
    (isMultiplayer isBlitz : Bool) (b : String)
    (hBoss : (generateActRooms spec unlock rng isMultiplayer isBlitz true).1.boss = some b)
    (hCand : spec.bossEncounters.filter (fun e => e.id != b) ≠ []) :
    ∃ b2, (generateActRooms spec unlock rng isMultiplayer isBlitz true).1.secondBoss = some b2 ∧ b2 ≠ b := by
  unfold generateActRooms at hBoss ⊢
  simp only [↓reduceIte] at hBoss ⊢
  exact applyDoubleBoss_distinct spec _ _ b hBoss hCand

theorem monsterGold_rng_consumption (share : MonsterGoldShare) (rng : Rng) :
    (rollMonsterGold share rng).2.counter = rng.counter + (if share = .none then 0 else 1) := by
  cases share <;> simp [rollMonsterGold, Rng.nextInt_counter]

theorem monsterGold_bounds (share : MonsterGoldShare) (rng : Rng) (gold : Nat)
    (h : (rollMonsterGold share rng).1 = some gold) :
    (share = .half ∧ 5 ≤ gold ∧ gold ≤ 10) ∨ (share = .full ∧ 10 ≤ gold ∧ gold ≤ 20) := by
  have half := Rng.nextInt_lt rng (show 0 < 6 by decide)
  have full := Rng.nextInt_lt rng (show 0 < 11 by decide)
  cases share <;> simp [rollMonsterGold] at h ⊢ <;> omega

/-- Neither a short deck nor a zero quota changes the one-child RNG contract. -/
theorem stableUpgradeTargets_size_and_stream (cards : List CardInstance) (count : Nat) (rng : Rng) :
    (stableUpgradeTargets cards count rng).1.length = min count cards.length ∧
    (stableUpgradeTargets cards count rng).2 = rng.nextULong.2 := by
  constructor
  · simp [stableUpgradeTargets, Rng.unstableShuffle_length]
  · rfl

/-- Sorting and shuffling cannot introduce an ineligible permanent card. -/
theorem stableUpgradeTargets_subset (cards : List CardInstance) (count : Nat) (rng : Rng) :
    (stableUpgradeTargets cards count rng).1 ⊆ cards.map (·.instanceId) := by
  have perm := (Rng.unstableShuffle_perm (cards.mergeSort Sts2Model.Command.stableCombatCardOrder) rng).trans
    (List.mergeSort_perm cards _)
  intro id h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨c, perm.mem_iff.mp (List.mem_of_mem_take hc), rfl⟩

/-- Automatic and submitted selections have the same quota and eligibility guarantees. -/
theorem selectDeckInstances_exact (eligible ids : List CardInstanceId) (count : Nat)
    (input : Option (List CardInstanceId)) (ok : selectDeckInstances eligible count input = .ok ids) :
    ids.length = min count eligible.length ∧ ids ⊆ eligible := by
  unfold selectDeckInstances at ok
  split at ok
  · rename_i small
    split at ok
    · cases ok
      exact ⟨(Nat.min_eq_right small).symm, List.Subset.refl _⟩
    · contradiction
  · rename_i large
    split at ok
    · contradiction
    · split at ok
      · rename_i valid
        cases ok
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at valid
        exact ⟨valid.1.1.trans (Nat.min_eq_left (Nat.le_of_not_ge large)).symm, fun _ h => valid.2 _ h⟩
      · contradiction

/-- A counter restored below existing IDs cannot cause an alias, even when a pickup
    removes the highest ID before adding the next card. -/
theorem freshDeckId_bounds (deck : List CardInstance) (next : CardInstanceId) :
    next ≤ freshDeckId deck next ∧ ∀ c ∈ deck, c.instanceId < freshDeckId deck next := by
  induction deck generalizing next with
  | nil => simp [freshDeckId]
  | cons head tail ih =>
    let seed := max next (head.instanceId + 1)
    have h := ih seed
    change next ≤ freshDeckId tail seed ∧ ∀ c ∈ head :: tail, c.instanceId < freshDeckId tail seed
    refine ⟨Nat.le_trans (Nat.le_max_left ..) h.1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right ..) h.1
    · exact h.2 c ht

/-- A curse-triggered increase heals only the capacity actually gained. -/
theorem deckGainMaxHp_preserves_deficit (s : DeckAcquisition) (amount : Nat)
    (hp : s.hp ≤ s.maxHp) (cap : s.maxHp ≤ Creature.statCap) :
    let t := s.gainMaxHp amount
    t.maxHp ≤ Creature.statCap ∧ s.hp ≤ t.hp ∧ t.maxHp - t.hp = s.maxHp - s.hp := by
  simp only [DeckAcquisition.gainMaxHp]
  omega

/-- Uniform creation with NoUpgradeRoll draws exactly once per returned card. -/
theorem sampleDistinctCards_consumption (pool cards : List RewardCardCandidate) (n : Nat)
    (rng next : Rng) (h : sampleDistinctCards pool n rng = .ok (cards, next)) :
    cards.length = n ∧ next.counter = rng.counter + n := by
  induction n generalizing pool cards rng with
  | zero => rw [sampleDistinctCards] at h; cases h; simp
  | succ n ih =>
    rw [sampleDistinctCards] at h
    split at h
    · dsimp only at h
      split at h
      · contradiction
      · rename_i rest r tail
        cases h
        obtain ⟨len, steps⟩ := ih _ _ _ tail
        rw [Rng.nextInt_counter] at steps
        simp [len, steps, Nat.add_assoc, Nat.add_comm 1]
    · contradiction

/-- Filtering by canonical identity keeps even distinct copies of the same
    definition out of the remainder of a single card offer. -/
theorem sampleDistinctCards_subset_nodup (pool cards : List RewardCardCandidate) (n : Nat)
    (rng next : Rng) (h : sampleDistinctCards pool n rng = .ok (cards, next)) :
    cards ⊆ pool ∧ (cards.map RewardCardCandidate.modelId).Nodup := by
  induction n generalizing pool cards rng with
  | zero => rw [sampleDistinctCards] at h; cases h; simp
  | succ n ih =>
    rw [sampleDistinctCards] at h
    split at h
    · dsimp only at h
      split at h
      · contradiction
      · rename_i rest r tail
        cases h
        obtain ⟨sub, nodup⟩ := ih _ _ _ tail
        refine ⟨?_, List.nodup_cons.mpr ⟨?_, nodup⟩⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hr
          · exact List.getElem_mem _
          · exact (List.mem_filter.mp (sub hr)).1
        · intro hm
          obtain ⟨c, hc, heq⟩ := List.mem_map.mp hm
          have missing := (List.mem_filter.mp (sub hc)).2
          simp [heq] at missing
    · contradiction

theorem chosenTransform_eligible (deck : List CardInstance) (n : Nat) (up : Bool)
    (input : Option (List CardInstanceId)) (ids : List CardInstanceId)
    (ok : transformTargets deck (.chosen n up) input = .ok ids) :
    ∀ id ∈ ids, ∃ c ∈ deck, c.instanceId = id ∧ c.cardType ≠ .quest ∧ c.isRemovable = true := by
  simp only [transformTargets] at ok
  intro id hid
  obtain ⟨c, hc, same⟩ := List.mem_map.mp ((selectDeckInstances_exact _ _ _ _ ok).2 hid)
  simp at hc
  exact ⟨c, hc.1, same, hc.2⟩

theorem deckEnchantment_fromModelId_roundtrip (kind : DeckEnchantment) :
    DeckEnchantment.fromModelId kind.modelId = some kind := by
  cases kind <;> decide

private theorem addKeyword_preserves_energyCost (c : CardInstance) (kw : CardKeyword) :
    (c.addKeyword kw).energyCost = c.energyCost := by
  unfold CardInstance.addKeyword
  split <;> rfl

private theorem addKeyword_hasKeyword (c : CardInstance) (kw : CardKeyword) :
    (c.addKeyword kw).hasKeyword kw = true := by
  unfold CardInstance.addKeyword
  split
  · assumption
  · simp [CardInstance.hasKeyword]

theorem tezcatarasEmber_sets_zero_cost_and_eternal (card next : CardInstance) (amount : Int)
    (hNonX : card.energyCost.costsX = false) (hNonNeg : 0 ≤ card.energyCost.baseCost)
    (hCan : card.isCanonical = false)
    (applied : DeckEnchantment.tezcatarasEmber.applyToCard amount card true = .ok next) :
    next.energyCost.baseCost = 0 ∧ next.hasKeyword .eternal = true ∧ next.isRemovable = false := by
  unfold DeckEnchantment.applyToCard at applied
  split at applied
  · cases applied
    have hCost : card.energyCost.getWithModifiers card.isCanonical CostModifiers.none = card.energyCost.baseCost := by
      simp [CardEnergyCost.getWithModifiers, hCan, hNonX, show ¬(card.energyCost.baseCost < 0) by omega,
        CostModifiers.none]
      omega
    have hUpg : (card.energyCost.upgradeBy (-card.energyCost.baseCost)).baseCost = 0 := by
      unfold CardEnergyCost.upgradeBy
      rw [hNonX]
      by_cases hZero : -card.energyCost.baseCost = 0
      · simp [hZero]; omega
      · simp [hZero]; omega
    refine ⟨?_, addKeyword_hasKeyword _ .eternal, ?_⟩
    · rw [addKeyword_preserves_energyCost]
      dsimp only
      rw [hCost]
      exact hUpg
    · simp [CardInstance.isRemovable, addKeyword_hasKeyword]
  · contradiction

theorem wingedBoots_exhausted_no_freeTravel (runRelics : RunRelicRegistry) (p : Player) (r : RelicInstance)
    (hSolo : p.relics = [r])
    (hBoots : (runRelics r.modelId).freeTravelMaxUses = some 3)
    (hSpent : 3 ≤ r.counter) :
    shouldAllowFreeTravel runRelics [p] = false := by
  unfold shouldAllowFreeTravel
  by_cases hAct : p.isActiveForHooks
  · by_cases hMelt : r.isMelted
    · simp [hSolo, hAct, hMelt]
    · simp [hSolo, hAct, hMelt, hBoots]
      omega
  · simp [hAct]

theorem cookRestSite_requires_two_removable (runRelics : RunRelicRegistry) (p : Player) (r : RelicInstance)
    (hRelics : p.relics = [r])
    (hCleaver : (runRelics r.modelId).addsRestSiteOption = some .cook)
    (hLift : (runRelics r.modelId).restSiteLiftMax = none)
    (hFew : p.deck.countP (·.isRemovable) < 2) :
    .cook ∉ availableRestSiteOptions runRelics p := by
  unfold availableRestSiteOptions
  by_cases hAct : p.isActiveForHooks
  · by_cases hMelt : r.isMelted
    · simp [hAct, hRelics, hMelt]
    · simp [hAct, hRelics, hMelt, hCleaver, hLift, Nat.not_le.mpr hFew]
  · simp [hAct]

/-- Combat copies never shorten a permanent card's lifetime; the threshold is inclusive. -/
theorem tickDeckCard_expires_iff (card : CardInstance) (key : String) (limit : Nat) :
    Sts2Model.Command.tickDeckCard card key limit = none ↔ limit ≤ card.internalData.getNatD key + 1 := by
  simp [Sts2Model.Command.tickDeckCard]

/-- An aging card that survives retains its permanent ID and upgrades. -/
theorem tickDeckCard_preserves_identity (card kept : CardInstance) (key : String) (limit : Nat)
    (h : Sts2Model.Command.tickDeckCard card key limit = some kept) :
    kept.instanceId = card.instanceId ∧ kept.modelId = card.modelId ∧ kept.upgradeLevel = card.upgradeLevel := by
  by_cases expired : limit ≤ card.internalData.getNatD key + 1
  · simp [Sts2Model.Command.tickDeckCard, expired] at h
  · simp [Sts2Model.Command.tickDeckCard, expired] at h
    subst kept
    exact ⟨rfl, rfl, rfl⟩

/-- Melting changes exactly the first live wax slot. The preceding inventory
    and all later relics (including identical copies) remain in order. -/
theorem meltFirstWax_first_live (before after : List RelicInstance) (wax : RelicInstance)
    (prior : ∀ r ∈ before, (r.isWax && !r.isMelted) = false)
    (live : wax.isWax = true) (intact : wax.isMelted = false) :
    meltFirstWax (before ++ wax :: after) =
      before ++ { wax with isMelted := true } :: after := by
  induction before with
  | nil => simp [meltFirstWax, live, intact]
  | cons r rs ih =>
    have skip := prior r (by simp)
    have tail := ih (fun x hx => prior x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append, meltFirstWax, skip, Bool.false_eq_true, ↓reduceIte, tail]

/-- No slot is removed and the live supply decreases by one, saturating at zero. -/
theorem meltFirstWax_inventory (rs : List RelicInstance) :
    let active := fun r : RelicInstance => r.isWax && !r.isMelted
    (meltFirstWax rs).map (·.modelId) = rs.map (·.modelId) ∧
      (meltFirstWax rs).countP active = rs.countP active - 1 := by
  induction rs with
  | nil => simp [meltFirstWax]
  | cons r rs ih =>
    cases h : (r.isWax && !r.isMelted) <;>
      simp [meltFirstWax, h, ih.1, ih.2]

private theorem removal_decreases_deck (cid : CardInstanceId) (xs ys : List CardInstance)
    (ok : editDeckCard cid (fun c => if c.isRemovable then .ok none else .error "card cannot be removed") xs = .ok ys) :
    ys.length + 1 = xs.length := by
  induction xs generalizing ys with
  | nil => simp [editDeckCard] at ok
  | cons a xs ih =>
    rw [editDeckCard] at ok
    split at ok
    · cases ha : a.isRemovable <;> simp [ha] at ok
      subst ys
      rfl
    · cases he : editDeckCard cid (fun c => if c.isRemovable then .ok none else .error "card cannot be removed") xs with
      | error => simp [he, Except.map] at ok
      | ok tail =>
        simp [he, Except.map] at ok
        subst ys
        simp [ih tail he]

/-- Free removal is still a single use of the service and removes one instance,
    independently of Inflation, discounts and the previous shop count. -/
theorem freeRemoval_consumes_one (reg : RunRelicRegistry) (p q : Player) (stock sold : MerchantStock)
    (cid : CardInstanceId) (asc times gold paid : Nat)
    (ok : removeMerchantCardWithRelics reg p stock cid asc times gold true = .ok (q,sold,paid)) :
    q.deck.length + 1 = p.deck.length ∧ sold.removalUsed = true ∧ paid = gold := by
  unfold removeMerchantCardWithRelics at ok
  cases he : editDeckCard cid (fun c => if c.isRemovable then .ok none else .error "card cannot be removed") p.deck with
  | error => cases hu : stock.removalUsed <;> simp [hu, he, Bind.bind, Except.bind] at ok
  | ok deck =>
    cases hu : stock.removalUsed <;> simp [hu, he, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    rcases ok with ⟨rfl,rfl,rfl⟩
    exact ⟨removal_decreases_deck cid _ _ he, rfl, rfl⟩

/-- Ignoring price buys exactly the designated slot. Deck-trigger effects
    are applied by Expedition after the shop has reported the gold spent. -/
theorem freeCardPurchase_preserves_gold (lookup : CardUpgradeLookup) (reg : RunRelicRegistry)
    (p q : Player) (stock sold : MerchantStock) (slot gold fresh left : Nat)
    (ok : buyMerchantCard lookup p stock slot gold fresh reg true = .ok (q,sold,left)) :
    left = gold ∧ sold = { stock with cards := stock.cards.set slot none } := by
  have zero : effectiveMerchantPrice reg p 0 = 0 := by
    unfold effectiveMerchantPrice
    split
    · rfl
    · have z (xs : List RelicInstance) (a : Dec) (h : a.mantissa = 0) :
          (xs.foldl (fun acc r =>
            if r.isMelted then acc else acc.mul (reg r.modelId).merchantPriceMultiplier) a).mantissa = 0 := by
        induction xs generalizing a with
        | nil => exact h
        | cons r rs ih =>
          rw [List.foldl_cons]
          apply ih
          split <;> simp [Dec.mul, h]
      simp [Dec.truncate, z p.relics (Dec.ofNat 0) rfl]
  unfold buyMerchantCard at ok
  split at ok
  next offer he =>
    cases h : addNewCardToDeck reg lookup p offer.card fresh <;>
      simp [buyMerchantDeckCard, zero, Bind.bind, Except.bind, Pure.pure, Except.pure, h] at ok
    exact ⟨ok.2.2.symm, ok.2.1.symm⟩
  next => contradiction

/-- Restoring at a rest site preserves relic order and heals every active restore relic
    (`Wuppy`) to its configured `MaxHp`. -/
theorem restoreRestSiteRelic_restores_all_and_preserves_inventory
    (reg : RunRelicRegistry) (p q : Player)
    (ok : restoreRestSiteRelic reg p = .ok q) :
    q.relics.map (·.modelId) = p.relics.map (·.modelId) ∧
    ∀ r ∈ q.relics, !r.isMelted = true → (reg r.modelId).addsRestSiteOption = some .restore →
      r.counter = Int.ofNat (r.internalData.getNatD InternalKey.wuppyMaxHp 60) := by
  unfold restoreRestSiteRelic at ok
  cases hAct : p.isActiveForHooks with
  | false =>
      simp [hAct, Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  | true =>
      simp only [hAct, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
      split at ok
      · cases ok
        constructor
        · simp only [List.map_map]
          apply List.map_congr_left
          intro r _
          dsimp only [Function.comp]
          split <;> rfl
        · intro r hr hNotMelted hOpt
          simp only [List.mem_map] at hr
          rcases hr with ⟨orig, _, rfl⟩
          by_cases hCond : (!orig.isMelted && (reg orig.modelId).addsRestSiteOption == some .restore) = true
          · simp [hCond]
          · simp [hCond] at hNotMelted hOpt ⊢
            have hBool : (!orig.isMelted && (reg orig.modelId).addsRestSiteOption == some .restore) = true := by
              simp [hNotMelted, hOpt]
            exact absurd hBool hCond
      · cases ok

/-- `allocCombatCardDupe` (`CardModel.CreateDupe`) produces a combat-only dupe that strips
    `Exhaust`, clears its deck link, and vanishes to `PileType.none` after play. -/
theorem allocCombatCardDupe_marks_dupe_strips_exhaust_and_vanishes
    (cs : CombatState) (card : CardInstance) (newOwner : PlayerId) :
    let dupe := (Sts2Model.Command.allocCombatCardDupe cs card newOwner).1
    dupe.isDupe = true ∧
    dupe.hasKeyword .exhaust = false ∧
    dupe.defaultResultPile = .none ∧
    dupe.deckVersionId = none ∧
    dupe.ownerId = newOwner := by
  dsimp only [Sts2Model.Command.allocCombatCardDupe, Sts2Model.Command.allocCombatCardClone,
    CardInstance.removeKeyword, CardInstance.hasKeyword, CardInstance.defaultResultPile]
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  simp

/-- `ByrdonisEgg.cs:20–32`: `HatchRestSiteOption` is added at most once across any number of eggs
    when no relic adds `.hatch`, and is present iff the active player's deck holds a hatchable card. -/
theorem hatchRestSiteOption_deduplicated
    (reg : RunRelicRegistry) (p : Player)
    (hAct : p.isActiveForHooks = true)
    (hNoRelicHatch : ∀ r ∈ p.relics, (reg r.modelId).addsRestSiteOption ≠ some .hatch) :
    (availableRestSiteOptions reg p).countP (· == .hatch) =
      if p.deck.any (·.restSiteHatchRelic.isSome) then 1 else 0 := by
  let stepRelic (acc : List RestSiteOptionKind) (r : RelicInstance) : List RestSiteOptionKind :=
    if r.isMelted then acc
    else
      let beh := reg r.modelId
      let opt? := match beh.addsRestSiteOption, beh.restSiteLiftMax with
        | some .lift, some (maxLifts, key) =>
            if r.internalData.getNatD key 0 < maxLifts then some .lift else none
        | some .cook, _ => if p.deck.countP (·.isRemovable) ≥ 2 then some .cook else none
        | some .evolve, _ => if r.counter ≥ 6 then some .evolve else none
        | some .restore, _ =>
            let maxHp := r.internalData.getNatD InternalKey.wuppyMaxHp 60
            if r.counter < Int.ofNat maxHp && !acc.contains .restore then some .restore else none
        | some opt, _ => some opt
        | none, _ => none
      match opt? with
      | some opt => acc ++ [opt]
      | none => acc
  have hRelicsNoHatch :
      ∀ (rs : List RelicInstance) (acc : List RestSiteOptionKind),
        (∀ r ∈ rs, (reg r.modelId).addsRestSiteOption ≠ some .hatch) →
        RestSiteOptionKind.hatch ∉ acc →
        RestSiteOptionKind.hatch ∉ rs.foldl stepRelic acc := by
    intro rs
    induction rs with
    | nil => intro acc _ hAcc; exact hAcc
    | cons r rs ih =>
        intro acc hNo hAcc
        rw [List.foldl_cons]
        apply ih
        · intro r' hr'; exact hNo r' (List.mem_cons_of_mem r hr')
        · have hr : (reg r.modelId).addsRestSiteOption ≠ some .hatch := hNo r (List.mem_cons_self ..)
          dsimp only [stepRelic]
          by_cases hm : r.isMelted
          · simp [hm, hAcc]
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            cases hOpt : (reg r.modelId).addsRestSiteOption with
            | none => exact hAcc
            | some opt =>
                cases opt with
                | hatch => exact absurd hOpt hr
                | lift =>
                    cases (reg r.modelId).restSiteLiftMax with
                    | none => simp [hAcc]
                    | some pair =>
                        dsimp only
                        split
                        · next opt heq => split at heq <;> cases heq; simp [hAcc]
                        · exact hAcc
                | cook | evolve | restore =>
                    dsimp only
                    split
                    · next opt heq => split at heq <;> cases heq; simp [hAcc]
                    · exact hAcc
                | heal | smith | dig | clone | kindle => simp [hAcc]
  have hZeroCount : ∀ (xs : List RestSiteOptionKind), RestSiteOptionKind.hatch ∉ xs → xs.countP (· == .hatch) = 0 := by
    intro xs h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.mem_cons, not_or] at h
        have hx : (x == .hatch) = false := by
          cases x <;> simp_all
        simp [hx, ih h.2]
  have hEx : RestSiteOptionKind.hatch ∉ p.relics.foldl stepRelic [] :=
    hRelicsNoHatch p.relics [] hNoRelicHatch (by simp)
  have hExBool : (p.relics.foldl stepRelic []).contains .hatch = false := by
    simpa [List.contains_iff_exists_mem_beq] using hEx
  have hExCnt : (p.relics.foldl stepRelic []).countP (· == .hatch) = 0 := hZeroCount _ hEx
  unfold availableRestSiteOptions
  simp only [hAct, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change (([RestSiteOptionKind.heal, RestSiteOptionKind.smith] ++ p.relics.foldl stepRelic [] ++
      if p.deck.any (·.restSiteHatchRelic.isSome) && !(p.relics.foldl stepRelic []).contains .hatch then
        [RestSiteOptionKind.hatch]
      else []).countP (· == RestSiteOptionKind.hatch)) =
    if p.deck.any (·.restSiteHatchRelic.isSome) then 1 else 0
  rw [hExBool, List.countP_append, List.countP_append, hExCnt]
  cases p.deck.any (·.restSiteHatchRelic.isSome) <;> rfl

/-- `LanternKey.cs:21–28`: an active `ForcedEventQuest` targeting the current act forces
    `unknownExclusions` to exclude all non-event rooms regardless of `base`. -/
theorem forcedEventQuest_forces_event_only_in_target_act
    (nav : RunNavigationState) (reg : RunRelicRegistry) (base : List RoomType)
    (p : Player) (c : CardInstance) (q : ForcedEventQuest)
    (hp : p ∈ nav.runState.players) (hAct : p.isActiveForHooks = true)
    (hc : c ∈ p.deck) (hq : c.forcedEventQuest = some q)
    (hActEq : q.actIndex = nav.runState.currentActIndex) :
    nav.unknownExclusions reg base = [.monster, .elite, .treasure, .shop] := by
  have hHas : hasForcedEventQuestForAct nav.runState.players nav.runState.currentActIndex = true := by
    unfold hasForcedEventQuestForAct
    rw [List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    simp only [hAct, Bool.true_and]
    rw [List.any_eq_true]
    exact ⟨c, hc, by simp [hq, hActEq]⟩
  simp [RunNavigationState.unknownExclusions, hHas]

/-- `ActModel.PullNextEvent` (`ActModel.cs:463–469`): whenever a non-empty event queue yields an
    event, it is the `Hook.ModifyNextEvent` image of a queue entry and is recorded in `visitedEventIds`. -/
theorem pullNextEvent_records_visit_and_applies_override
    (rs rs' : ActRoomSet) (runState runState' : RunState) (hp maxHp : Nat)
    (eventReg : EventRegistry) (hasRelics : Bool) (ev : ModelId)
    (hPull : rs.pullNextEvent runState hp maxHp eventReg hasRelics = (some ev, rs', runState')) :
    runState'.visitedEventIds.contains ev = true ∧
    ∃ entry ∈ rs.events, ev = ActRoomSet.modifyNextEvent runState.players runState.currentActIndex (ModelId.mkEvent entry) := by
  unfold ActRoomSet.pullNextEvent at hPull
  split at hPull
  · cases hPull
  · dsimp only at hPull
    split at hPull
    · cases hPull
    · next entry hNext =>
      cases hPull
      constructor
      · unfold RunState.addVisitedEvent
        split
        · assumption
        · simp
      · unfold ActRoomSet.nextEvent? at hNext
        simp_all only
        exact ⟨entry, List.mem_of_getElem? hNext, rfl⟩

/-- `SpoilsMap.cs:63–98`: attaching `SpoilsMap` to an act map with a treasure node records the
    quest marker on that treasure node. -/
theorem attachSpoilsMapToActMap_marks_first_treasure
    (p : Player) (actMap : ActMap) (coord : MapCoord)
    (c : CardInstance) (q : SpoilsMapQuest) (actIndex : Nat)
    (hAct : p.isActiveForHooks = true)
    (hTreasure : actMap.firstTreasureCoord? = some coord)
    (hc : c ∈ p.deck) (hq : c.spoilsMapQuest = some q) (hIdx : q.actIndex = actIndex) :
    ((attachSpoilsMapToActMap [p] actMap actIndex).2.questsAt coord).contains c.modelId = true := by
  have hAddPreserves : ∀ (m : ActMap) (q1 q2 : ModelId),
      (m.questsAt coord).contains q1 = true → ((m.addQuest coord q2).questsAt coord).contains q1 = true := by
    intro m q1 q2 h
    unfold ActMap.addQuest ActMap.questsAt at *
    split
    · exact h
    · simp only [List.filter_append, List.map_append, List.contains_append, h, Bool.true_or]
  have hAddSelf : ∀ (m : ActMap) (q1 : ModelId),
      ((m.addQuest coord q1).questsAt coord).contains q1 = true := by
    intro m q1
    unfold ActMap.addQuest ActMap.questsAt
    split
    · next hIn =>
        rw [List.contains_iff_exists_mem_beq] at hIn ⊢
        rcases hIn with ⟨x, hx, hEq⟩
        simp only [beq_iff_eq] at hEq
        subst hEq
        refine ⟨q1, ?_, by simp⟩
        rw [List.mem_map]
        exact ⟨(coord, q1), List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩
    · simp
  have hFoldPres : ∀ (cs : List CardInstance) (accDeck : List CardInstance) (m : ActMap),
      (m.questsAt coord).contains c.modelId = true →
      ((cs.foldl (fun (accDeck, mapCur) card =>
        match card.spoilsMapQuest with
        | some q' =>
            if q'.actIndex == actIndex then
              let c' := { card with spoilsMapQuest := some { q' with coord := some (coord.col, coord.row) } }
              (accDeck ++ [c'], mapCur.addQuest coord card.modelId)
            else (accDeck ++ [card], mapCur)
        | none => (accDeck ++ [card], mapCur)) (accDeck, m)).2.questsAt coord).contains c.modelId = true := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons x xs ih =>
        intro accDeck m h
        rw [List.foldl_cons]
        apply ih
        cases x.spoilsMapQuest with
        | none => exact h
        | some q' =>
            dsimp only
            split
            · exact hAddPreserves m c.modelId x.modelId h
            · exact h
  have hFoldMem : ∀ (cs : List CardInstance) (accDeck : List CardInstance) (m : ActMap),
      c ∈ cs →
      ((cs.foldl (fun (accDeck, mapCur) card =>
        match card.spoilsMapQuest with
        | some q' =>
            if q'.actIndex == actIndex then
              let c' := { card with spoilsMapQuest := some { q' with coord := some (coord.col, coord.row) } }
              (accDeck ++ [c'], mapCur.addQuest coord card.modelId)
            else (accDeck ++ [card], mapCur)
        | none => (accDeck ++ [card], mapCur)) (accDeck, m)).2.questsAt coord).contains c.modelId = true := by
    intro cs
    induction cs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
        intro accDeck m hMem
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hMem with rfl | hTail
        · apply hFoldPres
          simp only [hq, hIdx, beq_self_eq_true, ↓reduceIte]
          exact hAddSelf m c.modelId
        · exact ih _ _ hTail
  unfold attachSpoilsMapToActMap
  simp only [hTreasure, List.foldl_cons, List.foldl_nil, hAct, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact hFoldMem p.deck [] actMap hc

/-- `Slither.cs:31–38`: `DeckEnchantment.slither` rejects unplayable and X-cost cards regardless
    of whether the card is checked in the deck or elsewhere. -/
theorem slither_rejects_unplayable_and_costsX (card : CardInstance) (inDeck : Bool)
    (hOk : DeckEnchantment.slither.canEnchant card inDeck = true) :
    card.hasKeyword .unplayable = false ∧ card.energyCost.costsX = false := by
  unfold DeckEnchantment.canEnchant at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  exact ⟨hOk.2.1, hOk.2.2⟩

/-- `PlayerCmd.GainGold(decimal)` (`PlayerCmd.cs:140–177`): when an active non-melted relic zeroes
    gold gain (e.g. `ECTOPLASM`), `applyRunGoldGainDec` awards 0 gold and leaves HP/MaxHp untouched
    even for arbitrary fractional `Dec` gold rolls (`JungleMazeAdventure.cs:67–68`). -/
theorem applyRunGoldGainDec_zero_multiplier_blocks_gain
    (runRelics : RunRelicRegistry) (p : Player) (r : RelicInstance) (amount : Dec)
    (currentHp maxHp : Nat) (hActive : p.isActiveForHooks = true)
    (hRelics : p.relics = [r]) (hAlive : r.isMelted = false)
    (hZero : (runRelics r.modelId).goldGainMultiplier = Dec.zero) :
    applyRunGoldGainDec runRelics p amount currentHp maxHp = (0, currentHp, maxHp) := by
  have hNotPos : ¬ (Dec.zero < amount.mul Dec.zero) := by
    change ¬ (0 * Dec.pow10 (amount.scale + 0) < (amount.mantissa * 0) * Dec.pow10 0)
    simp
  simp [applyRunGoldGainDec, hActive, hRelics, hAlive, hZero, hNotPos]

/-- `LuminousChoir.cs:25`, `RelicGrabBag.cs:47–58`: `hasAvailableRelics` coincides with pullability
    through `.shop`'s full standard fallback chain. -/
theorem relicGrabBag_hasAvailableRelics_iff_pullable (b : RelicGrabBag) :
    b.hasAvailableRelics = true ↔ (b.pullFromFront .shop).2.isSome = true :=
  RelicGrabBag.hasAvailableRelics_iff_pullable b

/-- `Spiral.cs:17–28`: `DeckEnchantment.spiral` admits only `Basic` cards tagged `Strike` or `Defend`. -/
theorem spiral_requires_basic_strike_or_defend (card : CardInstance) (inDeck : Bool)
    (hOk : DeckEnchantment.spiral.canEnchant card inDeck = true) :
    card.rarity = .basic ∧ (card.hasTag .strike = true ∨ card.hasTag .defend = true) := by
  unfold DeckEnchantment.canEnchant at hOk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
  exact ⟨hOk.2.1, hOk.2.2⟩

/-- `Steady.cs:11–14`: applying `DeckEnchantment.steady` attaches the `Retain` keyword. -/
theorem steady_adds_retain_keyword (amount : Int) (card next : CardInstance)
    (hOk : DeckEnchantment.steady.applyToDeckCard amount card = .ok next) :
    next.hasKeyword .retain = true := by
  unfold DeckEnchantment.applyToDeckCard DeckEnchantment.applyToCard at hOk
  split at hOk
  · cases hOk
    unfold CardInstance.addKeyword CardInstance.hasKeyword
    by_cases hMem : CardKeyword.retain ∈ card.keywords <;> simp [hMem]
  · contradiction

/-- `SoulsPower.cs:12–28`: `DeckEnchantment.soulsPower` requires the `Exhaust` keyword and removes it
    upon application. -/
theorem soulsPower_requires_and_removes_exhaust (amount : Int) (card next : CardInstance)
    (hOk : DeckEnchantment.soulsPower.applyToDeckCard amount card = .ok next) :
    card.hasKeyword .exhaust = true ∧ next.hasKeyword .exhaust = false := by
  unfold DeckEnchantment.applyToDeckCard DeckEnchantment.applyToCard at hOk
  split at hOk
  · rename_i hCan
    cases hOk
    unfold DeckEnchantment.canEnchant at hCan
    simp only [Bool.and_eq_true] at hCan
    refine ⟨hCan.2, ?_⟩
    unfold CardInstance.removeKeyword CardInstance.hasKeyword
    simp
  · contradiction

/-- `PerfectFit.cs:10–17`: `applyPerfectFitShuffleOrder` preserves exact draw pile length. -/
theorem perfectFit_shuffle_preserves_length (cards : List CardInstance) :
    (Sts2Model.Command.applyPerfectFitShuffleOrder cards).length = cards.length := by
  unfold Sts2Model.Command.applyPerfectFitShuffleOrder
  simp only [List.length_append, List.length_reverse]
  induction cards with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases h : c.enchantment.any (·.modelId == ModelId.mkEnchantment "PERFECT_FIT") <;>
        simp <;> omega

/-- `WelcomeToWongos.cs:91,148`: any relic returned by `RelicGrabBag.pullFromFrontMatching` satisfies
    the caller's eligibility predicate. -/
theorem pullFromFrontMatching_eligible (b : RelicGrabBag) (rarity : RelicRarity)
    (eligible : ModelId → Bool) (mid : ModelId)
    (hPick : (b.pullFromFrontMatching rarity eligible).2 = some mid) :
    eligible mid = true := by
  have popOk : ∀ (xs : List ModelId) (id : ModelId) (rest : List ModelId),
      (do let x ← xs.find? eligible; pure (x, xs.erase x)) = some (id, rest) →
      eligible id = true := by
    intro xs id rest hPop
    cases hFind : xs.find? eligible with
    | none => simp [hFind] at hPop
    | some x =>
        simp [hFind] at hPop
        cases hPop.1
        exact List.find?_some hFind
  unfold RelicGrabBag.pullFromFrontMatching at hPick
  dsimp only at hPick
  split at hPick
  · split at hPick
    · contradiction
    · rename_i midId rest hPop
      cases hPick
      exact popOk _ mid rest hPop
  · split at hPick
    · contradiction
    · rename_i midId rest hPop
      cases hPick
      exact popOk _ mid rest hPop

/-- `CrystalSphereMinigame.cs:261–280`: every valid cell click strictly decrements `divinationCount` by 1. -/
theorem crystalSphere_click_decrements_divinations (g g' : CrystalSphereState) (x y curses : Nat)
    (hClick : g.clickCell x y = .ok (g', curses)) :
    g'.divinationCount + 1 = g.divinationCount := by
  have clearPres : ∀ (s : CrystalSphereState) (cx cy : Nat),
      (s.clearCell cx cy).1.divinationCount = s.divinationCount := by
    intro s cx cy
    unfold CrystalSphereState.clearCell
    split
    · rfl
    · dsimp only
      split
      · rfl
      · split <;> rfl
  have foldPres : ∀ (targets : List (Nat × Nat)) (s : CrystalSphereState) (acc : Nat),
      (targets.foldl (fun (cur, cAcc) (cx, cy) =>
        let (next, c) := cur.clearCell cx cy
        (next, cAcc + c)) (s, acc)).1.divinationCount = s.divinationCount := by
    intro targets
    induction targets with
    | nil => intro s acc; rfl
    | cons p ps ih =>
        intro s acc
        cases p with
        | mk cx cy =>
            simp only [List.foldl_cons]
            rw [ih]
            exact clearPres s cx cy
  unfold CrystalSphereState.clickCell at hClick
  simp only [Except.bind, bind, pure, Except.pure] at hClick
  split at hClick
  · rename_i hPos
    split at hClick
    · cases hClick
      rw [foldPres]
      simp only []
      omega
    · contradiction
  · contradiction

/-- The two acts use consecutive slices, never skipping a shuffled candidate. -/
theorem sharedAncients_prefix (pool : List String) (rng : Rng) :
    let result := allocateSharedAncients pool rng
    List.IsPrefix (result.1 ++ result.2.1) (Rng.unstableShuffle pool rng).1 := by
  let shuffled := Rng.unstableShuffle pool rng
  let xs := shuffled.1
  let draw := shuffled.2.nextInt (xs.length + 1)
  let n := draw.1
  let m := (draw.2.nextInt ((xs.drop n).length + 1)).1
  change List.IsPrefix (xs.take n ++ (xs.drop n).take m) xs
  exact ⟨(xs.drop n).drop m, by rw [List.append_assoc, List.take_append_drop, List.take_append_drop]⟩

/-- A unique shared candidate cannot be offered in both later acts. -/
theorem sharedAncients_nodup (pool : List String) (rng : Rng) (h : pool.Nodup) :
    let result := allocateSharedAncients pool rng
    (result.1 ++ result.2.1).Nodup := by
  have hs := (Rng.unstableShuffle_perm pool rng).nodup_iff.mpr h
  exact hs.sublist (sharedAncients_prefix pool rng).sublist

/-- Double Boss excludes the first ID even if multiple entries share that ID. -/
theorem doubleBoss_distinct (spec : ActRosterSpec) (rooms : ActRoomSet) (rng : Rng) (id : String)
    (h : (applyDoubleBoss spec rooms rng).1.secondBoss = some id) :
    rooms.boss ≠ some id := by
  let eligible := spec.bossEncounters.filter (fun e => some e.id != rooms.boss)
  change ((Rng.nextItem eligible rng).1.map (·.id)) = some id at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm : e ∈ eligible := by
    generalize eligible = pool at he ⊢
    cases pool with
    | nil => simp [Rng.nextItem] at he
    | cons x xs =>
      have hlt := Rng.nextInt_lt rng (n := (x :: xs).length) (by simp)
      change (x :: xs)[(rng.nextInt (x :: xs).length).1]? = some e at he
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at he
      exact he ▸ List.getElem_mem hlt
  apply Ne.symm
  simpa using (List.mem_filter.mp hm).2

/-- A nonempty eligible pool adds exactly one draw, even for a forced second boss. -/
theorem doubleBoss_draw (spec : ActRosterSpec) (rooms : ActRoomSet) (rng : Rng)
    (h : ∃ e ∈ spec.bossEncounters, some e.id ≠ rooms.boss) :
    (applyDoubleBoss spec rooms rng).2.counter = rng.counter + 1 ∧
    (applyDoubleBoss spec rooms rng).1.secondBoss.isSome = true := by
  obtain ⟨e, he, hne⟩ := h
  let eligible := spec.bossEncounters.filter (fun e => some e.id != rooms.boss)
  have hm : e ∈ eligible := List.mem_filter.mpr ⟨he, by simp [hne]⟩
  change (Rng.nextItem eligible rng).2.counter = _ ∧
    ((Rng.nextItem eligible rng).1.map (·.id)).isSome = true
  generalize eligible = pool at hm ⊢
  cases pool with
  | nil => simp at hm
  | cons x xs =>
    have hlt := Rng.nextInt_lt rng (n := (x :: xs).length) (by simp)
    refine ⟨Rng.nextInt_counter rng (x :: xs).length, ?_⟩
    change ((x :: xs)[(rng.nextInt (x :: xs).length).1]?.map (·.id)).isSome = true
    rw [List.getElem?_eq_getElem hlt]
    exact Option.isSome_some


/-- A successful ballot chooses a submitted destination and advances only
    the independent map selection stream, exactly once. -/
theorem party_vote_draw (run next : PartyRun) (reg : RunRelicRegistry)
    (votes : List MapCoord) (dest : MapCoord) (h : run.resolveMapVote reg votes = .ok (dest,next)) :
    dest ∈ votes ∧ next.mapSelection.counter = run.mapSelection.counter + 1 ∧
      next.nav = run.nav ∧ next.rooms = run.rooms := by
  cases hc : run.nav.travelable reg with
  | error =>
    by_cases hr : run.allAt .map <;> by_cases hl : votes.length = run.seats.length <;>
      simp [PartyRun.resolveMapVote, hr, hl, hc, bind, Except.bind, throw, MonadExcept.throw] at h
  | ok choices =>
    by_cases hr : run.allAt .map <;> by_cases hl : votes.length = run.seats.length <;>
      by_cases ha : votes.all choices.contains <;>
        simp [PartyRun.resolveMapVote, hr, hl, hc, ha, bind, Except.bind, pure, Except.pure,
          throw, MonadExcept.throw] at h
    cases votes with
    | nil => simp [Rng.nextItem] at h
    | cons x xs =>
      have lt := Rng.nextInt_lt run.mapSelection (n := (x :: xs).length) (by simp)
      simp only [Rng.nextItem, List.getElem?_eq_getElem lt] at h
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨List.getElem_mem lt, Rng.nextInt_counter run.mapSelection (x :: xs).length, rfl, rfl⟩

/-- Resolving a personal action cannot rewrite another slot's player or
    pending choices, even if both players have the same character. -/
theorem party_update_other_slot (run next : PartyRun) (i j : Nat) (s : Expedition)
    (hne : i ≠ j) (h : run.updateSeat i s = .ok next) :
    next.nav.runState.players[j]? = run.nav.runState.players[j]? ∧ next.seats[j]? = run.seats[j]? := by
  unfold PartyRun.updateSeat at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> simp at h
  subst next
  simp [hne]

end Sts2Proofs
