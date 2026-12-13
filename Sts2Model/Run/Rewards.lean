import Std.Data.HashSet.Basic
import Sts2Model.Model.Card
import Sts2Model.Run.Odds

namespace Sts2Model.Run

open Sts2Model.Core Sts2Model.Model

-- ============================================================================
-- Linked Reward Sets (`LinkedRewardSet.cs`)
-- ============================================================================

/-- A reward option inside a `LinkedRewardSet` (`LinkedRewardSet.cs`). -/
inductive RewardKind where
  | gold (amount : Nat)
  | card (modelId : ModelId)
  | relic (modelId : ModelId)
  | potion (modelId : ModelId)
  deriving Repr, DecidableEq, Inhabited

structure LinkedRewardSet (α : Type := RewardKind) where
  rewards : List α := []
  claimed : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace LinkedRewardSet

/-- Claiming one reward in a linked set claims that item and closes all linked alternatives. -/
def selectIndex (lrs : LinkedRewardSet α) (idx : Nat) : LinkedRewardSet α × Option α :=
  if lrs.claimed then (lrs, none)
  else match lrs.rewards[idx]? with
    | none   => (lrs, none)
    | some r => ({ rewards := [], claimed := true }, some r)

end LinkedRewardSet

-- ============================================================================
-- Card Reward Roll (`CardFactory.RollForUpgrade` & `CardReward`)
-- ============================================================================

/-- A0 `CardFactory.RollForUpgrade` compares a decimal cast of `NextFloat()` to its odds.
    For the nonnegative RNG samples, these are the largest floats whose .NET decimal cast is
    at most 0, 0.25, or 0.5 respectively. In particular, the successor of 0.25 rounds to 0.25. -/
def rollsCombatRewardUpgrade (actIndex : Nat) (rarity : CardRarity) (sample : Float32) : Bool :=
  let zeroOddsCutoff : UInt32 := 0x107D87B5
  let cutoff : UInt32 := if rarity == .rare then zeroOddsCutoff else
    match actIndex with
    | 0 => zeroOddsCutoff
    | 1 => 0x3E800001
    | _ => 0x3F000000
  decide (sample ≤ Float32.ofBits cutoff)

/-- An eligible model can participate in a reward roll even before its mutable card
    constructor is known. Templates affect claiming the offer, never the selection. -/
structure RewardCardCandidate where
  modelId : ModelId
  rarity : CardRarity
  template : Option CardInstance := none
  deriving Repr, DecidableEq

structure RolledRewardCard where
  candidate : RewardCardCandidate
  upgraded : Bool
  deriving Repr, DecidableEq

def RolledRewardCard.modelId (offer : RolledRewardCard) : ModelId := offer.candidate.modelId

def RewardCardCandidate.isCanonicalModel (card : RewardCardCandidate) : Bool :=
  card.modelId.category == ModelCategory.card.slug && card.template.all (fun template =>
    template.isCanonical && template.modelId == card.modelId && template.rarity == card.rarity &&
    template.upgradeLevel == 0 && template.deckVersionId.isNone && !template.isDupe &&
    template.enchantment.isNone && template.affliction.isNone)

/-- Ordered rarity buckets shared by rewards and the merchant's card type slots. -/
structure RewardRarityStock where
  common : Array RewardCardCandidate := #[]
  uncommon : Array RewardCardCandidate := #[]
  rare : Array RewardCardCandidate := #[]

def RewardRarityStock.get (stock : RewardRarityStock) : CardRarity → Array RewardCardCandidate
  | .common => stock.common
  | .uncommon => stock.uncommon
  | .rare => stock.rare
  | _ => #[]

def RewardRarityStock.set (stock : RewardRarityStock) (rarity : CardRarity)
    (cards : Array RewardCardCandidate) : RewardRarityStock :=
  match rarity with
  | .common => { stock with common := cards }
  | .uncommon => { stock with uncommon := cards }
  | .rare => { stock with rare := cards }
  | _ => stock

def RewardRarityStock.push (stock : RewardRarityStock) (card : RewardCardCandidate) : RewardRarityStock :=
  match card.rarity with
  | .common => { stock with common := stock.common.push card }
  | .uncommon => { stock with uncommon := stock.uncommon.push card }
  | .rare => { stock with rare := stock.rare.push card }
  | _ => stock

private def makeCombatRewardStock (candidates : List RewardCardCandidate) : Except String RewardRarityStock := do
  let mut seen : Std.HashSet ModelId := ∅
  let mut stock : RewardRarityStock := {}
  for card in candidates do
    unless card.isCanonicalModel do
      throw s!"invalid canonical combat reward card: {card.modelId}"
    -- `Except(blacklist)` also collapses repeated canonical cards, retaining the first occurrence.
    if !seen.contains card.modelId then
      seen := seen.insert card.modelId
      stock := stock.push card
  return stock

/-- CardFactory.cs:90–109,215–242. A uniform pick consumes one Rewards draw,
    even from a singleton. The blacklist is local to one offer. -/
def sampleDistinctCards (pool : List RewardCardCandidate) (count : Nat) (rng : Rng) :
    Except String (List RewardCardCandidate × Rng) :=
  match count with
  | 0 => .ok ([], rng)
  | n + 1 =>
    if h : 0 < pool.length then
      let card := pool[(rng.nextInt pool.length).1]'(Rng.nextInt_lt rng h)
      let rest := pool.filter (·.modelId != card.modelId)
      match sampleDistinctCards rest n (rng.nextInt pool.length).2 with
      | .error e => .error e
      | .ok (cards, next) => .ok (card :: cards, next)
    else .error "not enough distinct cards for a uniform reward"

def rollUniformCards (pool : List RewardCardCandidate) (rarity : CardRarity) (count : Nat)
    (rng : Rng) : Except String (List RolledRewardCard × Rng) := do
  let stock ← makeCombatRewardStock pool
  let (selected, next) ← sampleDistinctCards (stock.get rarity).toList count rng
  return (selected.map (⟨·, false⟩), next)

private def rewardRarityOrder : CardRarity → List CardRarity
  | .common => [.common, .uncommon, .rare]
  | .uncommon => [.uncommon, .rare, .common]
  | .rare => [.rare, .common, .uncommon]
  | _ => []

def RewardRarityStock.nextAvailable (stock : RewardRarityStock) (rolled : CardRarity) :
    Option { rarity : CardRarity // 0 < (stock.get rarity).size } :=
  (rewardRarityOrder rolled).findSome? fun rarity =>
    if h : 0 < (stock.get rarity).size then some ⟨rarity, h⟩ else none

private theorem rewardRarity_rare_wrap (stock : RewardRarityStock)
    (emptyRare : ¬ 0 < stock.rare.size) (hasCommon : 0 < stock.common.size) :
    (stock.nextAvailable .rare).map Subtype.val = some .common := by
  simp [RewardRarityStock.nextAvailable, rewardRarityOrder, List.findSome?, RewardRarityStock.get,
    emptyRare, hasCommon]

/-- Roll the three A0 regular or boss card choices, before reward modification hooks.
    Retain the original model and upgrade roll without constructing a mutable card.
    Rarity pity updates from the roll, not the fallback rarity. -/
def rollStandardCombatCardsCount (upgradeSpec : CardUpgradeLookup)
    (candidates : List RewardCardCandidate) (actIndex : Nat) (kind : CardRarityOddsType)
    (odds : CardRarityOddsF32) (rng : Rng) (count : Nat) (baseOddsOnly : Bool := false) :
    Except String (List RolledRewardCard × CardRarityOddsF32 × Rng) := do
  unless actIndex < 3 do throw "standard combat card rewards require act index 0, 1, or 2"
  unless kind == .regularEncounter || kind == .eliteEncounter || kind == .bossEncounter do
    throw "standard combat card rewards require regular, elite, or boss odds"
  if odds.isScarcity then throw "standard combat card rewards require A0 rarity odds"
  let mut stock ← makeCombatRewardStock candidates
  let mut cards := []
  let mut odds := odds
  let mut rng := rng
  for i in [:count] do
    -- `CardFactory.RollForRarity`: Other neither reads nor advances the encounter offset.
    let (rolled, nextOdds, rarityRng) := if baseOddsOnly then
        let (rarity, next) := CardRarityOddsF32.rollWithoutChangingFutureOdds
          { odds with currentValue := 0 } kind rng
        (rarity, odds, next)
      else odds.roll kind rng
    let some ⟨rarity, nonempty⟩ := stock.nextAvailable rolled |
      throw "not enough eligible cards for a standard combat reward"
    let bucket := stock.get rarity
    let selection := rarityRng.nextInt bucket.size
    let index := selection.1
    have inBounds : index < bucket.size := Rng.nextInt_lt rarityRng nonempty
    let card := bucket[index]'inBounds
    let (sample, nextRng) := CardRarityOddsF32.nextFloat selection.2
    let some (maxUpgrade, _) := upgradeSpec card.modelId.entry |
      throw s!"missing canonical reward upgrade cap: {card.modelId.entry}"
    let upgraded := maxUpgrade > 0 && rollsCombatRewardUpgrade actIndex rarity sample
    cards := ⟨card, upgraded⟩ :: cards
    if i + 1 < count then
      -- The canonical ID is now absent from every bucket, including on rarity wrap.
      stock := stock.set rarity (bucket.eraseIdx index inBounds)
    odds := nextOdds
    rng := nextRng
  return (cards.reverse, odds, rng)

def rollStandardCombatCards (upgradeSpec : CardUpgradeLookup)
    (candidates : List RewardCardCandidate) (actIndex : Nat) (kind : CardRarityOddsType)
    (odds : CardRarityOddsF32) (rng : Rng) :
    Except String (List RolledRewardCard × CardRarityOddsF32 × Rng) :=
  rollStandardCombatCardsCount upgradeSpec candidates actIndex kind odds rng 3

/-- Kaleidoscope.cs:22–28,33–49. Supply the other unlocked classes in pool ModelId
    order (the sort in ListExtensions.cs:22–30), each in its own native card order.
    Each shuffle starts from that same list. Each card gets a fresh blacklist, base
    regular odds and an upgrade roll (CardFactory.cs:90–104,215–262,290–307). -/
def rollMixedClassRewards (upgradeSpec : CardUpgradeLookup)
    (pools : List (List RewardCardCandidate)) (actIndex : Nat) (odds : CardRarityOddsF32)
    (nonCombat rewards : Rng) (finish : RolledRewardCard → Rng → Except String (CardInstance × Rng)) :
    Except String (List (List CardInstance) × Rng × Rng) := do
  let first := Rng.unstableShuffle pools nonCombat
  let a ← group first.1 rewards
  let second := Rng.unstableShuffle pools first.2
  let b ← group second.1 a.2
  return ([a.1, b.1], second.2, b.2)
where
  one (pool : List RewardCardCandidate) (rng : Rng) : Except String (CardInstance × Rng) := do
    let (cards, _, next) ← rollStandardCombatCardsCount upgradeSpec pool actIndex
      .regularEncounter odds rng 1 true
    let card :: _ := cards | throw "missing mixed-class reward card"
    -- Each CreateForReward(1) runs its modifiers before the next draw (WingCharm.cs:21–42).
    finish card next
  group (shuffled : List (List RewardCardCandidate)) (rng : Rng) :
      Except String (List CardInstance × Rng) := do
    let x :: y :: z :: _ := shuffled | throw "mixed-class rewards require three other classes"
    let a ← one x rng
    let b ← one y a.2
    let c ← one z b.2
    return ([a.1, b.1, c.1], c.2)

/-- `LastingCandy`: roll one Power card from reward candidates (preferring cards not already offered),
    using `CardFactory.CreateForReward(Owner, 1, ...)` semantics (`CreationSource.Other` / A0 rarity odds). -/
def rollLastingCandyPowerCard (upgradeSpec : CardUpgradeLookup)
    (candidates : List RewardCardCandidate) (cardTypeOf : ModelId → Except String CardType)
    (existing : List RolledRewardCard) (actIndex : Nat) (kind : CardRarityOddsType)
    (odds : CardRarityOddsF32) (rng : Rng) :
    Except String (Option RolledRewardCard × CardRarityOddsF32 × Rng) := do
  let powers ← candidates.filterM fun c => do return (← cardTypeOf c.modelId) == .power
  let uniquePowers := powers.filter fun c => !existing.any (·.modelId == c.modelId)
  let pool := if !uniquePowers.isEmpty then uniquePowers else powers
  if pool.isEmpty then return (none, odds, rng)
  let (rolled, nextOdds, nextRng) ← rollStandardCombatCardsCount upgradeSpec pool actIndex kind odds rng 1 true
  return (rolled.head?, nextOdds, nextRng)

-- ============================================================================
-- Standard Combat Rewards (`RewardsSet.WithRewardsFromRoom`, `PotionFactory`)
-- ============================================================================

inductive PotionRewardRarity where
  | common | uncommon | rare
  deriving Repr, DecidableEq

namespace PotionRewardRarity

/-- PotionFactory uses inclusive thresholds on the float result, unlike CardRarityOdds. -/
def fromSample (sample : Float32) : PotionRewardRarity :=
  if sample ≤ (0.1 : Float32) then .rare
  else if sample ≤ (0.35 : Float32) then .uncommon
  else .common

end PotionRewardRarity

structure RewardPotionCandidate where
  modelId : ModelId
  rarity : PotionRewardRarity
  deriving Repr, DecidableEq

/-- Full, ordered candidates after native eligibility/unlock and pool hooks have been resolved.
    For potions, the character pool precedes the shared pool. This is not a list of only modeled effects. -/
structure StandardCombatRewardPools where
  potions        : List RewardPotionCandidate
  cards          : List RewardCardCandidate
  colorlessCards : List RewardCardCandidate := []
  deriving Repr, DecidableEq

structure RolledCombatRewards where
  gold : Option Nat := none
  potion : Option ModelId := none
  cards : List RolledRewardCard := []
  potionOdds : PotionRewardOdds
  rarityOdds : CardRarityOddsF32
  rewardsRng : Rng
  deriving Repr, DecidableEq

def validOrderedPotionPool (pool : List RewardPotionCandidate) : Bool :=
  pool.all (·.modelId.category == ModelCategory.potion.slug) &&
    (pool.map (·.modelId)).eraseDups.length == pool.length

/-- PotionFactory rolls rarity first and samples from that rarity in original order. -/
def rollPotionCandidate (pool : List RewardPotionCandidate) (rng : Rng) :
    Except String (RewardPotionCandidate × Rng) := do
  let (sample, afterRarity) := CardRarityOddsF32.nextFloat rng
  let rarity := PotionRewardRarity.fromSample sample
  let choices := pool.filter (·.rarity == rarity)
  if h : 0 < choices.length then
    let picked := afterRarity.nextInt choices.length
    let candidate := choices[picked.1]'(Rng.nextInt_lt afterRarity h)
    return (candidate, picked.2)
  else throw s!"missing potion candidates for {repr rarity}"

/-- `PotionFactory.CreateRandomPotionsOutOfCombat` on the ordered, unlocked pool
    after any blacklist. An exhausted rolled rarity fails rather than wrapping. -/
def rollDistinctPotions (pool : List RewardPotionCandidate) (count : Nat) (rng : Rng) :
    Except String (List RewardPotionCandidate × Rng) :=
  if validOrderedPotionPool pool then go pool count rng
  else .error "invalid ordered potion reward pool"
where
  go (pool : List RewardPotionCandidate) (count : Nat) (rng : Rng) :
      Except String (List RewardPotionCandidate × Rng) :=
    match count with
    | 0 => .ok ([], rng)
    | n + 1 => do
      let (picked, next) ← rollPotionCandidate pool rng
      let remaining := if n = 0 then pool else pool.filter (·.modelId != picked.modelId)
      let (rest, finalRng) ← go remaining n next
      return (picked :: rest, finalRng)

/-- A0 monster-room gold proportions represented by the native encounter rules.
    RewardsSet.cs:225–230 omits the reward entirely at zero, before population. -/
inductive MonsterGoldShare where
  | full | half | none
  deriving Repr, DecidableEq

def rollMonsterGold (share : MonsterGoldShare) (rng : Rng) : Option Nat × Rng :=
  match share with
  | .none => (none, rng)
  | .half => let (n, r) := rng.nextInt 6; (some (5 + n), r)
  | .full => let (n, r) := rng.nextInt 11; (some (10 + n), r)

/-- `RewardsSet.WithRewardsFromRoom` rolls the drop first; population then happens in
    gold, potion, card order on the same player Rewards stream. Scope: ordinary A0
    monster rooms and bosses, no replacements or extras. Final bosses have no defaults. -/
def rollStandardCombatRewards (upgradeSpec : CardUpgradeLookup)
    (pool : StandardCombatRewardPools) (actIndex : Nat)
    (room : RoomType) (potionOdds : PotionRewardOdds) (rarityOdds : CardRarityOddsF32) (rng : Rng)
    (forcePotion : Bool := false) (share : MonsterGoldShare := .full) : Except String RolledCombatRewards := do
  unless actIndex < 3 && !rarityOdds.isScarcity &&
      (room == .monster || room == .elite || room == .boss) do
    throw "unmodeled standard combat reward context"
  if room == .boss && actIndex == 2 then
    return { potionOdds, rarityOdds, rewardsRng := rng }
  unless validOrderedPotionPool pool.potions do throw "invalid ordered potion reward pool"
  let (drops, potionOdds, afterDrop) := potionOdds.roll room rng forcePotion
  let (gold, afterGold, kind) : Option Nat × Rng × CardRarityOddsType :=
    if room == .monster then
      let (gold, next) := rollMonsterGold share afterDrop
      (gold, next, .regularEncounter)
    else if room == .elite then
      let (offset, next) := afterDrop.nextInt 11
      (some (35 + offset), next, .eliteEncounter)
    else (some 100, (afterDrop.nextInt 1).2, .bossEncounter)
  let (potion, afterPotion) ← if drops then do
    let (potion, next) ← rollPotionCandidate pool.potions afterGold
    pure (some potion.modelId, next)
  else pure (none, afterGold)
  let (cards, rarityOdds, rewardsRng) ← rollStandardCombatCards upgradeSpec pool.cards actIndex kind rarityOdds afterPotion
  return { gold, potion, cards, potionOdds, rarityOdds, rewardsRng }

theorem lastBoss_doesNotRollDefaults (upgradeSpec : CardUpgradeLookup)
    (pool : StandardCombatRewardPools) (odds : PotionRewardOdds)
    (rarity : CardRarityOddsF32) (rng : Rng) (forced : Bool) (h : rarity.isScarcity = false) :
    rollStandardCombatRewards upgradeSpec pool 2 .boss odds rarity rng forced =
      .ok { potionOdds := odds, rarityOdds := rarity, rewardsRng := rng } := by
  simp [rollStandardCombatRewards, h] <;> rfl

end Sts2Model.Run
