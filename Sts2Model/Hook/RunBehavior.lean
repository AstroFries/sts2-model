/-
  Out-of-combat Run Relic behavior dispatch types (`RunRelicBehavior`, `RunRelicRegistry`,
  `DeckEnchantment`, `RunCardStage`, `RunRoomEnteredEffect`).
  Zero `Run/`, `Combat/`, or `Content/` imports so `Run/` remains strictly decoupled from `Content/`.
-/
import Sts2Model.Model.State

namespace Sts2Model.Hook

open Sts2Model.Core
open Sts2Model.Model

/-- Permanent enchantments implemented by the run command. All are nonstackable. -/
inductive DeckEnchantment where
  | goopy | instinct | momentum | sharp | adroit | nimble | swift | glam | royallyApproved
  | imbued | tezcatarasEmber | clone | sown | slither | spiral | steady
  | perfectFit | soulsPower | vigorous | corrupted
  deriving Repr, DecidableEq

namespace DeckEnchantment

def modelId : DeckEnchantment → ModelId
  | .goopy => ModelId.mkEnchantment "GOOPY"
  | .instinct => ModelId.mkEnchantment "INSTINCT"
  | .momentum => ModelId.mkEnchantment "MOMENTUM"
  | .sharp => ModelId.mkEnchantment "SHARP"
  | .adroit => ModelId.mkEnchantment "ADROIT"
  | .nimble => ModelId.mkEnchantment "NIMBLE"
  | .swift => ModelId.mkEnchantment "SWIFT"
  | .glam => ModelId.mkEnchantment "GLAM"
  | .royallyApproved => ModelId.mkEnchantment "ROYALLY_APPROVED"
  | .imbued => ModelId.mkEnchantment "IMBUED"
  | .tezcatarasEmber => ModelId.mkEnchantment "TEZCATARAS_EMBER"
  | .clone => ModelId.mkEnchantment "CLONE"
  | .sown => ModelId.mkEnchantment "SOWN"
  | .slither => ModelId.mkEnchantment "SLITHER"
  | .spiral => ModelId.mkEnchantment "SPIRAL"
  | .steady => ModelId.mkEnchantment "STEADY"
  | .perfectFit => ModelId.mkEnchantment "PERFECT_FIT"
  | .soulsPower => ModelId.mkEnchantment "SOULS_POWER"
  | .vigorous => ModelId.mkEnchantment "VIGOROUS"
  | .corrupted => ModelId.mkEnchantment "CORRUPTED"

def fromModelId (mid : ModelId) : Option DeckEnchantment :=
  if mid.category != ModelCategory.enchantment.slug then none
  else match mid.entry with
    | "GOOPY" => some .goopy
    | "INSTINCT" => some .instinct
    | "MOMENTUM" => some .momentum
    | "SHARP" => some .sharp
    | "ADROIT" => some .adroit
    | "NIMBLE" => some .nimble
    | "SWIFT" => some .swift
    | "GLAM" => some .glam
    | "ROYALLY_APPROVED" => some .royallyApproved
    | "IMBUED" => some .imbued
    | "TEZCATARAS_EMBER" => some .tezcatarasEmber
    | "CLONE" => some .clone
    | "SOWN" => some .sown
    | "SLITHER" => some .slither
    | "SPIRAL" => some .spiral
    | "STEADY" => some .steady
    | "PERFECT_FIT" => some .perfectFit
    | "SOULS_POWER" => some .soulsPower
    | "VIGOROUS" => some .vigorous
    | "CORRUPTED" => some .corrupted
    | _ => none

/-- `EnchantmentModel.CanEnchant` plus the concrete tag/type restriction. -/
def canEnchant (kind : DeckEnchantment) (card : CardInstance) (inDeck : Bool := true) : Bool :=
  card.enchantment.isNone && !(inDeck && card.hasKeyword .unplayable) &&
    (match card.cardType with | .status | .curse | .quest => false | _ => true) &&
    (match kind with
     | .goopy => card.hasTag .defend
     | .adroit | .swift | .glam | .tezcatarasEmber | .clone | .sown | .steady | .perfectFit => true
     | .soulsPower => card.hasKeyword .exhaust
     | .slither => !card.hasKeyword .unplayable && !card.energyCost.costsX
     | .spiral => card.rarity == .basic && (card.hasTag .strike || card.hasTag .defend)
     | .nimble => card.gainsBlock
     | .instinct | .momentum | .sharp | .vigorous | .corrupted => card.cardType == .attack
     | .royallyApproved => card.cardType == .attack || card.cardType == .skill
     | .imbued => card.cardType == .skill)

/-- `CardCmd.Enchant` first attaches, then invokes `ModifyCard` (`Goopy`, `RoyallyApproved`,
    `TezcatarasEmber`, `Steady`, `SoulsPower`). -/
def applyToCard (kind : DeckEnchantment) (amount : Int) (card : CardInstance)
    (inDeck : Bool) : Except String CardInstance :=
  if kind.canEnchant card inDeck then
    let attached := { card with enchantment := some { modelId := kind.modelId, amount } }
    let withKw := match kind with
      | .goopy => attached.addKeyword .exhaust
      | .steady => attached.addKeyword .retain
      | .soulsPower => attached.removeKeyword .exhaust
      | .royallyApproved => (attached.addKeyword .innate).addKeyword .retain
      | .tezcatarasEmber =>
          let delta := -attached.energyCost.getWithModifiers attached.isCanonical CostModifiers.none
          let ecost := attached.energyCost.upgradeBy delta
          ({ attached with energyCost := { ecost with wasJustUpgraded := false } }).addKeyword .eternal
      | _ => attached
    .ok withKw
  else .error s!"cannot enchant deck card {card.instanceId}"

def applyToDeckCard (kind : DeckEnchantment) (amount : Int) (card : CardInstance) : Except String CardInstance :=
  kind.applyToCard amount card true

private theorem addKeyword_preserves_identity (c : CardInstance) (kw : CardKeyword) :
    (c.addKeyword kw).instanceId = c.instanceId ∧ (c.addKeyword kw).ownerId = c.ownerId := by
  unfold CardInstance.addKeyword
  split <;> exact ⟨rfl, rfl⟩

private theorem removeKeyword_preserves_identity (c : CardInstance) (kw : CardKeyword) :
    (c.removeKeyword kw).instanceId = c.instanceId ∧ (c.removeKeyword kw).ownerId = c.ownerId :=
  ⟨rfl, rfl⟩

/-- Applying an enchantment cannot change the identity referenced by future combat copies. -/
theorem applyToDeckCard_preserves_identity (kind : DeckEnchantment) (amount : Int)
    (card next : CardInstance) (applied : kind.applyToDeckCard amount card = .ok next) :
    next.instanceId = card.instanceId ∧ next.ownerId = card.ownerId := by
  unfold applyToDeckCard applyToCard at applied
  split at applied
  · split at applied
    · cases applied; exact addKeyword_preserves_identity _ .exhaust
    · cases applied; exact addKeyword_preserves_identity _ .retain
    · cases applied; exact removeKeyword_preserves_identity _ .exhaust
    · cases applied
      have h1 := addKeyword_preserves_identity
        { card with enchantment := some { modelId := DeckEnchantment.modelId .royallyApproved, amount } } .innate
      have h2 := addKeyword_preserves_identity
        ({ card with enchantment := some { modelId := DeckEnchantment.modelId .royallyApproved, amount } }.addKeyword .innate) .retain
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · cases applied
      exact addKeyword_preserves_identity _ .eternal
    · cases applied; exact ⟨rfl, rfl⟩
  · contradiction

end DeckEnchantment

inductive DeckSelection where
  | all
  | basicTag (tag : CardTag)
  | range (minimum maximum : Nat)
  | shuffledRange (minimum maximum : Nat)
  | random (count : Nat)
  deriving Repr, DecidableEq

/-- Settlement relative to a fixed sequence of single-card deck additions. -/
inductive DeckGrantEffect where
  | none
  | removeFirst (count : Nat)
  | loseMaxHpFirst (amount : Nat)
  | gainGoldAfter (amount : Nat)
  deriving Repr, DecidableEq

/-- Custom rewards are populated in declaration order, then sorted for display.
    Encounter cards affect rarity pity; other cards use base odds. -/
inductive RunRewardSpec where
  | potion
  | relic
  | relicOfRarity (rarity : RelicRarity)
  | specificRelic (modelId : ModelId)
  | cards (encounter : Bool)
  | uniformCards (rarity : CardRarity)
  | colorlessCards
  | classUniformCards (characterId : ModelId) (rarity : CardRarity)
  | filteredClassCards (rarity : CardRarity) (cardType : CardType) (upgradeAll : Bool := false)
  deriving Repr, DecidableEq

inductive TransformSelection where
  | chosen (count : Nat) (upgrade : Bool)
  | chosenToCard (entry : String) (maxCount : Nat)
  | firstBasics (maxHpLoss : Nat)
  | allBasics
  | firstTranscendence (pairs : List (String × String))
  | allByModel (fromEntry toEntry : String) (preserveUpgrades : Bool := false)
  deriving Repr, DecidableEq

inductive GeneratedDeckPickup where
  | singleRare
  | chooseRare (extra : String)
  | chooseColorless
  deriving Repr, DecidableEq

inductive CombatRelicBonus where
  | inRoom (room : RoomType) (count : Nat)
  | onceInAct (act : Nat) (room : RoomType) (count : Nat)
  | onCountdown (count : Nat)
  deriving Repr, DecidableEq

inductive RunRelicPickup where
  | none
  | enchantDeck (kind : DeckEnchantment) (amount : Int) (selection : DeckSelection)
  | setGoldZero
  | gainGold (amount : Nat)
  | gainMaxHp (amount : Nat) (healFull : Bool := false)
  | gainMaxPotionSlots (count : Nat)
  | upgradeRandomDeckCards (cardType : Option CardType) (count : Nat) (hpLoss : Nat := 0)
  | upgradeDeckCards (count : Nat)
  | upgradeLastBasic (tags : List CardTag)
  | removeDeckCards (count : Nat) (damage : Nat := 0)
  | healPercent (percent : Nat)
  | grantDeckCards (entry : String) (count : Nat) (effect : DeckGrantEffect := .none)
  | duplicateDeckCard
  | stockPotions (slots count : Nat) (newSlotsOnly : Bool)
  | offerRewards (offers : List RunRewardSpec)
  | grantCardAndOfferRewards (entry : String) (offers : List RunRewardSpec)
  | generatedDeck (kind : GeneratedDeckPickup)
  | cardBundles (bonusCharacter : ModelId) (bonusCard : String)
  | classCardGrid (perRarity : Nat)
  | mixedClassRewards
  | upgradedClassCard (targets : List (String × String))
  | sampleThenGrant (pool : List String) (draws : Nat) (entry : String) (copies : Nat)
  | tryPotionAndGrant (potion card : String)
  | replacePath (solo multi : List MapPointType)
  | markCombatRooms (count : Nat)
  | multiplayerCardChoice (count : Nat)
  | storeDeckCards (count : Nat)
  | pullRelicsThenBasics (count : Nat) (basics : List (String × String × String))
  | waxRelics (count interval : Nat)
  | requiredRelicsThenCurse (soloPool partyPool : List String) (count : Nat) (curses : List String)
  | transformDeck (selection : TransformSelection)
  | replaceStarterRelic (upgrades : List (String × String)) (fallback : String)
  | initWuppy (defaultMaxHp : Nat := 60)
  deriving Repr, DecidableEq

/-- Original hooks operate on detached reward/merchant options or a previously unpiled card. -/
inductive RunCardStage where
  | reward (noHookUpgrades : Bool := false) (isCardReward : Bool := true) (noModifyHooks : Bool := false)
      (inCombatRoom : Bool := true)
  | merchant
  | addToDeck
  deriving Repr, DecidableEq

inductive RunCardModifierKind where
  | none
  | enchantDetached (kind : DeckEnchantment) (amount : Int) (rewardsOnly : Bool := false)
  | eggUpgrade (cardType : CardType) (baseOnlyOnAdd : Bool)
  | enchantRandomReward (kind : DeckEnchantment) (amount : Int)
  | lavaLampUpgrade
  | consumeRewardEnchant (kind : DeckEnchantment) (amount : Int) (maxUses : Nat := 1)
  | consumeRewardUpgrade (maxUses : Nat)
  deriving Repr, DecidableEq

inductive RunRoomEnteredEffect where
  | incrementInternalNatOnRoom (room : RoomType) (key : String)
  | resetCounterOnNonCombat
  | setInternalBoolOnRoom (room : RoomType) (key : String) (value : Bool)
  | healOnRoom (room : RoomType) (amount : Nat)
  | healPerDeckCardsOnRoom (room : RoomType) (perCards : Nat) (healPerBatch : Nat)
  | healOnUnknownMapPoint (amount : Nat)
  | gainGoldUntilPurchase (amount : Nat)
  deriving Repr, DecidableEq

inductive RunDeckCardAddedEffect where
  | healEveryNCards (every : Nat) (heal : Nat) (key : String)
  | gainGold (amount : Nat)
  | gainMaxHpFor (cardType : CardType) (amount : Nat)
  | cloneOnce
  deriving Repr, DecidableEq

inductive RestSiteOptionKind where
  | heal | smith | lift | dig | cook | clone | kindle | evolve | restore | hatch
  deriving Repr, DecidableEq, Inhabited

inductive RewardCardOfferKind where
  | regularEncounter
  | eliteEncounter
  | bossEncounter
  deriving Repr, DecidableEq

structure ExtraCombatCardRewardSpec where
  roomType  : RoomType
  offerKind : RewardCardOfferKind
  deriving Repr, DecidableEq

structure RunRelicBehavior where
  stackable                   : Bool := false
  rarity                      : Option RelicRarity := none
  initialCounter              : Int := -1
  pickup                      : RunRelicPickup := .none
  roomEntered                 : List RunRoomEnteredEffect := []
  suppressTreasureMaxVisits   : Option Nat := none
  cardModifier                : RunCardModifierKind := .none
  forcePotionReward           : Bool := false
  preventPotionProcurement    : Bool := false
  fillPotionsBeforeCombat     : Bool := false
  combatRelicBonus            : Option CombatRelicBonus := none
  replaceOnVictory            : Option (RoomType × Nat × ModelId) := none
  extraCombatCardRewards      : List ExtraCombatCardRewardSpec := []
  restSiteHealAdditive        : Dec := Dec.zero
  merchantPriceMultiplier     : Dec := Dec.one
  shouldRefillMerchant        : Bool := false
  purchaseAllOnShopEntry      : Bool := false
  goldGainMultiplier          : Dec := Dec.one
  afterGoldGainedMaxHp        : Nat := 0
  extraCombatGoldRewards      : List Nat := []
  onDeckCardAdded             : List RunDeckCardAddedEffect := []
  addColorlessToCardRewards   : Bool := false
  addClassesToCardRewards     : Bool := false
  sacrificeCardsForRelicEvery : Option Nat := none
  rerollCardRewards          : Bool := false
  bonusPowerCardEveryNCombats : Option (Nat × String) := none
  unknownRoomBlacklist        : List RoomType := []
  addsRestSiteOption          : Option RestSiteOptionKind := none
  restSiteLiftMax             : Option (Nat × String) := none
  restSiteHealRewards         : List RunRewardSpec := []
  afterRestHealMaxHp          : Nat := 0
  upgradeDeckOnVictory        : Option (RoomType × Nat) := none
  upgradeDeckEveryNCombats    : Option (RoomType × Nat) := none
  freeTravelMaxUses           : Option Nat := none
  disableOnPurchase           : Bool := false
  restSiteKindleAmount        : Option Nat := none
  restSiteEvolveTarget        : Option ModelId := none
  keepRemainingRestSiteOptions : Bool := false
  modeledInStandardRoom       : Bool := false
  modeledInStandardReward     : Bool := false
  deriving Repr, DecidableEq

def RunRelicBehavior.neutral : RunRelicBehavior := {}

abbrev RunRelicRegistry := ModelId → RunRelicBehavior

-- ============================================================================
-- Generic Ordinary / Shared Event Specifications (`EventModel.cs`)
-- ============================================================================

/-- Card-generation rules used by events calling `CardFactory.CreateForReward(..., 1, options)` then adding directly to deck. -/
inductive EventGeneratedCardKind where
  | colorlessDefaultOdds
  | classRareUniformNoUpgrade
  | classPowerDefaultOdds
  | classZeroCostDefaultOdds
  deriving Repr, DecidableEq

/-- Card-generation rules for `EventModel.SelectCardsToAddToDeckFromGrid`
    (`BrainLeech.cs:63–73`, `RoomFullOfCheese.cs:37–45`). -/
inductive EventGeneratedGridKind where
  | classDefaultOdds
  | classCommonUniform
  deriving Repr, DecidableEq

/-- Declarative bag-pull actions run during event initialization right after `CalculateVars`
    (`RelicTrader.cs:58–74`, `WelcomeToWongos.cs:91`). -/
inductive EventInitAction where
  | pullRelicsFromFront (count : Nat) (keyPrefix : String)
  | pullShopRelicOfRarity (rarity : RelicRarity) (key : String)
  deriving Repr, DecidableEq

/-- Atomic effect executed when a player selects an event option (`EventModel.cs`).
    All operations delegate to existing `Run/` acquisition, HP, gold, reward, and combat paths. -/
inductive EventEffect where
  | gainGold (amount : Nat)
  | gainGoldDec (amount : Dec)
  | loseGold (amount : Nat)
  | loseAllGold
  | gainMaxHp (amount : Nat)
  | loseMaxHp (amount : Nat)
  | loseMaxHpOrKill (amount : Nat)
  | heal (amount : Nat)
  | mimicRestSiteHeal
  | dealDamage (amount : Nat) (props : ValueProp)
  | addCard (entry : String)
  | addRandomCard (entries : List String)
  | addGeneratedRewardCard (kind : EventGeneratedCardKind)
  | addMadScience (cardType : CardType) (rider : String)
  | addRandomCurse
  | removeChosenCards (count : Nat)
  | removeChosenCardsMatching (tag : CardTag) (basicOnly : Bool) (count : Nat)
  | removeCardByInstanceId (instanceId : CardInstanceId)
  | upgradeChosenCards (count : Nat)
  | upgradeRandomDeckCard (upgradeAll : Bool)
  | upgradeRandomDeckCardsStable (count : Nat)
  | upgradeRandomDeckCardsDistinct (count : Nat)
  | downgradeRandomDeckCards (count : Nat)
  | cloneEntireDeck
  | transformChosenCardsRandom (count : Nat)
  | transformChosenBasicTo (entry : String)
  | enchantChosenCards (kind : DeckEnchantment) (amount : Int) (count : Nat)
  | enchantChosenCardsFiltered (kind : DeckEnchantment) (amount : Int) (count : Nat) (cardType : Option CardType)
  | obtainRelic (modelId : ModelId)
  | obtainRelicWithData (modelId : ModelId) (initialData : InternalData)
  | obtainRandomRelic (entries : List String)
  | pullAndObtainRelic
  | pullAndObtainShopRelic (rarity : RelicRarity)
  | removeRelicAt (index : Nat)
  | discardPotionAt (slot : Nat)
  | offerRewards (specs : List RunRewardSpec)
  | offerUniformPotion
  | offerSpecificPotion (entry : String) (count : Nat := 1)
  | offerPotionOfRarity (rarity : PotionRarity)
  | offerEventRngRelic
  | chooseGeneratedCardsGrid (kind : EventGeneratedGridKind) (generatedCount pickCount : Nat)
  | startCrystalSphere (divinationCount : Nat)
  | addWongoPoints (points : Nat)
  | abandonRun
  | completeAndRemoveDeckCards (modelId : ModelId) (firstOnly : Bool)
  | setExtraFlag (flag : String)
  deriving Repr, DecidableEq

/-- Encounter member specification used by shared combat events. -/
structure EventCombatMember where
  entry               : String
  minHp               : Nat
  maxHp               : Nat
  startingHpReduction : Nat := 0
  deriving Repr, DecidableEq

/-- Combat launch specification for `EventModel.EnterCombatWithoutExitingEvent`. -/
structure EventCombatLaunch where
  encounterId       : ModelId
  members           : List EventCombatMember
  openingMove       : Nat → Option String := fun _ => none
  slotName          : Nat → String := fun _ => ""
  extraSpecialCards : List String := []
  extraRunRewards   : List RunRewardSpec := []
  shouldGiveRewards : Bool := true
  fixedGoldReward   : Option Nat := none
  shouldResume      : Bool := false
  resumePage        : Option String := none

/-- One selectable option on an event page (`EventOption`). -/
structure EventOptionSpec where
  optionId    : String
  isLocked    : Bool := false
  effects     : List EventEffect := []
  /-- Evaluated against the post-effect state to update event `vars` and advance Event `Rng`. -/
  postVars    : RunState → Nat → Nat → InternalData → Rng → InternalData × Rng := fun _ _ _ vars rng => (vars, rng)
  /-- Evaluated against the post-effect `RunState` to choose the next page (`none` = finished). -/
  nextPage    : RunState → Option String := fun _ => none
  /-- Optional combat encounter triggered by this option (only valid on `isShared` events). -/
  enterCombat : Option (RunState → EventCombatLaunch) := none

/-- Data-driven ordinary/shared event specification (`Core.Models/EventModel.cs`). -/
structure EventSpec where
  id            : String
  isShared      : Bool := false
  /-- `Owner.CanUseOrRemovePotions = false` during active event (`RanwidTheElder`, `StoneOfAllTime`, `TheFutureOfPotions`). -/
  locksPotions  : Bool := false
  /-- `EventModel.IsAllowed`: receives `runState`, `currentHp`, `maxHp`, and `hasAvailableRelics`. -/
  isAllowed     : RunState → Nat → Nat → Bool → Bool := fun _ _ _ _ => true
  /-- Optional extended `IsAllowed` receiving `(unlockedClasses, isRelicTradable)`. -/
  isAllowedWithEnv : (Player → List ModelId) → (RelicInstance → Bool) → RunState → Nat → Nat → Bool → Bool :=
    fun _ _ _ _ _ _ => true
  /-- `EventModel.CalculateVars`: evaluated once upon entering the event with the seeded event `Rng`. -/
  calculateVars : RunState → Nat → Nat → Rng → InternalData × Rng := fun _ _ _ rng => (InternalData.empty, rng)
  /-- Optional extended `CalculateVars` receiving `(unlockedClasses, isRelicTradable)`. -/
  calculateVarsWithEnv : Option ((Player → List ModelId) → (RelicInstance → Bool) → RunState → Nat → Nat → Rng → InternalData × Rng) := none
  /-- Declarative relic-bag initialization pulls executed right after `calculateVars`. -/
  initActions   : List EventInitAction := []
  /-- Options for `(page, runState, currentHp, maxHp, vars)`. -/
  options       : String → RunState → Nat → Nat → InternalData → List EventOptionSpec
  /-- Resumption effects when a `shouldResume := true`, `shouldGiveRewards := false` event combat ends.
      Receives `(resumePage, enemyEscaped)`. -/
  onCombatResume : String → Bool → List EventEffect := fun _ _ => []

abbrev EventRegistry := String → Option EventSpec

end Sts2Model.Hook
