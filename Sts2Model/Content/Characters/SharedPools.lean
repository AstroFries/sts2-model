/-
  Shared character-independent run pools (shared relics, colorless shop cards,
  shared potions) and reusable `CharacterTemplate` abstraction.
-/
import Sts2Model.Run.Expedition

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Combat Sts2Model.Run

abbrev RelicPoolRow := String × RelicRarity × Nat × Bool × Bool

/-- Relic ID, rarity, required epoch bit (0 if ungated), shop eligibility, and solo floor ≥41 ban. -/
def sharedRelicPoolRows : List RelicPoolRow := [
  ("AKABEKO", .uncommon, 0, true, false),
  ("AMETHYST_AUBERGINE", .common, 0, false, true),
  ("ANCHOR", .common, 0, true, false),
  ("ART_OF_WAR", .rare, 0, true, false),
  ("BAG_OF_MARBLES", .common, 0, true, false),
  ("BAG_OF_PREPARATION", .common, 0, true, false),
  ("BEATING_REMNANT", .rare, 16, true, false),
  ("BELLOWS", .rare, 0, true, false),
  ("BELT_BUCKLE", .shop, 0, true, false),
  ("BLOOD_VIAL", .common, 0, true, false),
  ("BOOK_OF_FIVE_RINGS", .common, 2, true, true),
  ("BOWLER_HAT", .uncommon, 0, false, true),
  ("BREAD", .shop, 0, true, false),
  ("BRONZE_SCALES", .common, 0, true, false),
  ("BURNING_STICKS", .shop, 0, true, false),
  ("CANDELABRA", .uncommon, 0, true, false),
  ("CAPTAINS_WHEEL", .rare, 0, true, false),
  ("CAULDRON", .shop, 0, true, false),
  ("CENTENNIAL_PUZZLE", .common, 0, true, false),
  ("CHANDELIER", .rare, 0, true, false),
  ("CHEMICAL_X", .shop, 0, true, false),
  ("CLOAK_CLASP", .rare, 0, true, false),
  ("DINGY_RUG", .shop, 0, true, false),
  ("DOLLYS_MIRROR", .shop, 0, true, false),
  ("DRAGON_FRUIT", .shop, 0, true, true),
  ("ETERNAL_FEATHER", .uncommon, 0, true, false),
  ("FESTIVE_POPPER", .common, 4, true, false),
  ("FRESNEL_LENS", .event, 0, true, false),
  ("FROZEN_EGG", .rare, 0, true, true),
  ("GAMBLING_CHIP", .rare, 0, true, false),
  ("GAME_PIECE", .rare, 0, true, false),
  ("GHOST_SEED", .shop, 0, true, false),
  ("GIRYA", .rare, 0, true, true),
  ("GNARLED_HAMMER", .shop, 0, true, false),
  ("GORGET", .common, 0, true, false),
  ("GREMLIN_HORN", .uncommon, 0, true, false),
  ("HAPPY_FLOWER", .common, 0, true, false),
  ("HORN_CLEAT", .uncommon, 0, true, false),
  ("ICE_CREAM", .rare, 2, true, false),
  ("INTIMIDATING_HELMET", .rare, 1, true, false),
  ("JOSS_PAPER", .uncommon, 16, true, false),
  ("JUZU_BRACELET", .common, 0, true, true),
  ("KIFUDA", .shop, 0, true, false),
  ("KUNAI", .rare, 0, true, false),
  ("KUSARIGAMA", .uncommon, 2, true, false),
  ("LANTERN", .common, 0, true, false),
  ("LASTING_CANDY", .uncommon, 0, true, true),
  ("LAVA_LAMP", .shop, 0, true, false),
  ("LEES_WAFFLE", .shop, 0, true, false),
  ("LETTER_OPENER", .uncommon, 0, true, false),
  ("LIZARD_TAIL", .rare, 0, true, false),
  ("LOOMING_FRUIT", .ancient, 0, true, false),
  ("LUCKY_FYSH", .uncommon, 0, false, true),
  ("MANGO", .rare, 0, true, false),
  ("MEAL_TICKET", .common, 0, true, true),
  ("MEAT_ON_THE_BONE", .rare, 0, true, false),
  ("MEMBERSHIP_CARD", .shop, 0, true, false),
  ("MERCURY_HOURGLASS", .uncommon, 0, true, false),
  ("MINIATURE_CANNON", .uncommon, 8, true, false),
  ("MINIATURE_TENT", .shop, 0, true, false),
  ("MOLTEN_EGG", .rare, 0, true, true),
  ("MUMMIFIED_HAND", .rare, 0, true, false),
  ("MYSTIC_LIGHTER", .shop, 0, true, false),
  ("NUNCHAKU", .uncommon, 0, true, false),
  ("ODDLY_SMOOTH_STONE", .common, 0, true, false),
  ("OLD_COIN", .rare, 0, false, true),
  ("ORICHALCUM", .uncommon, 0, true, false),
  ("ORNAMENTAL_FAN", .uncommon, 0, true, false),
  ("ORRERY", .shop, 0, true, false),
  ("PANTOGRAPH", .uncommon, 0, true, false),
  ("PARRYING_SHIELD", .uncommon, 0, true, false),
  ("PEAR", .uncommon, 0, true, false),
  ("PEN_NIB", .uncommon, 0, true, false),
  ("PENDULUM", .common, 0, true, false),
  ("PERMAFROST", .uncommon, 0, true, false),
  ("PETRIFIED_TOAD", .uncommon, 0, true, false),
  ("PLANISPHERE", .uncommon, 0, true, true),
  ("POCKETWATCH", .rare, 0, true, false),
  ("POTION_BELT", .common, 0, true, false),
  ("PRAYER_WHEEL", .rare, 0, true, false),
  ("PUNCH_DAGGER", .shop, 0, true, false),
  ("RAINBOW_RING", .rare, 0, true, false),
  ("RAZOR_TOOTH", .rare, 0, true, false),
  ("RED_MASK", .common, 0, true, false),
  ("REGAL_PILLOW", .common, 0, true, false),
  ("REPTILE_TRINKET", .uncommon, 1, true, false),
  ("RINGING_TRIANGLE", .shop, 0, true, false),
  ("RIPPLE_BASIN", .uncommon, 4, true, false),
  ("ROYAL_STAMP", .shop, 0, true, false),
  ("SCREAMING_FLAGON", .shop, 0, true, false),
  ("SHOVEL", .rare, 0, true, true),
  ("SHURIKEN", .rare, 0, true, false),
  ("SLING_OF_COURAGE", .shop, 0, true, false),
  ("SPARKLING_ROUGE", .uncommon, 0, true, false),
  ("STONE_CALENDAR", .rare, 0, true, false),
  ("STONE_CRACKER", .uncommon, 0, true, false),
  ("STRAWBERRY", .common, 0, true, false),
  ("STRIKE_DUMMY", .common, 0, true, false),
  ("STURDY_CLAMP", .rare, 0, true, false),
  ("THE_ABACUS", .shop, 0, true, false),
  ("THE_COURIER", .rare, 0, false, false),
  ("TINY_MAILBOX", .uncommon, 16, true, false),
  ("TOOLBOX", .shop, 0, true, false),
  ("TOXIC_EGG", .rare, 0, true, true),
  ("TUNGSTEN_ROD", .rare, 8, true, false),
  ("TUNING_FORK", .uncommon, 0, true, false),
  ("UNCEASING_TOP", .rare, 0, true, false),
  ("UNSETTLING_LAMP", .rare, 1, true, false),
  ("VAJRA", .common, 0, true, false),
  ("VAMBRACE", .uncommon, 0, true, false),
  ("VENERABLE_TEA_SET", .common, 0, true, false),
  ("VERY_HOT_COCOA", .ancient, 0, true, false),
  ("VEXING_PUZZLEBOX", .rare, 4, true, false),
  ("WAR_PAINT", .common, 0, true, false),
  ("WHETSTONE", .common, 0, true, false),
  ("WHITE_BEAST_STATUE", .rare, 0, true, true),
  ("WHITE_STAR", .rare, 8, true, true),
  ("WING_CHARM", .shop, 0, true, false),
]

/-- Colorless card ID, type, original rarity, unlock bit (0 if ungated), and MultiplayerOnly. -/
def colorlessShopCardRows : List (String × CardType × CardRarity × Nat × Bool) := [
  ("ALCHEMIZE", .skill, .rare, 8, false),
  ("ANOINTED", .skill, .rare, 16, false),
  ("AUTOMATION", .power, .uncommon, 1, false),
  ("BEACON_OF_HOPE", .power, .rare, 0, true),
  ("BEAT_DOWN", .skill, .rare, 4, false),
  ("BELIEVE_IN_YOU", .skill, .uncommon, 0, true),
  ("BOLAS", .attack, .rare, 0, false),
  ("CALAMITY", .power, .rare, 16, false),
  ("CATASTROPHE", .skill, .uncommon, 1, false),
  ("COORDINATE", .skill, .uncommon, 0, true),
  ("DARK_SHACKLES", .skill, .uncommon, 0, false),
  ("DISCOVERY", .skill, .uncommon, 0, false),
  ("DRAMATIC_ENTRANCE", .attack, .uncommon, 0, false),
  ("ENTROPY", .power, .rare, 1, false),
  ("EQUILIBRIUM", .skill, .uncommon, 0, false),
  ("ETERNAL_ARMOR", .power, .rare, 2, false),
  ("FASTEN", .power, .uncommon, 0, false),
  ("FINESSE", .skill, .uncommon, 0, false),
  ("FISTICUFFS", .attack, .uncommon, 0, false),
  ("FLASH_OF_STEEL", .attack, .uncommon, 0, false),
  ("GANG_UP", .attack, .uncommon, 0, true),
  ("GOLD_AXE", .attack, .rare, 0, false),
  ("HAND_OF_GREED", .attack, .rare, 0, false),
  ("HIDDEN_GEM", .skill, .rare, 0, false),
  ("HUDDLE_UP", .skill, .uncommon, 0, true),
  ("IMPATIENCE", .skill, .uncommon, 0, false),
  ("INTERCEPT", .skill, .uncommon, 0, true),
  ("JACK_OF_ALL_TRADES", .skill, .uncommon, 0, false),
  ("JACKPOT", .attack, .rare, 2, false),
  ("KNOCKDOWN", .attack, .rare, 0, true),
  ("LIFT", .skill, .uncommon, 0, true),
  ("MASTER_OF_STRATEGY", .skill, .rare, 0, false),
  ("MAYHEM", .power, .rare, 0, false),
  ("MIMIC", .skill, .rare, 0, true),
  ("MIND_BLAST", .attack, .uncommon, 0, false),
  ("MY_SHINIES", .attack, .rare, 0, false),
  ("NOSTALGIA", .power, .rare, 8, false),
  ("OMNISLICE", .attack, .uncommon, 0, false),
  ("PANACHE", .power, .uncommon, 0, false),
  ("PANIC_BUTTON", .skill, .uncommon, 0, false),
  ("PREP_TIME", .power, .uncommon, 2, false),
  ("PRODUCTION", .skill, .uncommon, 0, false),
  ("PROLONG", .skill, .uncommon, 0, false),
  ("PROWESS", .power, .uncommon, 4, false),
  ("PURITY", .skill, .uncommon, 0, false),
  ("RALLY", .skill, .rare, 0, true),
  ("REND", .attack, .rare, 4, false),
  ("RESTLESSNESS", .skill, .uncommon, 0, false),
  ("ROLLING_BOULDER", .power, .rare, 0, false),
  ("SALVO", .attack, .uncommon, 0, false),
  ("SCRAWL", .skill, .rare, 8, false),
  ("SECRET_TECHNIQUE", .skill, .rare, 0, false),
  ("SECRET_WEAPON", .skill, .rare, 0, false),
  ("SEEKER_STRIKE", .attack, .uncommon, 0, false),
  ("SHOCKWAVE", .skill, .uncommon, 0, false),
  ("SPLASH", .skill, .rare, 16, false),
  ("STRATAGEM", .power, .uncommon, 0, false),
  ("TAG_TEAM", .attack, .uncommon, 0, true),
  ("THE_BALL", .attack, .uncommon, 0, true),
  ("THE_BOMB", .skill, .uncommon, 0, false),
  ("THE_GAMBIT", .skill, .rare, 0, false),
  ("THINKING_AHEAD", .skill, .uncommon, 0, false),
  ("THRUMMING_HATCHET", .attack, .uncommon, 0, false),
  ("ULTIMATE_DEFEND", .skill, .uncommon, 0, false),
  ("ULTIMATE_STRIKE", .attack, .uncommon, 0, false),
  ("VOLLEY", .attack, .uncommon, 0, false),
]

/-- Shared potion ID, original rarity, and unlock bit (0 if ungated). -/
def sharedRewardPotionRows : List (String × String × Nat) := [
  ("ATTACK_POTION", "common", 0),
  ("BEETLE_JUICE", "rare", 16),
  ("BLESSING_OF_THE_FORGE", "uncommon", 0),
  ("BLOCK_POTION", "common", 0),
  ("BOTTLED_POTENTIAL", "rare", 0),
  ("CLARITY", "uncommon", 0),
  ("COLORLESS_POTION", "common", 0),
  ("CURE_ALL", "uncommon", 0),
  ("DEXTERITY_POTION", "common", 0),
  ("DISTILLED_CHAOS", "rare", 0),
  ("DROPLET_OF_PRECOGNITION", "rare", 16),
  ("DUPLICATOR", "uncommon", 0),
  ("ENERGY_POTION", "common", 0),
  ("ENTROPIC_BREW", "rare", 0),
  ("EXPLOSIVE_AMPOULE", "common", 0),
  ("FAIRY_IN_A_BOTTLE", "rare", 0),
  ("FIRE_POTION", "common", 0),
  ("FLEX_POTION", "common", 0),
  ("FORTIFIER", "uncommon", 0),
  ("FRUIT_JUICE", "rare", 0),
  ("FYSH_OIL", "uncommon", 0),
  ("GAMBLERS_BREW", "uncommon", 0),
  ("GIGANTIFICATION_POTION", "rare", 0),
  ("HEART_OF_IRON", "uncommon", 0),
  ("LIQUID_BRONZE", "uncommon", 0),
  ("LIQUID_MEMORIES", "rare", 0),
  ("LUCKY_TONIC", "rare", 0),
  ("MAZALETHS_GIFT", "rare", 16),
  ("OROBIC_ACID", "rare", 0),
  ("POTION_OF_BINDING", "uncommon", 0),
  ("POWDERED_DEMISE", "uncommon", 32),
  ("POWER_POTION", "common", 0),
  ("RADIANT_TINCTURE", "uncommon", 0),
  ("REGEN_POTION", "uncommon", 0),
  ("SHACKLING_POTION", "rare", 0),
  ("SHIP_IN_A_BOTTLE", "rare", 32),
  ("SKILL_POTION", "common", 0),
  ("SNECKO_OIL", "rare", 0),
  ("SPEED_POTION", "common", 0),
  ("STABLE_SERUM", "uncommon", 0),
  ("STRENGTH_POTION", "common", 0),
  ("SWIFT_POTION", "common", 0),
  ("TOUCH_OF_INSANITY", "uncommon", 32),
  ("VULNERABLE_POTION", "common", 0),
  ("WEAK_POTION", "common", 0),
]

structure ColorlessShopUnlocks where
  colorless1 : Bool := false
  colorless2 : Bool := false
  colorless3 : Bool := false
  colorless4 : Bool := false
  colorless5 : Bool := false
  deriving Repr, DecidableEq

private def ColorlessShopUnlocks.includes (u : ColorlessShopUnlocks) : Nat → Bool
  | 0 => true
  | 1 => u.colorless1
  | 2 => u.colorless2
  | 4 => u.colorless3
  | 8 => u.colorless4
  | 16 => u.colorless5
  | _ => false

/-- Unlocked solo colorless candidates in native order, before shop rarity selection. -/
def unlockedColorlessShopCards (u : ColorlessShopUnlocks) : List (String × CardType × CardRarity) :=
  soloEpochCardRows colorlessShopCardRows u.includes

/-- Colorless candidates before fixed Shop rarity slots. Preserve native order and exclude multiplayer-only cards. -/
def colorlessShopCards (u : ColorlessShopUnlocks) : List MerchantCardCandidate :=
  (unlockedColorlessShopCards u).map fun (entry, kind, rarity) => ⟨⟨ModelId.mkCard entry, rarity, none⟩, kind⟩

/-- Reusable static character template bundling starter stats/deck with native run pool derivation. -/
structure CharacterTemplate (Unlocks : Type) where
  characterId         : ModelId
  label               : String
  startingHp          : Nat
  startingGold        : Nat
  baseOrbSlots        : Nat := 0
  baseArrowSlots      : Nat := 0
  startingRelics      : List ModelId
  startingDeckEntries : List String
  poolSpec            : Unlocks → Except String CharacterPoolSpec

def CharacterTemplate.instantiateStarterDeck {Unlocks : Type} (tpl : CharacterTemplate Unlocks)
    (env : EffectEnv) (owner : PlayerId) (firstId : CardInstanceId := 1) :
    Option (List CardInstance × CardInstanceId) :=
  let rec go : List String → CardInstanceId → Option (List CardInstance × CardInstanceId)
    | [], nextId => some ([], nextId)
    | entry :: rest, nextId => do
        let card ← env.cardFactory entry owner nextId
        let (tail, finalId) ← go rest (nextId + 1)
        pure ({ card with isCanonical := false } :: tail, finalId)
  go tpl.startingDeckEntries firstId

/-- Instantiate the persistent starter `Player` with deck, starter relics, empty potion slots, and slot capacities. -/
def CharacterTemplate.mkStarterPlayer {Unlocks : Type} (tpl : CharacterTemplate Unlocks)
    (env : EffectEnv) (pid : PlayerId := 1) (cid : CreatureId := 101) (firstCardId : CardInstanceId := 1) :
    Option (Player × CardInstanceId) := do
  let (deck, nextId) ← tpl.instantiateStarterDeck env pid firstCardId
  let player : Player :=
    { playerId := pid
      creatureId := cid
      characterId := tpl.characterId
      deck := deck
      relics := tpl.startingRelics.map fun mid => { modelId := mid, rarity := .starter }
      potions := [none, none, none]
      baseOrbSlots := tpl.baseOrbSlots
      baseArrowSlots := tpl.baseArrowSlots
      gold := tpl.startingGold }
  pure (player, nextId)

/-- Revealed epochs relevant to character + shared relic grab bags (`Epoch3` / `Epoch6`). -/
structure CharacterRelicUnlocks where
  relic1 : Bool := false
  relic2 : Bool := false
  relic3 : Bool := false
  relic4 : Bool := false
  relic5 : Bool := false
  char3  : Bool := false
  char6  : Bool := false
  deriving Repr, DecidableEq

def CharacterRelicUnlocks.includes (u : CharacterRelicUnlocks) : Nat → Bool
  | 0 => true
  | 1 => u.relic1
  | 2 => u.relic2
  | 4 => u.relic3
  | 8 => u.relic4
  | 16 => u.relic5
  | 32 => u.char3
  | 64 => u.char6
  | _ => false

/-- Revealed epochs relevant to single-player character reward & potion pools (`Epoch2/4/5/7` + `Potion1/2`). -/
structure CharacterRewardUnlocks where
  char2   : Bool := false
  char4   : Bool := false
  char5   : Bool := false
  char7   : Bool := false
  potion1 : Bool := false
  potion2 : Bool := false
  deriving Repr, DecidableEq

def CharacterRewardUnlocks.includes (u : CharacterRewardUnlocks) : Nat → Bool
  | 0 => true
  | 1 => u.char2
  | 2 => u.char4
  | 4 => u.char5
  | 8 => u.char7
  | 16 => u.potion1
  | 32 => u.potion2
  | _ => false

/-- Combined account epoch unlocks for any playable character's ordinary run pools. -/
structure CharacterNativeUnlocks where
  rewards   : CharacterRewardUnlocks := {}
  colorless : ColorlessShopUnlocks := {}
  relics    : CharacterRelicUnlocks := {}
  deriving Repr, DecidableEq

/-- Startup relic grab bags initialized via `UpFront` RNG before map generation. -/
structure CharacterStartupBags where
  shared   : RelicGrabBag
  personal : RelicGrabBag
  upfront  : Rng
  deriving Repr, DecidableEq

/-- Complete static out-of-combat pool & starter specification for a playable character. -/
structure CharacterPoolData where
  characterId         : ModelId
  label               : String
  startingHp          : Nat
  startingGold        : Nat
  baseOrbSlots        : Nat := 0
  baseArrowSlots      : Nat := 0
  startingRelics      : List ModelId
  startingDeckEntries : List String
  relicPoolRows       : List RelicPoolRow
  rewardCardRows      : List (String × CardType × CardRarity × Nat × Bool)
  classPotionRows     : List (String × String × Nat)
  deriving Repr, DecidableEq

def CharacterPoolData.rewardPotionRows (d : CharacterPoolData) : List (String × String × Nat) :=
  d.classPotionRows ++ sharedRewardPotionRows

private def filterUnlockedRelics (u : CharacterRelicUnlocks) (pool : List RelicPoolRow) : List RelicPoolRow :=
  pool.filter fun (_, _, epoch, _, _) => u.includes epoch

def CharacterPoolData.unlockedRelics (d : CharacterPoolData) (u : CharacterRelicUnlocks) :
    List RelicPoolRow × List RelicPoolRow :=
  (filterUnlockedRelics u sharedRelicPoolRows, filterUnlockedRelics u d.relicPoolRows)

private def startupRelicIds (rows : List RelicPoolRow) :=
  rows.map fun (id, rarity, _, _, _) => (rarity, ModelId.mkRelic id)

/-- RunManager.InitializeNewRun populates this just once, even in multiplayer. -/
def initializeSharedRelicBag (u : CharacterRelicUnlocks) (upfront : Rng) :=
  RelicGrabBag.fromOrderedStartupPool (startupRelicIds (filterUnlockedRelics u sharedRelicPoolRows)) upfront

/-- RelicGrabBag.cs:69–92. Each seat gets a new shuffle of shared then class relics. -/
def CharacterPoolData.initializePersonalRelicBag (d : CharacterPoolData) (u : CharacterRelicUnlocks)
    (upfront : Rng) :=
  let (shared, character) := d.unlockedRelics u
  let personal := (shared ++ character).filter fun (row : RelicPoolRow) => RelicGrabBag.isPersonalRarity row.2.1
  RelicGrabBag.fromOrderedStartupPool (startupRelicIds personal) upfront

def CharacterPoolData.initializeRelicBags (d : CharacterPoolData) (u : CharacterRelicUnlocks) (upfront : Rng) :
    Except String CharacterStartupBags := do
  let (shared, upfront) ← initializeSharedRelicBag u upfront
  let (personal, upfront) ← d.initializePersonalRelicBag u upfront
  return { shared, personal, upfront }

def CharacterPoolData.orderedCards (d : CharacterPoolData) (unlocks : CharacterRewardUnlocks)
    (templates : List CardInstance := []) : List (RewardCardCandidate × CardType) :=
  (soloEpochCardRows d.rewardCardRows unlocks.includes).map fun (entry, kind, rarity) =>
    let id := ModelId.mkCard entry
    let template := templates.find? (·.modelId == id)
    (⟨id, rarity, template⟩, kind)

def CharacterPoolData.rewardPotions (d : CharacterPoolData) (unlocks : CharacterRewardUnlocks) :
    Except String (List RewardPotionCandidate) := do
  let eligible := d.rewardPotionRows.filter fun (_, _, epoch) => unlocks.includes epoch
  eligible.mapM fun (entry, raw, _) => do
    let rarity ← match raw with
      | "common" => pure PotionRewardRarity.common
      | "uncommon" => pure .uncommon
      | "rare" => pure .rare
      | _ => throw s!"invalid canonical potion rarity for {entry}"
    return ({ modelId := ModelId.mkPotion entry, rarity } : RewardPotionCandidate)

def CharacterPoolData.rewardPools (d : CharacterPoolData) (unlocks : CharacterRewardUnlocks)
    (templates : List CardInstance := []) : Except String StandardCombatRewardPools := do
  return { cards := (d.orderedCards unlocks templates).map Prod.fst, potions := ← d.rewardPotions unlocks }

def CharacterPoolData.merchantRelicRules (d : CharacterPoolData) (u : CharacterRelicUnlocks) (totalFloors : Nat) :
    List MerchantRelicRule :=
  let (shared, character) := d.unlockedRelics u
  (shared ++ character).filterMap
    fun (id, rarity, _, inShop, lateBanned) =>
      (nativeMerchantRelicPrice rarity).map fun price =>
        ⟨ModelId.mkRelic id, price, !(lateBanned && totalFloors ≥ 41), inShop⟩

def CharacterPoolData.merchantPools (d : CharacterPoolData) (u : CharacterNativeUnlocks) (totalFloors : Nat) :
    Except String StandardMerchantPools := do
  let potions ← d.rewardPotions u.rewards
  return {
    colored := (d.orderedCards u.rewards).map fun (candidate, kind) => ⟨candidate, kind⟩
    colorless := colorlessShopCards u.colorless
    potions
    relicRules := d.merchantRelicRules u.relics totalFloors }

def CharacterPoolData.poolSpec (d : CharacterPoolData) (u : CharacterNativeUnlocks) :
    Except String CharacterPoolSpec := do
  let potions ← d.rewardPotions u.rewards
  let (shared, character) := d.unlockedRelics u.relics
  let toNativeRow := fun (id, rarity, _, inShop, lateBanned) => ({ id, rarity, inShop, lateBanned } : NativeRelicRow)
  return {
    characterId := d.characterId
    label := d.label
    coloredCards := (d.orderedCards u.rewards).map fun (candidate, kind) => ⟨candidate, kind⟩
    colorlessCards := colorlessShopCards u.colorless
    potions
    sharedRelics := shared.map toNativeRow
    classRelics := character.map toNativeRow }

def CharacterPoolData.toTemplate (d : CharacterPoolData) : CharacterTemplate CharacterNativeUnlocks :=
  { characterId := d.characterId
    label := d.label
    startingHp := d.startingHp
    startingGold := d.startingGold
    baseOrbSlots := d.baseOrbSlots
    baseArrowSlots := d.baseArrowSlots
    startingRelics := d.startingRelics
    startingDeckEntries := d.startingDeckEntries
    poolSpec := d.poolSpec }

end Sts2Model.Content

/-- Initialize ordinary native run pools & relic grab bags for any playable character's `CharacterPoolData`. -/
def Sts2Model.Run.Expedition.initializeCharacterNativePools (s : Sts2Model.Run.Expedition)
    (d : Sts2Model.Content.CharacterPoolData) (unlocks : Sts2Model.Content.CharacterNativeUnlocks) :
    Except String Sts2Model.Run.Expedition := do
  let spec ← d.poolSpec unlocks
  s.initializeNativeRunPools spec
