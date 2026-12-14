/-
  Out-of-combat Run Relic behavior definitions for starter, ancient, migrated run-only shared relics,
  and all Stage 1 Wave 1B shared relics, backed by a kernel-verified `Nodup` registry.
-/
import Std.Data.HashMap
import Sts2Model.Core.SortedList
import Sts2Model.Hook.RunBehavior
import Sts2Model.Catalog.Relics

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

private def starterStd (id : String) : String × RunRelicBehavior :=
  (id, { modeledInStandardRoom := true, modeledInStandardReward := true })

private def combatRunStd (id : String) (rarity : RelicRarity) (initialCounter : Int := -1) : String × RunRelicBehavior :=
  (id, { rarity := some rarity, initialCounter, modeledInStandardRoom := true, modeledInStandardReward := true })

private def generatedCurses :=
  ["CLUMSY", "DEBT", "DECAY", "DOUBT", "GUILTY", "INJURY", "NORMALITY", "REGRET", "SHAME", "WRITHE"]

/-- Neow.cs:68–110, in source order. Massive Scroll is multiplayer-only. -/
def soloNeowPositives : List String :=
  ["ARCANE_SCROLL", "BOOMING_CONCH", "FISHING_ROD", "GOLDEN_PEARL", "KALEIDOSCOPE",
   "LEAD_PAPERWEIGHT", "LOST_COFFER", "NEOWS_TORMENT", "NEW_LEAF", "PHIAL_HOLSTER",
   "PRECISE_SCISSORS", "SCROLL_BOXES", "WINGED_BOOTS"]

def soloNeowCurses : List String :=
  ["CURSED_PEARL", "DOWSING_ROD", "HEFTY_TABLET", "LARGE_CAPSULE", "LEAFY_POULTICE",
   "NEOWS_BONES", "NEOWS_SACRIFICE", "PRECARIOUS_SHEARS", "SILKEN_TRESS", "SILVER_CRUCIBLE"]

/-- Massive Scroll is multiplayer-only. Winged Boots and Silver Crucible
    are solo-only. Keep the order from Neow.cs:68–110 for both draws. -/
def neowPositives (multi : Bool) :=
  if multi then (soloNeowPositives.erase "WINGED_BOOTS").insertIdx 7 "MASSIVE_SCROLL"
  else soloNeowPositives

def neowCurses (multi : Bool) :=
  if multi then soloNeowCurses.erase "SILVER_CRUCIBLE" else soloNeowCurses

/-- Neow.cs:51–66 enumerates all six alternatives for Bones, not just the coin winners. -/
private def bonePool (multi : Bool) :=
  (neowCurses multi).erase "NEOWS_BONES" ++ neowPositives multi ++
    ["LAVA_ROCK", "NEOWS_TALISMAN", "NUTRITIOUS_OYSTER", "POMANDER", "SMALL_CAPSULE", "STONE_HUMIDIFIER"]

/-- Resolved event rewards and ancient choices. Counters are initialized once, on pickup. -/
def eventAncientRunEntries : List (String × RunRelicBehavior) :=
  let event (id : String) (counter : Int) : String × RunRelicBehavior :=
    (id, { rarity := some .event, initialCounter := counter
         , modeledInStandardRoom := true, modeledInStandardReward := true })
  let pickup (id : String) (rarity : RelicRarity) (effect : RunRelicPickup) : String × RunRelicBehavior :=
    (id, { rarity := some rarity, pickup := effect
         , modeledInStandardRoom := true, modeledInStandardReward := true })
  [ event "BATH_ROBES" 0
  , combatRunStd "BATH_TOWEL" .event
  , ("BIG_MUSHROOM", { rarity := some .event, pickup := .gainMaxHp 20
                     , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "BIIIG_HUG" .ancient (.removeDeckCards 4)
  , ("BING_BONG", { rarity := some .event, onDeckCardAdded := [.cloneOnce]
                  , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "BLOOD_SOAKED_ROSE" .ancient (.grantDeckCards "ENTHRALLED" 1)
  , event "BONE_TEA" 1
  , combatRunStd "CHOSEN_CHEESE" .event
  , combatRunStd "CROSSBOW" .ancient
  , pickup "CURSED_PEARL" .ancient (.grantDeckCards "GREED" 1 (.gainGoldAfter 333))
  , ("DARKSTONE_PERIAPT", { rarity := some .event, onDeckCardAdded := [.gainMaxHpFor .curse 6]
                          , modeledInStandardRoom := true, modeledInStandardReward := true })
  , combatRunStd "DAUGHTER_OF_THE_WIND" .event
  , event "EMBER_TEA" 5
  , pickup "EMPTY_CAGE" .ancient (.removeDeckCards 2)
  , combatRunStd "FAKE_ANCHOR" .event
  , combatRunStd "FAKE_BLOOD_VIAL" .event
  , event "FAKE_HAPPY_FLOWER" 0
  , pickup "FAKE_LEES_WAFFLE" .event (.healPercent 10)
  , ("FAKE_MANGO", { rarity := some .event, pickup := .gainMaxHp 3
                   , modeledInStandardRoom := true, modeledInStandardReward := true })
  , combatRunStd "FAKE_ORICHALCUM" .event
  , combatRunStd "FAKE_SNECKO_EYE" .event
  , combatRunStd "FAKE_STRIKE_DUMMY" .event
  , ("FAKE_VENERABLE_TEA_SET",
      { rarity := some .event
      , roomEntered := [.setInternalBoolOnRoom .restSite InternalKey.venerableTeaSetArmed true]
      , modeledInStandardRoom := true, modeledInStandardReward := true })
  , combatRunStd "FORGOTTEN_SOUL" .event
  , pickup "FRAGRANT_MUSHROOM" .event (.upgradeRandomDeckCards none 2 15)
  , combatRunStd "HAND_DRILL" .event
  , ("IRON_CLUB", { rarity := some .ancient, initialCounter := 0
                  , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "JEWELRY_BOX" .ancient (.grantDeckCards "APOTHEOSIS" 1)
  , combatRunStd "LOST_WISP" .event
  , combatRunStd "MR_STRUGGLES" .event
  , pickup "NEOWS_TALISMAN" .ancient (.upgradeLastBasic [.strike, .defend])
  , pickup "NEOWS_TORMENT" .ancient (.grantDeckCards "NEOWS_FURY" 1)
  , combatRunStd "OBSIDIAN_VICE" .event
  , pickup "PAELS_HORN" .ancient (.grantDeckCards "RELAX" 2)
  , pickup "POMANDER" .ancient (.upgradeDeckCards 1)
  , pickup "PRECARIOUS_SHEARS" .ancient (.removeDeckCards 2 16)
  , pickup "PRECISE_SCISSORS" .ancient (.removeDeckCards 1)
  , pickup "PRESERVED_FOG" .ancient (.grantDeckCards "FOLLY" 1 (.removeFirst 3))
  , combatRunStd "ROYAL_POISON" .event
  , pickup "SAND_CASTLE" .ancient (.upgradeRandomDeckCards none 6)
  , pickup "SERE_TALON" .ancient (.grantDeckCards "WISH" 3 (.loseMaxHpFirst 9))
  , ("SIGNET_RING", { rarity := some .ancient, pickup := .gainGold 888
                    , modeledInStandardRoom := true, modeledInStandardReward := true })
  , combatRunStd "SNECKO_EYE" .ancient
  , ("STONE_HUMIDIFIER", { rarity := some .ancient, afterRestHealMaxHp := 5
                         , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "STORYBOOK" .ancient (.grantDeckCards "BRIGHTEST_FLAME" 1)
  , combatRunStd "SWORD_OF_JADE" .event
  , pickup "TANXS_WHISTLE" .ancient (.grantDeckCards "WHISTLE" 1)
  , combatRunStd "THROWING_AXE" .ancient
  , combatRunStd "THUMBSCREW" .event
  , combatRunStd "TORMENTOUS_COLLAR" .event
  , combatRunStd "VELVET_CHOKER" .ancient
  , ("WAR_HAMMER", { rarity := some .ancient, upgradeDeckOnVictory := some (.elite, 4)
                   , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "YUMMY_COOKIE" .ancient (.upgradeDeckCards 4)
  , pickup "ALCHEMICAL_COFFER" .ancient (.stockPotions 4 4 true)
  , ("BLACK_STAR", { rarity := some .ancient, combatRelicBonus := some (.inRoom .elite 1)
                   , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("DELICATE_FROND", { rarity := some .ancient, fillPotionsBeforeCombat := true
                       , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("DREAM_CATCHER", { rarity := some .event, restSiteHealRewards := [.cards true]
                      , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("LAVA_ROCK", { rarity := some .ancient, initialCounter := 0, combatRelicBonus := some (.onceInAct 0 .boss 2)
                  , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "LOST_COFFER" .ancient (.offerRewards [.cards false, .potion])
  , ("PAELS_TEARS", { rarity := some .ancient, initialCounter := 0
                    , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "PHIAL_HOLSTER" .ancient (.stockPotions 1 2 false)
  , event "POLLINOUS_CORE" 0
  , combatRunStd "SEAL_OF_GOLD" .ancient
  , pickup "SMALL_CAPSULE" .ancient (.offerRewards [.relic])
  , ("SOZU", { rarity := some .ancient, preventPotionProcurement := true
             , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("SWORD_OF_STONE", { rarity := some .event, initialCounter := 0
                       , replaceOnVictory := some (.elite, 5, ModelId.mkRelic "SWORD_OF_JADE")
                       , modeledInStandardRoom := true, modeledInStandardReward := true })
  , combatRunStd "THE_BOOT" .event
  , ("WONGOS_MYSTERY_TICKET",
      { rarity := some .event, initialCounter := 5, combatRelicBonus := some (.onCountdown 3)
        modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "ARCANE_SCROLL" .ancient (.generatedDeck .singleRare)
  , pickup "ASTROLABE" .ancient (.transformDeck (.chosen 3 true))
  , combatRunStd "DIVINE_DESTINY" .starter
  , pickup "GLASS_EYE" .ancient (.offerRewards
      [.uniformCards .common, .uniformCards .common, .uniformCards .uncommon,
       .uniformCards .uncommon, .uniformCards .rare])
  , pickup "HEFTY_TABLET" .ancient (.generatedDeck (.chooseRare "INJURY"))
  , pickup "LEAD_PAPERWEIGHT" .ancient (.generatedDeck .chooseColorless)
  , pickup "LEAFY_POULTICE" .ancient (.transformDeck (.firstBasics 12))
  , combatRunStd "MIGHTY_WINGS" .event
  , pickup "NEW_LEAF" .ancient (.transformDeck (.chosen 1 false))
  , pickup "PANDORAS_BOX" .ancient (.transformDeck .allBasics)
  , combatRunStd "STORYTELLER" .starter
  , combatRunStd "BLACK_BLOOD" .starter
  , combatRunStd "RING_OF_THE_DRAKE" .starter
  , combatRunStd "PHYLACTERY_UNBOUND" .starter
  , combatRunStd "INFUSED_CORE" .starter
  , pickup "ELECTRIC_SHRYMP" .ancient (.enchantDeck .imbued 1 (.range 1 1))
  , pickup "NUTRITIOUS_SOUP" .ancient (.enchantDeck .tezcatarasEmber 1 (.basicTag .strike))
  , pickup "CLAWS" .ancient (.transformDeck (.chosenToCard "MAUL" 6))
  , pickup "ARCHAIC_TOOTH" .ancient (.transformDeck (.firstTranscendence
      [ ("BASH", "BREAK"), ("NEUTRALIZE", "SUPPRESS"), ("UNLEASH", "PROTECTOR")
      , ("FALLING_STAR", "METEOR_SHOWER"), ("DUALCAST", "QUADCAST"), ("FOOLISH_SHOT", "DIVINE_SHOT") ]))
  , ("PAELS_GROWTH", { rarity := some .ancient, pickup := .enchantDeck .clone 4 (.range 1 1)
                       , addsRestSiteOption := some .clone
                       , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("MEAT_CLEAVER", { rarity := some .ancient, addsRestSiteOption := some .cook
                       , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("PUMPKIN_CANDLE", { rarity := some .ancient, initialCounter := 5
                         , addsRestSiteOption := some .kindle, restSiteKindleAmount := some 5
                         , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("FISHING_ROD", { rarity := some .ancient, initialCounter := 0
                      , upgradeDeckEveryNCombats := some (.monster, 3)
                      , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("MAW_BANK", { rarity := some .event, roomEntered := [.gainGoldUntilPurchase 12]
                   , disableOnPurchase := true
                   , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("WINGED_BOOTS", { rarity := some .ancient, initialCounter := 0
                       , freeTravelMaxUses := some 3
                       , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "TOUCH_OF_OROBAS" .ancient (.replaceStarterRelic
      [ ("BURNING_BLOOD", "BLACK_BLOOD"), ("RING_OF_THE_SNAKE", "RING_OF_THE_DRAKE")
      , ("DIVINE_RIGHT", "DIVINE_DESTINY"), ("BOUND_PHYLACTERY", "PHYLACTERY_UNBOUND")
      , ("CRACKED_CORE", "INFUSED_CORE"), ("SONG_BOW", "STORYTELLER") ] "CIRCLET")
  , pickup "CALLING_BELL" .ancient (.grantCardAndOfferRewards "CURSE_OF_THE_BELL"
      [.relicOfRarity .common, .relicOfRarity .uncommon, .relicOfRarity .rare])
  , pickup "SCROLL_BOXES" .ancient (.cardBundles (ModelId.mkCharacter "DEFECT") "CLAW")
  , combatRunStd "PHILOSOPHERS_STONE" .ancient
  , ("BRILLIANT_SCARF", { rarity := some .ancient, initialCounter := 0
                          , modeledInStandardRoom := true, modeledInStandardReward := true })
  , combatRunStd "MUSIC_BOX" .ancient
  , combatRunStd "JEWELED_MASK" .ancient
  , event "TEA_OF_DISCOURTESY" 1
  , combatRunStd "CHOICES_PARADOX" .ancient
  , pickup "DISTINGUISHED_CAPE" .ancient (.sampleThenGrant generatedCurses 2 "APPARITION" 3)
  , pickup "DUSTY_TOME" .ancient (.upgradedClassCard
      [ ("IRONCLAD", "CORRUPTION"), ("SILENT", "WRAITH_FORM"), ("REGENT", "THE_SEALED_THRONE")
      , ("NECROBINDER", "FORBIDDEN_GRIMOIRE"), ("DEFECT", "BIASED_COGNITION"), ("FOOL", "LOST_LUTE") ])
  , pickup "KALEIDOSCOPE" .ancient .mixedClassRewards
  , pickup "NEOWS_SACRIFICE" .ancient (.tryPotionAndGrant "AMBERGRIS" "GUILTY")
  , combatRunStd "PAELS_FLESH" .ancient
  , ("PAELS_WING", { rarity := some .ancient, initialCounter := 0, sacrificeCardsForRelicEvery := some 2
                     , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("PRISMATIC_GEM", { rarity := some .ancient, addClassesToCardRewards := true
                        , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "SEA_GLASS" .ancient (.classCardGrid 5)
  , combatRunStd "TOASTY_MITTENS" .ancient
  , ("LORDS_PARASOL", { rarity := some .ancient, purchaseAllOnShopEntry := true
                       , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "FUR_COAT" .ancient (.markCombatRooms 8)
  , pickup "GOLDEN_COMPASS" .ancient
      (let route := [MapPointType.monster, .unknown, .monster, .restSite, .monster, .restSite,
        .unknown, .treasure, .unknown, .treasure, .unknown, .shop, .elite, .restSite, .elite, .restSite]
       .replacePath route (route.eraseIdx 2))
  , pickup "MASSIVE_SCROLL" .ancient (.multiplayerCardChoice 3)
  , pickup "DOWSING_ROD" .ancient (.grantDeckCards "DOWSING" 1)
  , ("DRIFTWOOD", { rarity := some .ancient, rerollCardRewards := true
                    , modeledInStandardRoom := true, modeledInStandardReward := true })
  , pickup "LARGE_CAPSULE" .ancient (.pullRelicsThenBasics 2
      (["IRONCLAD", "SILENT", "REGENT", "NECROBINDER", "DEFECT", "FOOL"].map fun id =>
        (id, "STRIKE_" ++ id, "DEFEND_" ++ id)))
  , pickup "NEOWS_BONES" .ancient (.requiredRelicsThenCurse (bonePool false) (bonePool true) 2 generatedCurses)
  , ("PAELS_TOOTH", { rarity := some .ancient, initialCounter := 0, pickup := .storeDeckCards 5
                       , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("TOY_BOX", { rarity := some .ancient, initialCounter := 0, pickup := .waxRelics 5 3
                   , modeledInStandardRoom := true, modeledInStandardReward := true })
  , combatRunStd "HISTORY_COURSE" .event
  , combatRunStd "PAELS_EYE" .ancient
  , combatRunStd "WHISPERING_EARRING" .ancient
  , combatRunStd "PAELS_LEGION" .ancient
  , ("BYRDPIP", { rarity := some .event, initialCounter := 0
                 , pickup := .transformDeck (.allByModel "BYRDONIS_EGG" "BYRD_SWOOP" false)
                 , addsRestSiteOption := some .evolve
                 , restSiteEvolveTarget := some (ModelId.mkRelic "BYRDINE")
                 , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("BYRDINE", { rarity := some .event
                 , pickup := .transformDeck (.allByModel "BYRD_SWOOP" "GOD_BYRD" true)
                 , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("WUPPY", { rarity := some .event, initialCounter := 60
               , pickup := .initWuppy 60
               , addsRestSiteOption := some .restore
               , modeledInStandardRoom := true, modeledInStandardReward := true })
  ]

private def baseRunRelicEntries : List (String × RunRelicBehavior) :=
  -- 6 Starter relics (not obtainable via pools/shops, valid inside standard rooms & rewards)
  [ starterStd "BURNING_BLOOD"
  , starterStd "CRACKED_CORE"
  , starterStd "BOUND_PHYLACTERY"
  , starterStd "DIVINE_RIGHT"
  , starterStd "SONG_BOW"
  , starterStd "RING_OF_THE_SNAKE"
  -- Ancient and run-specific relics
  , ("PAELS_CLAW",
      { rarity := some .ancient
      , pickup := .enchantDeck .goopy 1 .all
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("TRI_BOOMERANG",
      { rarity := some .ancient
      , pickup := .enchantDeck .instinct 1 (.range 3 3)
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("BEAUTIFUL_BRACELET",
      { rarity := some .ancient
      , pickup := .enchantDeck .swift 2 (.random 4)
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("GLITTER",
      { rarity := some .ancient
      , cardModifier := .enchantDetached .glam 1 true
      , modeledInStandardRoom := true })
  , ("GOLDEN_PEARL",
      { rarity := some .ancient
      , pickup := .gainGold 150
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("SILKEN_TRESS",
      { rarity := some .ancient
      , pickup := .setGoldZero
      , cardModifier := .consumeRewardEnchant .glam 1 1
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("SILVER_CRUCIBLE",
      { rarity := some .ancient
      , roomEntered := [.incrementInternalNatOnRoom .treasure InternalKey.treasureRoomsEntered]
      , suppressTreasureMaxVisits := some 1
      , cardModifier := .consumeRewardUpgrade 3
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , combatRunStd "BIZARRE_LAMP" .shop
  , combatRunStd "BREAD" .shop
  , combatRunStd "BRIMSTONE" .shop
  , combatRunStd "BURNING_STICKS" .shop
  , combatRunStd "CHEMICAL_X" .shop
  , combatRunStd "MYSTIC_LIGHTER" .shop
  , combatRunStd "NINJA_SCROLL" .shop
  , combatRunStd "RINGING_TRIANGLE" .shop
  , combatRunStd "RUNIC_CAPACITOR" .shop
  , combatRunStd "SCREAMING_FLAGON" .shop
  , combatRunStd "THE_ABACUS" .shop
  , combatRunStd "UNDYING_SIGIL" .shop
  , combatRunStd "VITRUVIAN_MINION" .shop
  , ("LAVA_LAMP",
      { rarity := some .shop
      , modeledInStandardRoom := true, modeledInStandardReward := true
      , initialCounter := 0
      , roomEntered := [.resetCounterOnNonCombat]
      , cardModifier := .lavaLampUpgrade })
  , combatRunStd "PAELS_BLOOD" .ancient
  , combatRunStd "BLESSED_ANTLER" .ancient
  , combatRunStd "DIAMOND_DIADEM" .ancient
  , combatRunStd "BOOMING_CONCH" .ancient
  , ("ECTOPLASM",
      { rarity := some .ancient
      , goldGainMultiplier := Dec.zero
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , combatRunStd "FIDDLE" .ancient
  , ("NUTRITIOUS_OYSTER",
      { rarity := some .ancient
      , pickup := .gainMaxHp 11
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , combatRunStd "RADIANT_PEARL" .ancient
  , combatRunStd "RUNIC_PYRAMID" .ancient
  , combatRunStd "SAI" .ancient
  , combatRunStd "SPIKED_GAUNTLETS" .ancient
  , combatRunStd "VERY_HOT_COCOA" .ancient
  -- RelicFactory.PullNextRelicForRewardFromFront can draw combat-only relics.
  -- These override neither AfterObtained nor AfterRemoved. The corresponding
  -- combat hooks remain in the existing combat registry.
  , combatRunStd "AKABEKO" .uncommon
  , combatRunStd "ANCHOR" .common
  , combatRunStd "ART_OF_WAR" .rare
  , combatRunStd "BAG_OF_MARBLES" .common
  , combatRunStd "BAG_OF_PREPARATION" .common
  , combatRunStd "BEATING_REMNANT" .rare
  , combatRunStd "BELLOWS" .rare
  , combatRunStd "BIG_HAT" .rare
  , combatRunStd "BLOOD_VIAL" .common
  , combatRunStd "BONE_FLUTE" .common
  , combatRunStd "BOOKMARK" .rare
  , combatRunStd "BOOK_REPAIR_KNIFE" .uncommon
  , combatRunStd "BRONZE_SCALES" .common
  , combatRunStd "CANDELABRA" .uncommon
  , combatRunStd "CAPTAINS_WHEEL" .rare
  , combatRunStd "CENTENNIAL_PUZZLE" .common
  , combatRunStd "CHANDELIER" .rare
  , combatRunStd "CHARONS_ASHES" .rare
  , combatRunStd "CLOAK_CLASP" .rare
  , combatRunStd "CONDUCTORS_BATON" .rare
  , combatRunStd "DATA_DISK" .common
  , combatRunStd "DEMON_TONGUE" .rare
  , combatRunStd "EMOTION_CHIP" .rare
  , combatRunStd "EXERCISE_MAT" .common
  , combatRunStd "FENCING_MANUAL" .common
  , combatRunStd "FERTILIZER" .rare
  , combatRunStd "FESTIVE_POPPER" .common
  , combatRunStd "FUNERARY_MASK" .uncommon
  , combatRunStd "GALACTIC_DUST" .uncommon 0
  , combatRunStd "GAME_PIECE" .rare
  , combatRunStd "GOLD_PLATED_CABLES" .uncommon
  , combatRunStd "GREMLIN_HORN" .uncommon
  , combatRunStd "HAPPY_FLOWER" .common 0
  , combatRunStd "HELICAL_DART" .rare
  , combatRunStd "HORN_CLEAT" .uncommon
  , combatRunStd "ICE_CREAM" .rare
  , combatRunStd "INTIMIDATING_HELMET" .rare
  , combatRunStd "IVORY_TILE" .rare
  , combatRunStd "JOSS_PAPER" .uncommon 0
  , combatRunStd "KUNAI" .rare 0
  , combatRunStd "KUSARIGAMA" .uncommon 0
  , combatRunStd "LANTERN" .common
  , combatRunStd "LETTER_OPENER" .uncommon 0
  , combatRunStd "LIZARD_TAIL" .rare
  , combatRunStd "LUNAR_PASTRY" .rare
  , combatRunStd "MEAT_ON_THE_BONE" .rare
  , combatRunStd "MERCURY_HOURGLASS" .uncommon
  , combatRunStd "METRONOME" .rare 0
  , combatRunStd "MINIATURE_CANNON" .uncommon
  , combatRunStd "MINI_REGENT" .rare
  , combatRunStd "MUMMIFIED_HAND" .rare
  , combatRunStd "NUNCHAKU" .uncommon 0
  , combatRunStd "OCARINA" .uncommon
  , combatRunStd "ODDLY_SMOOTH_STONE" .common
  , combatRunStd "ORANGE_DOUGH" .rare
  , combatRunStd "ORICHALCUM" .uncommon
  , combatRunStd "ORNAMENTAL_FAN" .uncommon 0
  , combatRunStd "PAPER_KRANE" .rare
  , combatRunStd "PAPER_PHROG" .uncommon
  , combatRunStd "PARRYING_SHIELD" .uncommon
  , combatRunStd "PENDULUM" .common 0
  , combatRunStd "PEN_NIB" .uncommon 0
  , combatRunStd "PERMAFROST" .uncommon
  , combatRunStd "PETRIFIED_TOAD" .uncommon
  , combatRunStd "POCKETWATCH" .rare 0
  , combatRunStd "POWER_CELL" .rare
  , combatRunStd "RAINBOW_RING" .rare
  , combatRunStd "RAZOR_TOOTH" .rare
  , combatRunStd "RED_MASK" .common
  , combatRunStd "RED_SKULL" .common
  , combatRunStd "REGALITE" .uncommon
  , combatRunStd "REPTILE_TRINKET" .uncommon
  , combatRunStd "RIPPLE_BASIN" .uncommon
  , combatRunStd "RUINED_HELMET" .rare
  , combatRunStd "SELF_FORMING_CLAY" .uncommon
  , combatRunStd "SHURIKEN" .rare 0
  , combatRunStd "SNECKO_SKULL" .common
  , combatRunStd "SPARKLING_ROUGE" .uncommon
  , combatRunStd "STRIKE_DUMMY" .common
  , combatRunStd "STURDY_CLAMP" .rare
  , combatRunStd "SYMBIOTIC_VIRUS" .uncommon
  , combatRunStd "TINGSHA" .uncommon
  , combatRunStd "TOUGH_BANDAGES" .rare
  , combatRunStd "TUNGSTEN_ROD" .rare
  , combatRunStd "TUNING_FORK" .uncommon 0
  , combatRunStd "TWINE" .rare
  , combatRunStd "TWISTED_FUNNEL" .uncommon
  , combatRunStd "UNCEASING_TOP" .rare
  , combatRunStd "UNSETTLING_LAMP" .rare
  , combatRunStd "VAJRA" .common
  , combatRunStd "VAMBRACE" .uncommon
  , combatRunStd "VEXING_PUZZLEBOX" .rare
  , combatRunStd "WHITTLING_KNIFE" .uncommon
  -- 9 Migrated existing shared run relics
  , ("FRESNEL_LENS",
      { rarity := some .event
      , cardModifier := .enchantDetached .nimble 2 false })
  , ("PUNCH_DAGGER",
      { rarity := some .shop
      , modeledInStandardRoom := true, modeledInStandardReward := true
      , pickup := .enchantDeck .momentum 5 (.range 1 1) })
  , ("GNARLED_HAMMER",
      { rarity := some .shop
      , modeledInStandardRoom := true, modeledInStandardReward := true
      , pickup := .enchantDeck .sharp 3 (.range 0 3) })
  , ("KIFUDA",
      { rarity := some .shop
      , modeledInStandardRoom := true, modeledInStandardReward := true
      , pickup := .enchantDeck .adroit 3 (.range 0 3) })
  , ("MOLTEN_EGG",
      { rarity := some .rare
      , modeledInStandardRoom := true, modeledInStandardReward := true
      , cardModifier := .eggUpgrade .attack true })
  , ("FROZEN_EGG",
      { rarity := some .rare
      , modeledInStandardRoom := true, modeledInStandardReward := true
      , cardModifier := .eggUpgrade .power false })
  , ("TOXIC_EGG",
      { rarity := some .rare
      , modeledInStandardRoom := true, modeledInStandardReward := true
      , cardModifier := .eggUpgrade .skill true })
  , ("WING_CHARM",
      { rarity := some .shop
      , modeledInStandardRoom := true, modeledInStandardReward := true
      , cardModifier := .enchantRandomReward .swift 1 })
  , ("WHITE_BEAST_STATUE",
      { rarity := some .rare
      , forcePotionReward := true
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  -- 25 Wave 1B shared relics
  , ("MANGO",
      { rarity := some .rare
      , pickup := .gainMaxHp 14 false
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("PEAR",
      { rarity := some .uncommon
      , pickup := .gainMaxHp 10 false
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("STRAWBERRY",
      { rarity := some .common
      , pickup := .gainMaxHp 7 false
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("LEES_WAFFLE",
      { rarity := some .shop
      , pickup := .gainMaxHp 7 true
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("LOOMING_FRUIT",
      { rarity := some .ancient
      , pickup := .gainMaxHp 31 false
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("OLD_COIN",
      { rarity := some .rare
      , pickup := .gainGold 300
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("POTION_BELT",
      { rarity := some .common
      , pickup := .gainMaxPotionSlots 2
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("ETERNAL_FEATHER",
      { rarity := some .uncommon
      , roomEntered := [.healPerDeckCardsOnRoom .restSite 5 3]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("MEAL_TICKET",
      { rarity := some .common
      , roomEntered := [.healOnRoom .shop 15]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("PLANISPHERE",
      { rarity := some .uncommon
      , roomEntered := [.healOnUnknownMapPoint 5]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("REGAL_PILLOW",
      { rarity := some .common
      , restSiteHealAdditive := Dec.ofNat 15
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("MEMBERSHIP_CARD",
      { rarity := some .shop
      , merchantPriceMultiplier := Dec.ofScaled 5 1
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("THE_COURIER",
      { rarity := some .rare
      , merchantPriceMultiplier := Dec.ofScaled 8 1
      , shouldRefillMerchant := true
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("PRAYER_WHEEL",
      { rarity := some .rare
      , extraCombatCardRewards := [{ roomType := .monster, offerKind := .regularEncounter }]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("WHITE_STAR",
      { rarity := some .rare
      , extraCombatCardRewards := [{ roomType := .elite, offerKind := .bossEncounter }]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("VENERABLE_TEA_SET",
      { rarity := some .common
      , roomEntered := [.setInternalBoolOnRoom .restSite InternalKey.venerableTeaSetArmed true]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , combatRunStd "BELT_BUCKLE" .shop
  , combatRunStd "GORGET" .common
  , combatRunStd "SLING_OF_COURAGE" .shop
  , combatRunStd "STONE_CRACKER" .uncommon
  , combatRunStd "GHOST_SEED" .shop
  , combatRunStd "PANTOGRAPH" .uncommon
  , combatRunStd "STONE_CALENDAR" .rare
  , combatRunStd "GAMBLING_CHIP" .rare
  , combatRunStd "TOOLBOX" .shop
  -- 18 Wave 1C shared relics (completing 118/118 shared pool)
  , ("AMETHYST_AUBERGINE",
      { rarity := some .common
      , extraCombatGoldRewards := [15]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("BOOK_OF_FIVE_RINGS",
      { rarity := some .common
      , initialCounter := 0
      , onDeckCardAdded := [.healEveryNCards 5 20 InternalKey.bookOfFiveRingsCardsAdded]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("BOWLER_HAT",
      { rarity := some .uncommon
      , goldGainMultiplier := Dec.ofScaled 125 2
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("CAULDRON",
      { rarity := some .shop
      , pickup := .offerRewards (List.replicate 5 .potion)
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("DINGY_RUG",
      { rarity := some .shop
      , addColorlessToCardRewards := true
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("DOLLYS_MIRROR",
      { rarity := some .shop
      , pickup := .duplicateDeckCard
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("DRAGON_FRUIT",
      { rarity := some .shop
      , afterGoldGainedMaxHp := 1
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("GIRYA",
      { rarity := some .rare
      , initialCounter := 0
      , addsRestSiteOption := some .lift
      , restSiteLiftMax := some (3, InternalKey.giryaLifts)
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("JUZU_BRACELET",
      { rarity := some .common
      , unknownRoomBlacklist := [.monster, .elite]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("LASTING_CANDY",
      { rarity := some .uncommon
      , initialCounter := 0
      , bonusPowerCardEveryNCombats := some (2, InternalKey.lastingCandyRewardsSeen)
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("LUCKY_FYSH",
      { rarity := some .uncommon
      , onDeckCardAdded := [.gainGold 15]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("MINIATURE_TENT",
      { rarity := some .shop
      , keepRemainingRestSiteOptions := true
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("ORRERY",
      { rarity := some .shop
      , pickup := .offerRewards (List.replicate 5 (.cards false))
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("ROYAL_STAMP",
      { rarity := some .shop
      , pickup := .enchantDeck .royallyApproved 1 (.shuffledRange 1 1)
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("SHOVEL",
      { rarity := some .rare
      , addsRestSiteOption := some .dig
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("TINY_MAILBOX",
      { rarity := some .uncommon
      , restSiteHealRewards := [.potion, .potion]
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("WAR_PAINT",
      { rarity := some .common
      , pickup := .upgradeRandomDeckCards (some .skill) 2
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  , ("WHETSTONE",
      { rarity := some .common
      , pickup := .upgradeRandomDeckCards (some .attack) 2
      , modeledInStandardRoom := true
      , modeledInStandardReward := true })
  -- These four classes inherit all hooks. Only the first two override IsStackable.
  , ("CIRCLET", { rarity := some .none, stackable := true
                 , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("DEPRECATED_RELIC", { rarity := some .none, stackable := true
                          , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("FAKE_MERCHANTS_RUG", { rarity := some .event
                            , modeledInStandardRoom := true, modeledInStandardReward := true })
  , ("WONGO_CUSTOMER_APPRECIATION_BADGE", { rarity := some .event
                                          , modeledInStandardRoom := true, modeledInStandardReward := true })
  ]

def runRelicEntries : List (String × RunRelicBehavior) :=
  baseRunRelicEntries ++ eventAncientRunEntries

theorem stackableRelics_exact :
    (runRelicEntries.filter (·.2.stackable)).map Prod.fst = ["CIRCLET", "DEPRECATED_RELIC"] := by
  decide

set_option maxRecDepth 4096 in
theorem runRelicEntries_nodup : (runRelicEntries.map Prod.fst).Nodup := by
  unfold runRelicEntries
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨nodup_of_sortStr _ (by decide), nodup_of_sortStr _ (by decide), ?_⟩
  have disjoint : (baseRunRelicEntries.map Prod.fst).all (fun id =>
      !(eventAncientRunEntries.map Prod.fst).contains id) = true := by decide
  intro a ha b hb eq
  subst b
  have absent := List.all_eq_true.mp disjoint a ha
  simp [hb] at absent

private def mergeStrGo (x : String) (recFn : List String → List String) : List String → List String
  | [] => x :: recFn []
  | y :: ys =>
      if decide (x ≤ y) then x :: recFn (y :: ys)
      else y :: mergeStrGo x recFn ys

private def mergeStr : List String → List String → List String
  | [], ys => ys
  | x :: xs, ys => mergeStrGo x (mergeStr xs) ys

private theorem mergeStrGo_perm (x : String) (xs : List String)
    (hRec : ∀ ys, (mergeStr xs ys).Perm (xs ++ ys)) :
    ∀ ys, (mergeStrGo x (mergeStr xs) ys).Perm (x :: (xs ++ ys))
  | [] => List.Perm.cons x (hRec [])
  | y :: ys => by
      unfold mergeStrGo
      split
      · exact List.Perm.cons x (hRec (y :: ys))
      · exact (List.Perm.cons y (mergeStrGo_perm x xs hRec ys)).trans
          (List.perm_middle (l₁ := x :: xs) (a := y) (l₂ := ys)).symm

private theorem mergeStr_perm : ∀ xs ys, (mergeStr xs ys).Perm (xs ++ ys)
  | [], ys => List.Perm.refl ys
  | x :: xs, ys => mergeStrGo_perm x xs (mergeStr_perm xs) ys

private def mergeSortStrFuel : Nat → List String → List String
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | k + 1, xs =>
      let mid := xs.length / 2
      mergeStr (mergeSortStrFuel k (xs.take mid)) (mergeSortStrFuel k (xs.drop mid))

private theorem mergeSortStrFuel_perm : ∀ k xs, (mergeSortStrFuel k xs).Perm xs
  | 0, _ => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [_] => List.Perm.refl _
  | k + 1, a :: b :: rest => by
      unfold mergeSortStrFuel
      dsimp only
      have h1 := mergeStr_perm
        (mergeSortStrFuel k ((a :: b :: rest).take ((a :: b :: rest).length / 2)))
        (mergeSortStrFuel k ((a :: b :: rest).drop ((a :: b :: rest).length / 2)))
      have h2 := List.Perm.append
        (mergeSortStrFuel_perm k ((a :: b :: rest).take ((a :: b :: rest).length / 2)))
        (mergeSortStrFuel_perm k ((a :: b :: rest).drop ((a :: b :: rest).length / 2)))
      have h12 := h1.trans h2
      rw [List.take_append_drop] at h12
      exact h12

set_option maxRecDepth 4096 in
/-- Pure-kernel completeness witness: all 316 vanilla relics in `Sts2Model.Catalog.allRelics`
    are registered 1:1 in `runRelicEntries` (O(N log N) merge-sort check, zero `native_decide`). -/
theorem runRelicEntries_count : runRelicEntries.length = 316 := by
  decide

set_option maxRecDepth 4096 in
private theorem runRelicEntries_sorted_eq_catalog :
    mergeSortStrFuel 9 (runRelicEntries.map Prod.fst) = Sts2Model.Catalog.allRelics.map (·.id) := by
  decide

theorem allCatalogRelics_perm :
    (runRelicEntries.map Prod.fst).Perm (Sts2Model.Catalog.allRelics.map (·.id)) := by
  have h := mergeSortStrFuel_perm 9 (runRelicEntries.map Prod.fst)
  rw [runRelicEntries_sorted_eq_catalog] at h
  exact h.symm

theorem allCatalogRelics_modeled :
    ∀ r ∈ Sts2Model.Catalog.allRelics, r.id ∈ runRelicEntries.map Prod.fst := by
  intro r hr
  exact allCatalogRelics_perm.mem_iff.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

private def runRelicMap : Std.HashMap String RunRelicBehavior :=
  Std.HashMap.ofList runRelicEntries

private def lookupRunRelicFast (k : String) : RunRelicBehavior :=
  runRelicMap.getD k RunRelicBehavior.neutral

@[implemented_by lookupRunRelicFast]
def lookupRunRelicBehavior (k : String) : RunRelicBehavior :=
  (runRelicEntries.lookup k).getD RunRelicBehavior.neutral

/-- O(1) HashMap lookup at runtime and kernel-reducible `List.lookup` in proofs. -/
def vanillaRunRelicRegistry (mid : ModelId) : RunRelicBehavior :=
  if mid.category == ModelCategory.relic.slug then
    lookupRunRelicBehavior mid.entry
  else RunRelicBehavior.neutral

end Sts2Model.Content
