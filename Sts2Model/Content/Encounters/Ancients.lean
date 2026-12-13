/-
  Standard solo Ancient visits. Validate already resolved options in display order;
  picking a relic is separate and requires a modeled pickup program.
-/
import Sts2Model.Run.Expedition
import Sts2Model.Content.Relics.Run
import Sts2Model.Content.Characters.Verify
import Sts2Model.Content.CombatPools

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Run

private def hasEventPet (p : Player) : Bool :=
  p.relics.any (fun r => ["BYRDINE", "BYRDPIP", "PAELS_LEGION", "WUPPY"].contains r.modelId.entry) ||
  p.deck.any (·.modelId == ModelId.mkCard "BYRDONIS_EGG")

/-- Check the three resolved relic IDs in display order, for an unmodified, standard
    Act 2 Pael event. Each native pool contains an unconditional relic in this mode. -/
def validPaelOffers (p : Player) (offers : List ModelId) : Bool :=
  match offers with
  | [first, second, third] =>
      ["PAELS_FLESH", "PAELS_HORN", "PAELS_TEARS"].any (fun e => first == ModelId.mkRelic e) &&
      (if second == ModelId.mkRelic "PAELS_CLAW" then
         p.deck.countP (fun c => Sts2Model.Hook.DeckEnchantment.canEnchant .goopy c) ≥ 3
       else if second == ModelId.mkRelic "PAELS_TOOTH" then p.deck.countP (·.isRemovable) ≥ 5
       else ["PAELS_WING", "PAELS_GROWTH"].any (fun e => second == ModelId.mkRelic e)) &&
      (third == ModelId.mkRelic "PAELS_EYE" || third == ModelId.mkRelic "PAELS_BLOOD" ||
        (third == ModelId.mkRelic "PAELS_LEGION" && !hasEventPet p))
  | _ => false

/-- `Nonupeipe.cs:36–49,144–154`: one shuffle of a single pool, then take three
    distinct options. None of these items is disallowed by standard-run floor rules. -/
def validNonupeipeOffers (p : Player) (offers : List ModelId) : Bool :=
  let allowed := fun mid =>
    ["BLESSED_ANTLER", "BRILLIANT_SCARF", "DELICATE_FROND", "DIAMOND_DIADEM", "FUR_COAT",
     "GLITTER", "JEWELRY_BOX", "LOOMING_FRUIT", "SIGNET_RING"].any (fun id => mid == ModelId.mkRelic id) ||
    (mid == ModelId.mkRelic "BEAUTIFUL_BRACELET" && p.deck.countP (fun c => Sts2Model.Hook.DeckEnchantment.canEnchant .swift c) ≥ 4)
  match offers with
  | [a, b, c] => a != b && a != c && b != c && allowed a && allowed b && allowed c
  | _ => false

def paelAncient : AncientSpec :=
  { id := "PAEL"
    actIndex := 1
    validOffers := validPaelOffers
    supportedPickups := ["PAELS_CLAW", "PAELS_BLOOD", "PAELS_HORN", "PAELS_TEARS", "PAELS_GROWTH",
      "PAELS_FLESH", "PAELS_WING", "PAELS_TOOTH", "PAELS_EYE", "PAELS_LEGION"].map ModelId.mkRelic }

def nonupeipeAncient : AncientSpec :=
  { id := "NONUPEIPE"
    actIndex := 2
    validOffers := validNonupeipeOffers
    supportedPickups := ["DIAMOND_DIADEM", "BLESSED_ANTLER", "BEAUTIFUL_BRACELET", "GLITTER",
      "SIGNET_RING", "JEWELRY_BOX", "LOOMING_FRUIT", "DELICATE_FROND", "BRILLIANT_SCARF", "FUR_COAT"].map ModelId.mkRelic }

private def inPool (mid : ModelId) (entries : List String) : Bool :=
  mid.category == ModelCategory.relic.slug && entries.contains mid.entry

private def distinctTriple (a b c : ModelId) : Bool :=
  a != b && a != c && b != c

/-- `ScrollBoxes.CanGenerateBundles` holds even with only the ungated solo cards. -/
theorem scrollBoxes_basePools_sufficient :
    allCharacterPoolData.all (fun d =>
      let rows := soloEpochCardRows d.rewardCardRows (· == 0)
      rows.countP (·.2.2 == .common) ≥ 4 && rows.countP (·.2.2 == .uncommon) ≥ 2) = true := by
  decide

private def neowPositive (p : Player) (curse mid : ModelId) : Bool :=
  mid.category == ModelCategory.relic.slug &&
    match mid.entry with
    | "ARCANE_SCROLL" => curse.entry != "HEFTY_TABLET"
    | "GOLDEN_PEARL" => curse.entry != "CURSED_PEARL"
    | "NEW_LEAF" => curse.entry != "LEAFY_POULTICE"
    | "PRECISE_SCISSORS" => curse.entry != "PRECARIOUS_SHEARS"
    | "PHIAL_HOLSTER" | "LOST_COFFER" => curse.entry != "NEOWS_SACRIFICE"
    | "LAVA_ROCK" | "SMALL_CAPSULE" => curse.entry != "LARGE_CAPSULE"
    | "KALEIDOSCOPE" => allCharacterPoolsUnlocked p
    | "SCROLL_BOXES" => (lookupCharacterPoolData p.characterId.entry).isSome
    | "BOOMING_CONCH" | "FISHING_ROD" | "LEAD_PAPERWEIGHT" | "NEOWS_TORMENT"
    | "WINGED_BOOTS" | "NUTRITIOUS_OYSTER" | "STONE_HUMIDIFIER" | "NEOWS_TALISMAN" | "POMANDER" => true
    | _ => false

/-- `Neow.cs:219–293`: two positive options followed by the curse. Each coin flip
    contributes at most one member of its pair. Massive Scroll is multiplayer-only. -/
def validNeowOffers (p : Player) (offers : List ModelId) : Bool :=
  match offers with
  | [a, b, curse] =>
    a != b && inPool curse ["CURSED_PEARL", "DOWSING_ROD", "HEFTY_TABLET", "LARGE_CAPSULE",
      "LEAFY_POULTICE", "NEOWS_BONES", "NEOWS_SACRIFICE", "PRECARIOUS_SHEARS", "SILKEN_TRESS",
      "SILVER_CRUCIBLE"] && neowPositive p curse a && neowPositive p curse b &&
      ![["LAVA_ROCK", "SMALL_CAPSULE"], ["NUTRITIOUS_OYSTER", "STONE_HUMIDIFIER"],
        ["NEOWS_TALISMAN", "POMANDER"]].any (fun pair => pair.contains a.entry && pair.contains b.entry)
  | _ => false

def neowAncient : AncientSpec :=
  { id := "NEOW", actIndex := 0, resetHpBeforeHeal := true
    validOffers := validNeowOffers
    supportedPickups := ["BOOMING_CONCH", "GOLDEN_PEARL", "NUTRITIOUS_OYSTER",
      "SILKEN_TRESS", "SILVER_CRUCIBLE", "NEOWS_TALISMAN", "POMANDER", "PRECARIOUS_SHEARS",
      "PRECISE_SCISSORS", "STONE_HUMIDIFIER", "NEOWS_TORMENT", "CURSED_PEARL",
      "LAVA_ROCK", "LOST_COFFER", "PHIAL_HOLSTER", "SMALL_CAPSULE", "ARCANE_SCROLL",
      "HEFTY_TABLET", "LEAD_PAPERWEIGHT", "NEW_LEAF", "LEAFY_POULTICE",
      "FISHING_ROD", "SCROLL_BOXES", "WINGED_BOOTS", "KALEIDOSCOPE", "NEOWS_SACRIFICE",
      "LARGE_CAPSULE", "NEOWS_BONES", "DOWSING_ROD"].map ModelId.mkRelic }

/-- Shared across acts 2 and 3. Dusty Tome, when rolled, replaces the last slot. -/
def validDarvOffers (actIndex : Nat) (_ : Player) (offers : List ModelId) : Bool :=
  let allowed := fun mid =>
    inPool mid ["ASTROLABE", "BLACK_STAR", "CALLING_BELL", "EMPTY_CAGE", "PANDORAS_BOX",
      "PHILOSOPHERS_STONE", "RUNIC_PYRAMID", "SNECKO_EYE", "VELVET_CHOKER"] ||
      (actIndex == 1 && inPool mid ["ECTOPLASM", "SOZU"])
  match offers with
  | [a, b, c] => (actIndex == 1 || actIndex == 2) && distinctTriple a b c &&
      allowed a && allowed b && (allowed c || c == ModelId.mkRelic "DUSTY_TOME")
  | _ => false

def darvAncient (actIndex : Nat) : AncientSpec :=
  { id := "DARV", actIndex
    validOffers := validDarvOffers actIndex
    supportedPickups := ((if actIndex == 1 then ["ECTOPLASM", "SOZU"] else []) ++
      ["RUNIC_PYRAMID", "SNECKO_EYE", "VELVET_CHOKER", "EMPTY_CAGE", "BLACK_STAR",
       "ASTROLABE", "PANDORAS_BOX", "CALLING_BELL", "PHILOSOPHERS_STONE", "DUSTY_TOME"]).map ModelId.mkRelic }

/-- The disabled third option is an event text key, never an obtainable relic. -/
def orobasLockedOption : ModelId :=
  ModelId.mkEvent "OROBAS.pages.INITIAL.options.OPTION_POOL_3_LOCKED"

def validOrobasOffers (p : Player) (offers : List ModelId) : Bool :=
  match offers with
  | [a, b, c] =>
    let starter := p.relics.any (·.rarity == .starter)
    let tooth := p.deck.any fun card => ["BASH", "NEUTRALIZE", "UNLEASH", "FALLING_STAR",
      "DUALCAST", "FOOLISH_SHOT"].any (fun id => card.modelId == ModelId.mkCard id)
    inPool a ["ELECTRIC_SHRYMP", "GLASS_EYE", "PRISMATIC_GEM", "SEA_GLASS"] &&
      inPool b ["ALCHEMICAL_COFFER", "DRIFTWOOD", "RADIANT_PEARL", "SAND_CASTLE"] &&
      ((starter && c == ModelId.mkRelic "TOUCH_OF_OROBAS") ||
       (tooth && c == ModelId.mkRelic "ARCHAIC_TOOTH") || (!starter && !tooth && c == orobasLockedOption))
  | _ => false

def orobasAncient : AncientSpec :=
  { id := "OROBAS", actIndex := 1, validOffers := validOrobasOffers
    supportedPickups := ["RADIANT_PEARL", "SAND_CASTLE", "ALCHEMICAL_COFFER", "GLASS_EYE",
      "ARCHAIC_TOOTH", "ELECTRIC_SHRYMP", "TOUCH_OF_OROBAS", "PRISMATIC_GEM", "SEA_GLASS",
      "DRIFTWOOD"].map ModelId.mkRelic }

def validTezcataraOffers (p : Player) (offers : List ModelId) : Bool :=
  match offers with
  | [a, b, c] =>
    (inPool a ["VERY_HOT_COCOA", "YUMMY_COOKIE"] ||
      (a == ModelId.mkRelic "NUTRITIOUS_SOUP" && p.deck.any (fun x => x.rarity == .basic && x.hasTag .strike))) &&
    inPool b ["BIIIG_HUG", "STORYBOOK", "TOASTY_MITTENS"] &&
    inPool c ["GOLDEN_COMPASS", "PUMPKIN_CANDLE", "SEAL_OF_GOLD", "TOY_BOX"]
  | _ => false

def tezcataraAncient : AncientSpec :=
  { id := "TEZCATARA", actIndex := 1, validOffers := validTezcataraOffers
    supportedPickups := ["VERY_HOT_COCOA", "YUMMY_COOKIE", "BIIIG_HUG", "STORYBOOK", "SEAL_OF_GOLD",
      "NUTRITIOUS_SOUP", "PUMPKIN_CANDLE", "TOASTY_MITTENS", "TOY_BOX", "GOLDEN_COMPASS"].map ModelId.mkRelic }

def validTanxOffers (p : Player) (offers : List ModelId) : Bool :=
  let allowed := fun mid =>
    inPool mid ["CLAWS", "CROSSBOW", "IRON_CLUB", "MEAT_CLEAVER", "SAI", "SPIKED_GAUNTLETS",
      "TANXS_WHISTLE", "THROWING_AXE", "WAR_HAMMER"] ||
    (mid == ModelId.mkRelic "TRI_BOOMERANG" &&
      p.deck.countP (fun c => Sts2Model.Hook.DeckEnchantment.canEnchant .instinct c) ≥ 3)
  match offers with
  | [a, b, c] => distinctTriple a b c && allowed a && allowed b && allowed c
  | _ => false

def tanxAncient : AncientSpec :=
  { id := "TANX", actIndex := 2, validOffers := validTanxOffers
    supportedPickups := ["CROSSBOW", "IRON_CLUB", "SAI", "SPIKED_GAUNTLETS", "THROWING_AXE",
      "TRI_BOOMERANG", "WAR_HAMMER", "TANXS_WHISTLE", "CLAWS", "MEAT_CLEAVER"].map ModelId.mkRelic }

def validVakuuOffers (_ : Player) (offers : List ModelId) : Bool :=
  match offers with
  | [a, b, c] =>
    inPool a ["BLOOD_SOAKED_ROSE", "FIDDLE", "WHISPERING_EARRING"] &&
    inPool b ["DISTINGUISHED_CAPE", "PRESERVED_FOG", "SERE_TALON"] &&
    inPool c ["CHOICES_PARADOX", "JEWELED_MASK", "LORDS_PARASOL", "MUSIC_BOX"]
  | _ => false

def vakuuAncient : AncientSpec :=
  { id := "VAKUU", actIndex := 2, validOffers := validVakuuOffers
    supportedPickups := ["FIDDLE", "BLOOD_SOAKED_ROSE", "PRESERVED_FOG", "SERE_TALON",
      "JEWELED_MASK", "MUSIC_BOX", "CHOICES_PARADOX", "DISTINGUISHED_CAPE", "LORDS_PARASOL",
      "WHISPERING_EARRING"].map ModelId.mkRelic }

/-- Resolve the drawn ancient ID, not the unlock roll or the event's random choices. -/
def ancientSpecsForAct : Nat → List AncientSpec
  | 0 => [neowAncient]
  | 1 => [darvAncient 1, orobasAncient, paelAncient, tezcataraAncient]
  | 2 => [darvAncient 2, nonupeipeAncient, tanxAncient, vakuuAncient]
  | _ => []

theorem ancientSpecsForAct_exact :
    [0, 1, 2].map (fun i => (ancientSpecsForAct i).map AncientSpec.id) =
      [["NEOW"], ["DARV", "OROBAS", "PAEL", "TEZCATARA"], ["DARV", "NONUPEIPE", "TANX", "VAKUU"]] := by
  decide

theorem ancientPickups_registered :
    [0, 1, 2].all (fun i => (ancientSpecsForAct i).all fun spec =>
      spec.actIndex == i && spec.supportedPickups.all fun mid =>
        (vanillaRunRelicRegistry mid).rarity == some .ancient) = true := by
  decide

end Sts2Model.Content

/-- Enter the ancient selected by `ActRoomSet.ancient` with its resolved display slots. -/
def Sts2Model.Run.Expedition.enterResolvedAncient (s : Sts2Model.Run.Expedition) (id : String)
    (offers : List Sts2Model.Core.ModelId) (seaGlassCharacter : Option Sts2Model.Core.ModelId := none) :
    Except String Sts2Model.Run.Expedition := do
  let specs := Sts2Model.Content.ancientSpecsForAct s.nav.runState.currentActIndex
  let some spec := specs.find? (·.id == id) | throw s!"unknown ancient for this act: {id}"
  if offers.contains (Sts2Model.Core.ModelId.mkRelic "SEA_GLASS") then
    let [p] := s.nav.runState.players | throw "expected one player"
    let others := (Sts2Model.Content.unlockedClassIds p).filter (· != p.characterId)
    let allowed := if others.isEmpty then [p.characterId] else others
    unless seaGlassCharacter.any allowed.contains do throw "missing or invalid Sea Glass character"
  else if seaGlassCharacter.isSome then throw "unexpected Sea Glass character"
  s.enterAncient spec offers Sts2Model.Content.vanillaRunRelicRegistry seaGlassCharacter

def Sts2Model.Run.Expedition.enterPael (s : Sts2Model.Run.Expedition) (offers : List Sts2Model.Core.ModelId) :
    Except String Sts2Model.Run.Expedition :=
  s.enterAncient Sts2Model.Content.paelAncient offers Sts2Model.Content.vanillaRunRelicRegistry

def Sts2Model.Run.Expedition.enterNonupeipe (s : Sts2Model.Run.Expedition) (offers : List Sts2Model.Core.ModelId) :
    Except String Sts2Model.Run.Expedition :=
  s.enterAncient Sts2Model.Content.nonupeipeAncient offers Sts2Model.Content.vanillaRunRelicRegistry
