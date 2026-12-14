/-
  Ancient visits in slot order. Native draws and externally resolved displays
  share the same candidate pools and pickup path.
-/
import Sts2Model.Run.Expedition
import Sts2Model.Content.Relics.Run
import Sts2Model.Content.Characters.Verify
import Sts2Model.Content.CombatPools

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Run

private def relicIds := List.map ModelId.mkRelic

private abbrev ThreePools := List ModelId × List ModelId × List ModelId

private def validThree (pools : ThreePools) (offers : List ModelId) : Bool :=
  let (xs, ys, zs) := pools
  match offers with
  | [a, b, c] => xs.contains a && ys.contains b && zs.contains c
  | _ => false

private def validShuffled (pool : List ModelId) (offers : List ModelId) : Bool :=
  match offers with
  | [a, b, c] => a != b && a != c && b != c && offers.all pool.contains
  | _ => false

private def hasEventPet (p : Player) : Bool :=
  p.relics.any (fun r => ["BYRDINE", "BYRDPIP", "PAELS_LEGION", "WUPPY"].contains r.modelId.entry) ||
  p.deck.any (·.modelId == ModelId.mkCard "BYRDONIS_EGG")

/-- Pael.cs:172–193 doubles the entire eligible second pool *before* adding Growth. -/
private def paelPools (p : Player) : ThreePools :=
  let claw := p.deck.countP (Sts2Model.Hook.DeckEnchantment.canEnchant .goopy ·) ≥ 3
  let tooth := p.deck.countP (·.isRemovable) ≥ 5
  let second := ["PAELS_WING"] ++ (if claw then ["PAELS_CLAW"] else []) ++
    (if tooth then ["PAELS_TOOTH"] else [])
  (relicIds ["PAELS_FLESH", "PAELS_HORN", "PAELS_TEARS"],
   relicIds (second ++ second ++ ["PAELS_GROWTH"]),
   relicIds (["PAELS_EYE", "PAELS_BLOOD"] ++ if hasEventPet p then [] else ["PAELS_LEGION"]))

def validPaelOffers (p : Player) (offers : List ModelId) : Bool :=
  validThree (paelPools p) offers

private def nonupeipePool (p : Player) : List ModelId :=
  relicIds (["BLESSED_ANTLER", "BRILLIANT_SCARF", "DELICATE_FROND", "DIAMOND_DIADEM", "FUR_COAT",
    "GLITTER", "JEWELRY_BOX", "LOOMING_FRUIT", "SIGNET_RING"] ++
    if p.deck.countP (Sts2Model.Hook.DeckEnchantment.canEnchant .swift ·) ≥ 4 then
      ["BEAUTIFUL_BRACELET"] else [])

def validNonupeipeOffers (p : Player) (offers : List ModelId) : Bool :=
  validShuffled (nonupeipePool p) offers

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

/-- `ScrollBoxes.CanGenerateBundles` holds even with only the ungated solo cards. -/
theorem scrollBoxes_basePools_sufficient :
    allCharacterPoolData.all (fun d =>
      let rows := soloEpochCardRows d.rewardCardRows (· == 0)
      rows.countP (·.2.2 == .common) ≥ 4 && rows.countP (·.2.2 == .uncommon) ≥ 2) = true := by
  decide

private def neowBasePool (p : Player) (curse : String) (multi : Bool) : List String :=
  (neowPositives multi).filter fun entry =>
    match entry with
    | "ARCANE_SCROLL" => curse != "HEFTY_TABLET"
    | "GOLDEN_PEARL" => curse != "CURSED_PEARL"
    | "NEW_LEAF" => curse != "LEAFY_POULTICE"
    | "PRECISE_SCISSORS" => curse != "PRECARIOUS_SHEARS"
    | "PHIAL_HOLSTER" | "LOST_COFFER" => curse != "NEOWS_SACRIFICE"
    | "KALEIDOSCOPE" => allCharacterPoolsUnlocked p
    | "SCROLL_BOXES" => (lookupCharacterPoolData p.characterId.entry).isSome
    | _ => true

/-- Neow.cs:258–284: Large Capsule skips the first coin entirely. -/
private def neowPairs (curse : String) : List (String × String) :=
  let fixed := [("NUTRITIOUS_OYSTER", "STONE_HUMIDIFIER"), ("NEOWS_TALISMAN", "POMANDER")]
  if curse == "LARGE_CAPSULE" then fixed else ("LAVA_ROCK", "SMALL_CAPSULE") :: fixed

private def validNeow (multi : Bool) (p : Player) (offers : List ModelId) : Bool :=
  match offers with
  | [a, b, curse] =>
    let base := neowBasePool p curse.entry multi
    let pairs := neowPairs curse.entry
    let allowed := fun (mid : ModelId) => mid.category == ModelCategory.relic.slug &&
      (base.contains mid.entry || pairs.any fun (x, y) => mid.entry == x || mid.entry == y)
    a != b && curse.category == ModelCategory.relic.slug && (neowCurses multi).contains curse.entry &&
      allowed a && allowed b && !pairs.any fun (x, y) =>
        (a.entry == x && b.entry == y) || (a.entry == y && b.entry == x)
  | _ => false

def validNeowOffers := validNeow false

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

/-- Darv.cs:174–205, one singleton set per eligible relic. -/
private def darvPool (actIndex : Nat) : List ModelId :=
  relicIds (["ASTROLABE", "BLACK_STAR", "CALLING_BELL", "EMPTY_CAGE", "PANDORAS_BOX",
    "RUNIC_PYRAMID", "SNECKO_EYE"] ++ (if actIndex == 1 then ["ECTOPLASM", "SOZU"] else []) ++
    ["PHILOSOPHERS_STONE", "VELVET_CHOKER"])

def validDarvOffers (actIndex : Nat) (_ : Player) (offers : List ModelId) : Bool :=
  match offers with
  | [a, b, c] =>
    let pool := darvPool actIndex
    (actIndex == 1 || actIndex == 2) && a != b && a != c && b != c &&
      pool.contains a && pool.contains b && (pool.contains c || c == ModelId.mkRelic "DUSTY_TOME")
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

private def orobasPools (p : Player) (extras : List String) : ThreePools :=
  let starter := p.relics.any (·.rarity == .starter)
  let tooth := p.deck.any fun card => ["BASH", "NEUTRALIZE", "UNLEASH", "FALLING_STAR",
    "DUALCAST", "FOOLISH_SHOT"].any (fun id => card.modelId == ModelId.mkCard id)
  let third := (if starter then [ModelId.mkRelic "TOUCH_OF_OROBAS"] else []) ++
    (if tooth then [ModelId.mkRelic "ARCHAIC_TOOTH"] else [])
  (relicIds (["ELECTRIC_SHRYMP", "GLASS_EYE"] ++ extras),
   relicIds ["ALCHEMICAL_COFFER", "DRIFTWOOD", "RADIANT_PEARL", "SAND_CASTLE"],
   if third.isEmpty then [orobasLockedOption] else third)

def validOrobasOffers (p : Player) (offers : List ModelId) : Bool :=
  validThree (orobasPools p ["PRISMATIC_GEM", "SEA_GLASS"]) offers

def orobasAncient : AncientSpec :=
  { id := "OROBAS", actIndex := 1, validOffers := validOrobasOffers
    supportedPickups := ["RADIANT_PEARL", "SAND_CASTLE", "ALCHEMICAL_COFFER", "GLASS_EYE",
      "ARCHAIC_TOOTH", "ELECTRIC_SHRYMP", "TOUCH_OF_OROBAS", "PRISMATIC_GEM", "SEA_GLASS",
      "DRIFTWOOD"].map ModelId.mkRelic }

private def tezcataraPools (p : Player) : ThreePools :=
  let strike := p.deck.any (fun x => x.rarity == .basic && x.hasTag .strike)
  (relicIds (["VERY_HOT_COCOA", "YUMMY_COOKIE"] ++ if strike then ["NUTRITIOUS_SOUP"] else []),
   relicIds ["BIIIG_HUG", "STORYBOOK", "TOASTY_MITTENS"],
   relicIds ["GOLDEN_COMPASS", "PUMPKIN_CANDLE", "TOY_BOX", "SEAL_OF_GOLD"])

def validTezcataraOffers (p : Player) (offers : List ModelId) : Bool :=
  validThree (tezcataraPools p) offers

def tezcataraAncient : AncientSpec :=
  { id := "TEZCATARA", actIndex := 1, validOffers := validTezcataraOffers
    supportedPickups := ["VERY_HOT_COCOA", "YUMMY_COOKIE", "BIIIG_HUG", "STORYBOOK", "SEAL_OF_GOLD",
      "NUTRITIOUS_SOUP", "PUMPKIN_CANDLE", "TOASTY_MITTENS", "TOY_BOX", "GOLDEN_COMPASS"].map ModelId.mkRelic }

private def tanxPool (p : Player) : List ModelId :=
  relicIds (["CLAWS", "CROSSBOW", "IRON_CLUB", "MEAT_CLEAVER", "SAI", "SPIKED_GAUNTLETS",
    "TANXS_WHISTLE", "THROWING_AXE", "WAR_HAMMER"] ++
    if p.deck.countP (Sts2Model.Hook.DeckEnchantment.canEnchant .instinct ·) ≥ 3 then
      ["TRI_BOOMERANG"] else [])

def validTanxOffers (p : Player) (offers : List ModelId) : Bool :=
  validShuffled (tanxPool p) offers

def tanxAncient : AncientSpec :=
  { id := "TANX", actIndex := 2, validOffers := validTanxOffers
    supportedPickups := ["CROSSBOW", "IRON_CLUB", "SAI", "SPIKED_GAUNTLETS", "THROWING_AXE",
      "TRI_BOOMERANG", "WAR_HAMMER", "TANXS_WHISTLE", "CLAWS", "MEAT_CLEAVER"].map ModelId.mkRelic }

private def vakuuPools : ThreePools :=
  (relicIds ["BLOOD_SOAKED_ROSE", "WHISPERING_EARRING", "FIDDLE"],
   relicIds ["PRESERVED_FOG", "SERE_TALON", "DISTINGUISHED_CAPE"],
   relicIds ["CHOICES_PARADOX", "MUSIC_BOX", "LORDS_PARASOL", "JEWELED_MASK"])

def validVakuuOffers (_ : Player) (offers : List ModelId) : Bool :=
  validThree vakuuPools offers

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

/-- AncientEventModel.cs:281–315. Every standard solo pool is nonempty,
    including Orobas's locked option. Pool order and multiplicity matter. -/
private def drawThree (pools : ThreePools) (rng : Rng) : Except String (List ModelId) := do
  let (xs, ys, zs) := pools
  let (some a, rng) := rng.nextItem xs | throw "empty first ancient pool"
  let (some b, rng) := rng.nextItem ys | throw "empty second ancient pool"
  let (some c, _) := rng.nextItem zs | throw "empty third ancient pool"
  return [a, b, c]

private def drawNeow (p : Player) (rng : Rng) (multi : Bool) : Except String (List ModelId) := do
  let (some curse, rng) := rng.nextItem (neowCurses multi) | throw "empty Neow curse pool"
  let mut stream := rng
  let mut extras := []
  for (x, y) in neowPairs curse do
    let (heads, next) := stream.nextBool
    extras := (if heads then x else y) :: extras
    stream := next
  let pool := neowBasePool p curse multi ++ extras.reverse
  return relicIds ((Rng.takeRandom pool 2 stream).1 ++ [curse])

private def drawDarv (actIndex : Nat) (rng : Rng) : List ModelId :=
  let pool := darvPool actIndex
  -- NextItem on each singleton consumes one draw, even though its result is known.
  let ready := pool.foldl (fun r _ => (r.nextInt 1).2) rng
  let (shuffled, next) := Rng.unstableShuffle pool ready
  if next.nextBool.1 then shuffled.take 2 ++ [ModelId.mkRelic "DUSTY_TOME"]
  else shuffled.take 3

private def drawOrobas (p : Player) (rng : Rng) : Except String (List ModelId × Option ModelId) := do
  -- Orobas.cs:214–237 samples the character even when the gem wins.
  let others := (unlockedClassIds p).filter (· != p.characterId)
  let (character, rng) := rng.nextItem others
  let (roll, rng) := rng.nextFloatRange 0 1
  let extra := if roll < (0.3333333 : Float32) then "PRISMATIC_GEM" else "SEA_GLASS"
  let offers ← drawThree (orobasPools p [extra]) rng
  let payload := if offers.head? == some (ModelId.mkRelic "SEA_GLASS") then
    some (character.getD p.characterId) else none
  return (offers, payload)

private def drawAncient (multi : Bool) (p : Player) (act : Nat) (id : String) (rng : Rng) :
    Except String (List ModelId × Option ModelId) := do
  if id == "OROBAS" then return ← drawOrobas p rng
  let offers ← match id with
    | "NEOW" => drawNeow p rng multi
    | "DARV" => pure (drawDarv act rng)
    | "PAEL" => drawThree (paelPools p) rng
    | "TEZCATARA" => drawThree (tezcataraPools p) rng
    | "VAKUU" => drawThree vakuuPools rng
    | "TANX" => pure (Rng.takeRandom (tanxPool p) 3 rng).1
    | "NONUPEIPE" => pure (Rng.takeRandom (nonupeipePool p) 3 rng).1
    | _ => throw s!"unknown ancient: {id}"
  return (offers, none)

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
  let spec := if id == "NEOW" && !s.companions.isEmpty then
      { spec with validOffers := Sts2Model.Content.validNeow true
                  supportedPickups := Sts2Model.Core.ModelId.mkRelic "MASSIVE_SCROLL" :: spec.supportedPickups }
    else spec
  s.enterAncient spec offers Sts2Model.Content.vanillaRunRelicRegistry seaGlassCharacter

/-- Draw the three display slots for the ancient already selected by `generateActRooms`.
    EventModel.cs:241 uses the native zero-based player slot. -/
def Sts2Model.Run.Expedition.enterNativeAncient (s : Sts2Model.Run.Expedition)
    (rooms : Sts2Model.Run.ActRoomSet) : Except String Sts2Model.Run.Expedition := do
  let some id := rooms.ancient | throw "act has no ancient"
  let run := s.nav.runState
  let [p] := run.players | throw "expected one player"
  let rng := Sts2Model.Run.ActRoomSet.eventRng run.runSeed false s.playerSlot id
  let (offers, character) ← Sts2Model.Content.drawAncient (!s.companions.isEmpty) p run.currentActIndex id rng
  s.enterResolvedAncient id offers character

def Sts2Model.Run.Expedition.enterPael (s : Sts2Model.Run.Expedition) (offers : List Sts2Model.Core.ModelId) :
    Except String Sts2Model.Run.Expedition :=
  s.enterAncient Sts2Model.Content.paelAncient offers Sts2Model.Content.vanillaRunRelicRegistry

def Sts2Model.Run.Expedition.enterNonupeipe (s : Sts2Model.Run.Expedition) (offers : List Sts2Model.Core.ModelId) :
    Except String Sts2Model.Run.Expedition :=
  s.enterAncient Sts2Model.Content.nonupeipeAncient offers Sts2Model.Content.vanillaRunRelicRegistry
