import Sts2Model

namespace Sts2Tests.AncientWave7Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content

private def ironclad : Player :=
  { playerId := 1, creatureId := 101, characterId := ironcladCharacterId }

private def cards (entries : List String) : Except String (List CardInstance) :=
  entries.zipIdx.mapM fun (entry, i) =>
    (instantiateCard entry 1 (i+1)).elim (.error s!"missing {entry}") .ok

private def start (act : Nat) (seed : UInt64) (p : Player := ironclad) : Expedition :=
  let route : ActMap :=
    { startPoint := ⟨3,0⟩, bossPoint := ⟨3,2⟩
      points := [⟨⟨3,0⟩, .ancient, [⟨3,1⟩]⟩, ⟨⟨3,1⟩, .monster, []⟩] }
  { currentHp := 37, maxHp := 81, actCount := 3
    nav := { actMap := route, currentCoord := route.startPoint
             runState := { currentActIndex := act, runSeed := seed, players := [p]
                           rngSet := RunRngSet.fromNativeSeed seed } } }

private def visit (s : Expedition) (id : String) := s.enterNativeAncient { ancient := some id }

private def shown (v : Expedition) (expected : List String) (payload : Option ModelId := none) : Bool :=
  match v.phase with
  | .ancient (.choosing id offers _ data) =>
    v.nav.runState.currentActAncient == some (ModelId.mkEvent id) && data == payload &&
      offers == expected.map ModelId.mkRelic
  | _ => false

-- Fixed displays computed independently from the native pool order, Xoshiro and xxHash64.
private def neow : Except String Bool := do
  let s := start 0 6
  let (rooms, upFront) := generateActRooms overgrowthActSpec { revealedEpochs := ["NEOW_EPOCH"] }
    s.nav.runState.rngSet.upfront
  let ready := { s with nav.runState.rngSet.upfront := upFront }
  let v ← ready.enterNativeAncient rooms
  let lava ← visit (start 0 14) "NEOW"
  let sacrifice ← visit (start 0 20) "NEOW"
  return shown v ["FISHING_ROD", "LEAD_PAPERWEIGHT", "LARGE_CAPSULE"] &&
    v.currentHp == 81 && v.nav.runState.rngSet == ready.nav.runState.rngSet &&
    shown lava ["LAVA_ROCK", "FISHING_ROD", "HEFTY_TABLET"] &&
    shown sacrifice ["NEOWS_TALISMAN", "ARCANE_SCROLL", "NEOWS_SACRIFICE"]

private def neowUnlocks : Except String Bool := do
  let unlocked ← visit (start 0 7) "NEOW"
  let locked ← visit (start 0 7 { ironclad with unlockedEpochIds := some [] }) "NEOW"
  return shown unlocked ["KALEIDOSCOPE", "LOST_COFFER", "CURSED_PEARL"] &&
    shown locked ["NEOWS_TALISMAN", "LOST_COFFER", "CURSED_PEARL"]

private def darv : Except String Bool := do
  let early ← visit (start 1 2) "DARV"
  let late := start 2 2
  let ready := { late with nav.playerRngs := [(1, { rewards := some (Rng.ofSeed 31) })] }
  let v ← visit ready "DARV"
  let picked ← v.step vanillaEffectEnv (.chooseAncientRelic 2)
  let [p] := picked.nav.runState.players | throw "missing player"
  return shown early ["ECTOPLASM", "PANDORAS_BOX", "SOZU"] && !(visit late "DARV").isOk &&
    shown v ["PANDORAS_BOX", "RUNIC_PYRAMID", "DUSTY_TOME"] (some (ModelId.mkCard "CORRUPTION")) &&
    (v.nav.rngsFor 1).rewards.any (·.counter == 1) && picked.nav.rngsFor 1 == v.nav.rngsFor 1 &&
    p.deck.any (fun c => c.modelId == ModelId.mkCard "CORRUPTION" && c.upgradeLevel == 1)

private def orobas : Except String Bool := do
  let p := { ironclad with
    deck := ← cards ["BASH"]
    relics := [{ modelId := ModelId.mkRelic "BURNING_BLOOD", rarity := .starter }] }
  let sea ← visit (start 1 3 p) "OROBAS"
  let one ← visit (start 1 3 { p with unlockedEpochIds := some ["REGENT1_EPOCH"] }) "OROBAS"
  let prism ← visit (start 1 11 p) "OROBAS"
  let eye ← visit (start 1 0 p) "OROBAS"
  let offers := ["SEA_GLASS", "RADIANT_PEARL", "ARCHAIC_TOOTH"]
  return shown sea offers (some defectCharacterId) && shown one offers (some regentCharacterId) &&
    shown prism ["PRISMATIC_GEM", "ALCHEMICAL_COFFER", "ARCHAIC_TOOTH"] &&
    shown eye ["GLASS_EYE", "RADIANT_PEARL", "TOUCH_OF_OROBAS"]

private def orobasLocked : Except String Bool := do
  let v ← visit (start 1 2 { ironclad with unlockedEpochIds := some [] }) "OROBAS"
  let .ancient (.choosing _ offers _ data) := v.phase | throw "missing options"
  return offers == [ModelId.mkRelic "SEA_GLASS", ModelId.mkRelic "ALCHEMICAL_COFFER", orobasLockedOption] &&
    data == some ironcladCharacterId && !(v.step vanillaEffectEnv (.chooseAncientRelic 2)).isOk

private def pael : Except String Bool := do
  let deck ← cards (List.replicate 3 "DEFEND_IRONCLAD" ++ List.replicate 2 "STRIKE_IRONCLAD")
  let p := { ironclad with deck }
  let pet := { ironclad with
    deck := deck.take 2
    relics := [{ modelId := ModelId.mkRelic "WUPPY", rarity := .event }] }
  let tooth ← visit (start 1 1 p) "PAEL"
  let claw ← visit (start 1 2 p) "PAEL"
  let growth ← visit (start 1 3 p) "PAEL"
  let blocked ← visit (start 1 1 pet) "PAEL"
  return shown tooth ["PAELS_FLESH", "PAELS_TOOTH", "PAELS_LEGION"] &&
    shown claw ["PAELS_FLESH", "PAELS_CLAW", "PAELS_EYE"] &&
    shown growth ["PAELS_TEARS", "PAELS_GROWTH", "PAELS_LEGION"] &&
    shown blocked ["PAELS_FLESH", "PAELS_WING", "PAELS_BLOOD"]

private def tezcatara : Except String Bool := do
  let p := { ironclad with deck := ← cards ["STRIKE_IRONCLAD"] }
  let soup ← visit (start 1 4 p) "TEZCATARA"
  let cookie ← visit (start 1 4) "TEZCATARA"
  return shown soup ["NUTRITIOUS_SOUP", "STORYBOOK", "PUMPKIN_CANDLE"] &&
    shown cookie ["YUMMY_COOKIE", "STORYBOOK", "PUMPKIN_CANDLE"]

private def tanx : Except String Bool := do
  let deck ← cards (List.replicate 3 "STRIKE_IRONCLAD")
  let full ← visit (start 2 0 { ironclad with deck }) "TANX"
  let short ← visit (start 2 0 { ironclad with deck := deck.take 2 }) "TANX"
  let picked ← full.step vanillaEffectEnv (.chooseAncientRelic 0)
  let [p] := picked.nav.runState.players | throw "missing player"
  return shown full ["TRI_BOOMERANG", "SAI", "SPIKED_GAUNTLETS"] &&
    shown short ["THROWING_AXE", "SPIKED_GAUNTLETS", "SAI"] &&
    p.deck.countP (fun c => c.enchantment.any (·.modelId == ModelId.mkEnchantment "INSTINCT")) == 3

private def nonupeipe : Except String Bool := do
  let deck ← cards (List.replicate 4 "STRIKE_IRONCLAD")
  let full ← visit (start 2 1 { ironclad with deck }) "NONUPEIPE"
  let short ← visit (start 2 1 { ironclad with deck := deck.take 3 }) "NONUPEIPE"
  return shown full ["FUR_COAT", "BEAUTIFUL_BRACELET", "LOOMING_FRUIT"] &&
    shown short ["LOOMING_FRUIT", "JEWELRY_BOX", "SIGNET_RING"]

private def vakuu : Except String Bool := do
  let s := start 2 0xffffffffffffffff
  let normal ← visit s "VAKUU"
  let shifted ← visit { s with
    nav.runState.totalFloors := 34
    nav.runState.players := [{ ironclad with playerId := 42 }] } "VAKUU"
  return shown normal ["FIDDLE", "PRESERVED_FOG", "MUSIC_BOX"] && shifted.phase == normal.phase &&
    shown (← visit (start 2 1) "VAKUU") ["BLOOD_SOAKED_ROSE", "SERE_TALON", "LORDS_PARASOL"]

private def boundaries : Except String Bool := do
  let s := start 2 0
  let v ← visit s "TANX"
  let settled ← v.step vanillaEffectEnv (.chooseAncientRelic 2)
  let left ← settled.step vanillaEffectEnv .leaveRoom
  return !(s.enterNativeAncient {}).isOk && !(visit s "UNKNOWN").isOk && !(visit s "NEOW").isOk &&
    !(visit v "TANX").isOk && !(visit left "TANX").isOk && !(visit { s with isBlitz := true } "TANX").isOk &&
    !(visit { s with nav.runState.modifiers := [⟨"MODIFIER", "CUSTOM"⟩] } "TANX").isOk &&
    !(visit { s with nav.runState.players := [ironclad, { ironclad with playerId := 2 }] } "TANX").isOk

def allAncientWave7Tests : List (String × Bool) :=
  [ ("native_neow_room_seed_and_curse_coins", neow.toOption == some true)
  , ("native_neow_unlock_before_shuffle", neowUnlocks.toOption == some true)
  , ("native_darv_act_sets_and_display_rewards", darv.toOption == some true)
  , ("native_orobas_character_before_variant", orobas.toOption == some true)
  , ("native_orobas_empty_character_pool_and_locked_slot", orobasLocked.toOption == some true)
  , ("native_pael_weighted_deck_and_pet", pael.toOption == some true)
  , ("native_tezcatara_basic_strike_pool", tezcatara.toOption == some true)
  , ("native_tanx_instinct_threshold_and_pickup", tanx.toOption == some true)
  , ("native_nonupeipe_swift_threshold", nonupeipe.toOption == some true)
  , ("native_vakuu_wrapping_event_seed", vakuu.toOption == some true)
  , ("native_ancient_entry_boundaries", boundaries.toOption == some true) ]

end Sts2Tests.AncientWave7Tests
