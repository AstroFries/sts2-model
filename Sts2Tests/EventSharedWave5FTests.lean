import Sts2Model

namespace Sts2Tests.EventSharedWave5FTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Command Sts2Model.Combat Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def sampleBag : RelicGrabBag :=
  { common := ["ANCHOR", "BAG_OF_MARBLES", "LANTERN"].map ModelId.mkRelic
  , uncommon := ["GREMLIN_HORN", "MERCURY_HOURGLASS"].map ModelId.mkRelic
  , rare := ["WHITE_BEAST_STATUE", "CAPTAINS_WHEEL"].map ModelId.mkRelic }

private def baseMap : ActMap :=
  { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 3⟩, mapLength := 3
    points :=
      [ ⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩
      , ⟨⟨3, 1⟩, .unknown, [⟨3, 2⟩]⟩
      , ⟨⟨3, 2⟩, .monster, [⟨3, 3⟩]⟩
      , ⟨⟨3, 3⟩, .boss, []⟩ ] }

private def startRun (ids : List String) (actIdx : Nat := 1) (hp : Nat := 60) (maxHp : Nat := 80)
    (gold : Nat := 200) (seed : UInt64 := 88) : Except String Expedition := do
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player :=
    { playerId := 1, creatureId := 101, characterId := silentCharacterId, deck
    , relics := [], potions := [none, none, none] }
  let streams : PlayerRunRngs :=
    { rewards := some (Rng.ofSeed 67), transformations := some (Rng.ofSeed 813)
    , nonCombatGeneration := some (Rng.ofSeed 3), shops := some (Rng.ofSeed 9) }
  let basePools ← silentRewardPools {}
  let pools : StandardCombatRewardPools := { basePools with colorlessCards := (colorlessShopCards {}).map (·.candidate) }
  return { currentHp := hp, maxHp := maxHp, actCount := 3
           standardRewardPools := some pools
           personalRelicBag := some sampleBag
           nav := { actMap := baseMap, currentCoord := ⟨3, 0⟩, visited := [⟨3, 0⟩]
                    grabBag := sampleBag, playerRngs := [(1, streams)]
                    runState := { currentActIndex := actIdx, totalFloors := 18, ascensionLevel := 0
                                  players := [p], gold := gold, runSeed := seed
                                  rngSet := RunRngSet.fromNativeSeed seed } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def enterEvent (s : Expedition) (eventId : String) : Except String Expedition := do
  let r ← step s (.enterPoint ⟨3, 1⟩ .event)
  step r (.enterEvent eventId)

/-- 1. `BRAIN_LEECH`: `actIdx < 2` gate; `SHARE_KNOWLEDGE` opens 5-card grid pick-1; `RIP` deals 5 dmg + Colorless reward. -/
private def brainLeechTest : Except String Bool := do
  let sAct3 ← startRun ["STRIKE_SILENT"] 2
  let act3Blocked := !(enterEvent sAct3 "BRAIN_LEECH").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80
  let ev ← enterEvent s0 "BRAIN_LEECH"
  let grid ← step ev (.chooseEventOption 0)
  let gridOk ← match grid.phase with
    | .eventCardGrid cards 1 (.event (.settled "BRAIN_LEECH")) => pure (cards.length == 5)
    | _ => pure false
  let picked ← step grid (.chooseRelicCards [2])
  let badCount := step grid (.chooseRelicCards [0, 1])
  let rip ← step ev (.chooseEventOption 1)
  return act3Blocked && gridOk &&
    (← player picked).deck.length == 2 && picked.phase == .event (.settled "BRAIN_LEECH") &&
    !badCount.isOk &&
    rip.currentHp == 55 && rip.phase == .rewards && rip.rewards.length == 1

/-- 2. `DOLL_ROOM`: `actIdx == 1` gate; `RANDOM` (0 dmg), `TAKE_SOME_TIME` (5 dmg, 2 `StableShuffle`d dolls),
    `EXAMINE` (15 dmg, all 3 dolls). -/
private def dollRoomTest : Except String Bool := do
  let sAct1 ← startRun ["STRIKE_SILENT"] 0
  let act1Blocked := !(enterEvent sAct1 "DOLL_ROOM").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80
  let ev ← enterEvent s0 "DOLL_ROOM"
  let rand ← step ev (.chooseEventOption 0)
  let r0 := ActRoomSet.eventRng 88 false 0 "DOLL_ROOM"
  let expRand := (r0.nextItem ["DAUGHTER_OF_THE_WIND", "MR_STRUGGLES", "BING_BONG"]).1.getD ""
  let takePage ← step ev (.chooseEventOption 1)
  let (shuf2, _) := Rng.unstableShuffle ["BING_BONG", "DAUGHTER_OF_THE_WIND", "MR_STRUGGLES"] r0
  let takeDone ← step takePage (.chooseEventOption 0)
  let examPage ← step ev (.chooseEventOption 2)
  let examDone ← step examPage (.chooseEventOption 2)
  return act1Blocked &&
    (← player rand).relics.any (·.modelId == ModelId.mkRelic expRand) &&
    takePage.currentHp == 55 &&
    (← player takeDone).relics.any (·.modelId == ModelId.mkRelic shuf2[0]!) &&
    examPage.currentHp == 45 &&
    (← player examDone).relics.any (·.modelId == ModelId.mkRelic shuf2[2]!)

/-- 3. `MUSEUM_OF_TORTURE`: Act 2 gate; `INITIAL → LOCKED → DISPLAY`; `TAKE` grants rolled relic + random modifier curse;
    `BREAK_OUT` loses 10 max HP. -/
private def museumOfTortureTest : Except String Bool := do
  let sAct1 ← startRun ["STRIKE_SILENT"] 0
  let act1Blocked := !(enterEvent sAct1 "MUSEUM_OF_TORTURE").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80
  let ev ← enterEvent s0 "MUSEUM_OF_TORTURE"
  let locked ← step ev (.chooseEventOption 0)
  let display ← step locked (.chooseEventOption 0)
  let r0 := ActRoomSet.eventRng 88 false 0 "MUSEUM_OF_TORTURE"
  let expRelic := (r0.nextItem ["OBSIDIAN_VICE", "THUMBSCREW", "TORMENTOUS_COLLAR"]).1.getD ""
  let take ← step display (.chooseEventOption 0)
  let pT ← player take
  let brk ← step display (.chooseEventOption 1)
  return act1Blocked &&
    pT.relics.any (·.modelId == ModelId.mkRelic expRelic) &&
    pT.deck.length == 2 && pT.deck.any (fun c => vanillaCurseModifierPool.contains c.modelId.entry) &&
    brk.maxHp == 70

/-- 4. `POTION_COURIER`: Act > 0 gate; `GRAB_POTIONS` offers 3× `FOUL_POTION` on one screen;
    `RANSACK` offers 1 Uncommon unlocked potion. -/
private def potionCourierTest : Except String Bool := do
  let sAct1 ← startRun ["STRIKE_SILENT"] 0
  let act1Blocked := !(enterEvent sAct1 "POTION_COURIER").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 1
  let ev ← enterEvent s0 "POTION_COURIER"
  let grab ← step ev (.chooseEventOption 0)
  let all3Foul := grab.phase == .rewards && grab.rewards.length == 3 &&
    grab.rewards.all fun r => match r with
      | .independent (.potion mid) _ => mid == ModelId.mkPotion "FOUL_POTION"
      | _ => false
  let ransack ← step ev (.chooseEventOption 1)
  let pR ← player ransack
  let uncOk := ransack.phase == .rewards && ransack.rewards.length == 1 &&
    (match ransack.rewards.head? with
     | some (.independent (.potion mid) _) =>
         (vanillaOutOfCombatPotionPool pR).any (fun (id, rar) => id == mid.entry && rar == .uncommon)
     | _ => false)
  return act1Blocked && all3Foul && uncOk

/-- 5. `ROOM_FULL_OF_CHEESE`: `actIdx < 2` gate; `GORGE` opens 8-Common-card grid pick-2;
    `SEARCH` deals 14 dmg + `CHOSEN_CHEESE`. -/
private def roomFullOfCheeseTest : Except String Bool := do
  let sAct3 ← startRun ["STRIKE_SILENT"] 2
  let act3Blocked := !(enterEvent sAct3 "ROOM_FULL_OF_CHEESE").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80
  let ev ← enterEvent s0 "ROOM_FULL_OF_CHEESE"
  let gorge ← step ev (.chooseEventOption 0)
  let gridOk ← match gorge.phase with
    | .eventCardGrid cards 2 (.event (.settled "ROOM_FULL_OF_CHEESE")) =>
        pure (cards.length == 8 && cards.all (·.rarity == .common))
    | _ => pure false
  let picked ← step gorge (.chooseRelicCards [0, 7])
  let search ← step ev (.chooseEventOption 1)
  return act3Blocked && gridOk &&
    (← player picked).deck.length == 3 &&
    search.currentHp == 46 && (← player search).relics.any (·.modelId == ModelId.mkRelic "CHOSEN_CHEESE")

/-- 6. `SELF_HELP_BOOK`: type-filtered Sharp(2)/Nimble(2)/Swift(2) options with per-type locking and `NO_OPTIONS` fallback. -/
private def selfHelpBookTest : Except String Bool := do
  -- Deck with Attack + Skill only → Power option locked.
  let s0 ← startRun ["STRIKE_SILENT", "STRIKE_SILENT", "DEFEND_SILENT", "DEFEND_SILENT"] 1
  let ev ← enterEvent s0 "SELF_HELP_BOOK"
  let atk ← step ev (.chooseEventOption 0 (some [1]))
  let skl ← step ev (.chooseEventOption 1 (some [3]))
  let powLocked := step ev (.chooseEventOption 2)
  -- Deck with only a Curse (un-enchantable for Sharp/Nimble/Swift) → single `NO_OPTIONS`.
  let sNone ← startRun ["DECAY"] 1
  let evNone ← enterEvent sNone "SELF_HELP_BOOK"
  let skipped ← step evNone (.chooseEventOption 0)
  let pA ← player atk
  let pS ← player skl
  return pA.deck.any (fun c => c.instanceId == 1 && c.enchantment == some { modelId := ModelId.mkEnchantment "SHARP", amount := 2 }) &&
    pS.deck.any (fun c => c.instanceId == 3 && c.enchantment == some { modelId := ModelId.mkEnchantment "NIMBLE", amount := 2 }) &&
    (match powLocked with | .error msg => msg == "event option is locked: READ_ENTIRE_BOOK_LOCKED" | _ => false) &&
    skipped.phase == .event (.settled "SELF_HELP_BOOK")

/-- 7. `SYMBIOTE`: Act > 0 gate; `APPROACH` enchants `CORRUPTED(1)` (or locks if none); `KILL_WITH_FIRE` transforms 1 card. -/
private def symbioteTest : Except String Bool := do
  let sAct1 ← startRun ["STRIKE_SILENT"] 0
  let act1Blocked := !(enterEvent sAct1 "SYMBIOTE").isOk
  let s0 ← startRun ["STRIKE_SILENT", "STRIKE_SILENT", "DEFEND_SILENT"] 1
  let ev ← enterEvent s0 "SYMBIOTE"
  let app ← step ev (.chooseEventOption 0 (some [1]))
  let fire ← step ev (.chooseEventOption 1 (some [3]))
  let pA ← player app
  let pF ← player fire
  return act1Blocked &&
    pA.deck.any (fun c => c.instanceId == 1 && c.enchantment == some { modelId := ModelId.mkEnchantment "CORRUPTED", amount := 1 }) &&
    pF.deck.length == 3 && !pF.deck.any (fun c => c.instanceId == 3 && c.modelId == ModelId.mkCard "DEFEND_SILENT")

/-- 8. `TEA_MASTER`: `actIdx < 2 && gold ≥ 150` gate; `BONE_TEA` (`50g`), `EMBER_TEA` (`150g`), `TEA_OF_DISCOURTESY` (free). -/
private def teaMasterTest : Except String Bool := do
  let sPoor ← startRun ["STRIKE_SILENT"] 1 60 80 149
  let sAct3 ← startRun ["STRIKE_SILENT"] 2 60 80 200
  let gatesOk := !(enterEvent sPoor "TEA_MASTER").isOk && !(enterEvent sAct3 "TEA_MASTER").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80 200
  let ev ← enterEvent s0 "TEA_MASTER"
  let bone ← step ev (.chooseEventOption 0)
  let ember ← step ev (.chooseEventOption 1)
  let disc ← step ev (.chooseEventOption 2)
  return gatesOk &&
    bone.nav.runState.gold == 150 && (← player bone).relics.any (·.modelId == ModelId.mkRelic "BONE_TEA") &&
    ember.nav.runState.gold == 50 && (← player ember).relics.any (·.modelId == ModelId.mkRelic "EMBER_TEA") &&
    disc.nav.runState.gold == 200 && (← player disc).relics.any (·.modelId == ModelId.mkRelic "TEA_OF_DISCOURTESY")

/-- 9. `THIS_OR_THAT`: `PLAIN` (`-6hp`, rolled `NextInt(41, 69)` gold) and `ORNATE` (front relic + `CLUMSY`). -/
private def thisOrThatTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"] 0 60 80 100
  let ev ← enterEvent s0 "THIS_OR_THAT"
  let r0 := ActRoomSet.eventRng 88 false 0 "THIS_OR_THAT"
  let expGold := (r0.nextIntRange 41 69).1.toNat
  let plain ← step ev (.chooseEventOption 0)
  let ornate ← step ev (.chooseEventOption 1)
  let pO ← player ornate
  return plain.currentHp == 54 && plain.nav.runState.gold == 100 + expGold &&
    pO.relics.length == 1 && pO.deck.any (·.modelId == ModelId.mkCard "CLUMSY")

/-- 10. Shared Part 1 registry completeness (`sharedAEventEntries` 9/9 in `allSharedEvents`, total ≥ 54 events). -/
private def sharedPart1RegistryTest : Bool :=
  sharedAEventEntries.length == 9 &&
    sharedAEventEntries.all (fun (id, _) => allSharedEvents.contains id && (vanillaEventRegistry id).isSome) &&
    vanillaEventEntries.length ≥ 54

def allEventSharedWave5FTests : List (String × Bool) :=
  [ ("shared_brain_leech_act_gate_grid_and_rip_colorless", brainLeechTest.toOption == some true)
  , ("shared_doll_room_random_take_some_time_and_examine", dollRoomTest.toOption == some true)
  , ("shared_museum_of_torture_pages_relic_curse_and_break_out", museumOfTortureTest.toOption == some true)
  , ("shared_potion_courier_three_foul_potions_and_uncommon_ransack", potionCourierTest.toOption == some true)
  , ("shared_room_full_of_cheese_common_grid_and_chosen_cheese", roomFullOfCheeseTest.toOption == some true)
  , ("shared_self_help_book_type_filtered_enchantments_and_no_options", selfHelpBookTest.toOption == some true)
  , ("shared_symbiote_corrupted_enchantment_and_transform", symbioteTest.toOption == some true)
  , ("shared_tea_master_gates_and_three_teas", teaMasterTest.toOption == some true)
  , ("shared_this_or_that_plain_rolled_gold_and_ornate_clumsy", thisOrThatTest.toOption == some true)
  , ("shared_part1_9_events_registry_integration", sharedPart1RegistryTest) ]

end Sts2Tests.EventSharedWave5FTests
