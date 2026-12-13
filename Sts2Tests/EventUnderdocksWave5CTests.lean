import Sts2Model

namespace Sts2Tests.EventUnderdocksWave5CTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Command Sts2Model.Combat Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def mkRelic (id : String) : RelicInstance :=
  let mid := ModelId.mkRelic id
  let beh := vanillaRunRelicRegistry mid
  { modelId := mid, rarity := beh.rarity.getD .event, counter := beh.initialCounter }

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

private def startRun (ids : List String) (items : List String := [])
    (hp : Nat := 70) (maxHp : Nat := 80) (gold : Nat := 150) (floors : Nat := 6) (asc : Nat := 0) :
    Except String Expedition := do
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player :=
    { playerId := 1, creatureId := 101, characterId := silentCharacterId, deck
    , relics := items.map mkRelic, potions := [none, none, none] }
  let streams : PlayerRunRngs :=
    { rewards := some (Rng.ofSeed 67), transformations := some (Rng.ofSeed 813)
    , nonCombatGeneration := some (Rng.ofSeed 3), shops := some (Rng.ofSeed 9) }
  let basePools ← silentRewardPools {}
  let pools : StandardCombatRewardPools := { basePools with colorlessCards := (colorlessShopCards {}).map (·.candidate) }
  return { currentHp := hp, maxHp := maxHp, actCount := 3
           standardRewardPools := if asc == 0 then some pools else none
           personalRelicBag := some sampleBag
           nav := { actMap := baseMap, currentCoord := ⟨3, 0⟩, visited := [⟨3, 0⟩]
                    grabBag := sampleBag, playerRngs := [(1, streams)]
                    runState := { currentActIndex := 0, totalFloors := floors, ascensionLevel := asc
                                  players := [p], gold := gold, runSeed := 43
                                  rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def enterEvent (s : Expedition) (eventId : String) : Except String Expedition := do
  let r ← step s (.enterPoint ⟨3, 1⟩ .event)
  step r (.enterEvent eventId)

/-- 1. `ABYSSAL_BATHS`: `ABSTAIN` heals 10; `IMMERSE` + repeatable `LINGER` grants +2 MaxHp and
    escalating unblockable unpowered damage (`3, 4, 5, ...`), then `EXIT_BATHS` settles. -/
private def abyssalBathsTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"] [] 50 80 100
  let ev ← enterEvent s0 "ABYSSAL_BATHS"
  let abstained ← step ev (.chooseEventOption 1)
  -- Immerse: +2 MaxHp (52/82), -3 dmg (49/82), next dmg = 4
  let imm ← step ev (.chooseEventOption 0)
  -- Linger 1: +2 MaxHp (51/84), -4 dmg (47/84), next dmg = 5
  let l1 ← step imm (.chooseEventOption 0)
  -- Linger 2: +2 MaxHp (49/86), -5 dmg (44/86), next dmg = 6
  let l2 ← step l1 (.chooseEventOption 0)
  let exited ← step l2 (.chooseEventOption 1)
  return abstained.currentHp == 60 && abstained.maxHp == 80 &&
    imm.currentHp == 49 && imm.maxHp == 82 &&
    l1.currentHp == 47 && l1.maxHp == 84 &&
    l2.currentHp == 44 && l2.maxHp == 86 &&
    (match exited.phase with | .event (.settled "ABYSSAL_BATHS") => true | _ => false)

/-- 2. `DOORS_OF_LIGHT_AND_DARK`: `LIGHT` upgrades 1 chosen card; `DARK` removes 1 chosen card. -/
private def doorsOfLightAndDarkTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"]
  let ev ← enterEvent s0 "DOORS_OF_LIGHT_AND_DARK"
  let light ← step ev (.chooseEventOption 0 (some [1]))
  let dark ← step ev (.chooseEventOption 1 (some [2]))
  let pL ← player light
  let pD ← player dark
  return pL.deck.any (fun c => c.instanceId == 1 && c.upgradeLevel == 1) &&
    pD.deck.length == 1 && !pD.deck.any (·.instanceId == 2)

/-- 3. `DROWNING_BEACON`: `BOTTLE` offers `GLOWWATER_POTION`; `CLIMB` loses 13 MaxHp then obtains `FRESNEL_LENS`. -/
private def drowningBeaconTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"] [] 75 80 100
  let ev ← enterEvent s0 "DROWNING_BEACON"
  let bottled ← step ev (.chooseEventOption 0)
  let skipBot ← step bottled (.skipReward 0)
  let afterBot ← step skipBot .leaveRewards
  let climbed ← step ev (.chooseEventOption 1)
  let pC ← player climbed
  return bottled.phase == .rewards &&
    bottled.rewards == [.independent (.potion (ModelId.mkPotion "GLOWWATER_POTION"))] &&
    (match afterBot.phase with | .event (.settled "DROWNING_BEACON") => true | _ => false) &&
    climbed.maxHp == 67 && climbed.currentHp == 67 &&
    pC.relics.any (·.modelId == ModelId.mkRelic "FRESNEL_LENS")

/-- 4. `ENDLESS_CONVEYOR`: `gold ≥ 120` gate; `OBSERVE_CHEF` upgrades 1 random card; repeatable
    grabbing rolls dishes without repeating `_lastDishId`, forces `SEAPUNK_SALAD` (`FEEDING_FRENZY`)
    on the 5th grab without consuming RNG, and locks when `gold < 40`. -/
private def endlessConveyorTest : Except String Bool := do
  let sPoor ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 119
  let poorBlocked := !(enterEvent sPoor "ENDLESS_CONVEYOR").isOk
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] [] 70 80 400
  let ev0 ← enterEvent s0 "ENDLESS_CONVEYOR"
  let observed ← step ev0 (.chooseEventOption 1)
  let pObs ← player observed
  -- Grab 4 dishes to reach grab #5 (`SEAPUNK_SALAD` guaranteed on numGrabs == 5!).
  let mut cur := ev0
  let mut dishes : List String := []
  for _ in [:5] do
    let dish ← match cur.phase with
      | .event (.active "ENDLESS_CONVEYOR" _ _ v) => pure ((v.getStr? "dish").getD "")
      | _ => throw "expected active endless conveyor"
    dishes := dishes ++ [dish]
    let pCur ← player cur
    let sel := if dish == "JELLY_LIVER" then some [(pCur.deck[0]!).instanceId] else none
    cur ← step cur (.chooseEventOption 0 sel)
    if cur.phase == .rewards then
      cur ← step cur (.skipReward 0)
      cur ← step cur .leaveRewards
  let pAfter5 ← player cur
  let left ← step cur (.chooseEventOption 1)
  -- Verify LOCKED when gold drops below 40.
  let poorActive := { cur with nav.runState.gold := 39 }
  let lockedErr := step poorActive (.chooseEventOption 0)
  return poorBlocked &&
    pObs.deck.countP (·.upgradeLevel == 1) == 1 &&
    dishes.length == 5 && dishes[4]? == some "SEAPUNK_SALAD" &&
    pAfter5.deck.any (·.modelId == ModelId.mkCard "FEEDING_FRENZY") &&
    (match left.phase with | .event (.settled "ENDLESS_CONVEYOR") => true | _ => false) &&
    (match lockedErr with | .error msg => msg == "event option is locked: LOCKED" | _ => false)

/-- 5. `PUNCH_OFF`: floor ≥ 6 gate; `NAB` adds `INJURY` + offers `RelicReward`; `I_CAN_TAKE_THEM → FIGHT`
    spawns 2 `PUNCH_CONSTRUCT`s (`FAST_PUNCH_MOVE` on first, `StartingHpReduction ∈ [2, 10)`) with
    extra `[RelicReward, PotionReward]` on victory. -/
private def punchOffTest : Except String Bool := do
  -- `enterPoint` increments `totalFloors` by 1, so start at 4 -> 5 (< 6) vs 5 -> 6 (≥ 6).
  let sEarly ← startRun ["STRIKE_SILENT"] [] 70 80 100 4
  let earlyBlocked := !(enterEvent sEarly "PUNCH_OFF").isOk
  let s0 ← startRun ["STRIKE_SILENT"] [] 70 80 100 5
  let ev ← enterEvent s0 "PUNCH_OFF"
  let nabbed ← step ev (.chooseEventOption 0)
  let pNab ← player nabbed
  let page2 ← step ev (.chooseEventOption 1)
  let combatExp ← step page2 (.chooseEventOption 0)
  let some cs := combatExp.combat | throw "missing punch off combat"
  let encRng := Rng.forEncounter 43 6 "PUNCH_OFF_EVENT_ENCOUNTER"
  let (red1, r1) := encRng.nextIntRange 2 10
  let (red2, _) := r1.nextIntRange 2 10
  let e0 := cs.enemies[0]!
  let e1 := cs.enemies[1]!
  return earlyBlocked &&
    nabbed.phase == .rewards && nabbed.rewards.length == 1 &&
    pNab.deck.any (·.modelId == ModelId.mkCard "INJURY") &&
    combatExp.phase == .combat &&
    combatExp.encounter == some (ModelId.mkEncounter "PUNCH_OFF_EVENT_ENCOUNTER") &&
    combatExp.extraRewardSpecs == [.relic, .potion] &&
    cs.enemies.length == 2 &&
    e0.maxHp == 55 && e0.currentHp == 55 - red1.toNat &&
    e1.maxHp == 55 && e1.currentHp == 55 - red2.toNat &&
    e0.monster.map (·.currentMoveId) == some "FAST_PUNCH_MOVE" &&
    e1.monster.map (·.currentMoveId) == some "READY_MOVE"

/-- 6. `SPIRALING_WHIRLPOOL`: basic Strike/Defend gate; `OBSERVE` enchants `Spiral(1)` (adds +1 replay);
    `DRINK` heals `(int)(MaxHp * 0.33)`. -/
private def spiralingWhirlpoolTest : Except String Bool := do
  let sNoBasic ← startRun ["BACKFLIP", "SURVIVOR"]
  let noBasicBlocked := !(enterEvent sNoBasic "SPIRALING_WHIRLPOOL").isOk
  let s0 ← startRun ["STRIKE_SILENT", "BACKFLIP"] [] 40 100 100
  let ev ← enterEvent s0 "SPIRALING_WHIRLPOOL"
  -- Auto-selects the sole Spiral-eligible card (Strike, since Backflip is not Basic).
  let observed ← step ev (.chooseEventOption 0)
  let pObs ← player observed
  let some spiralCard := pObs.deck.find? (·.instanceId == 1) | throw "missing spiral card"
  let drunk ← step ev (.chooseEventOption 1)
  return noBasicBlocked &&
    spiralCard.enchantment == some { modelId := ModelId.mkEnchantment "SPIRAL", amount := 1 } &&
    spiralCard.enchantedReplayCount == 1 &&
    drunk.currentHp == 73

/-- 7. `SUNKEN_TREASURY`: `FIRST_CHEST` grants rolled `60 ± 8` gold; `SECOND_CHEST` grants rolled
    `333 ± 30` gold + `GREED` curse. -/
private def sunkenTreasuryTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"] [] 70 80 100
  let ev ← enterEvent s0 "SUNKEN_TREASURY"
  let r0 := ActRoomSet.eventRng 43 false 0 "SUNKEN_TREASURY"
  let (d1, r1) := r0.nextInt 16
  let (d2, _) := r1.nextInt 61
  let expSmall := (60 + (Int.ofNat d1 - 8)).toNat
  let expLarge := (333 + (Int.ofNat d2 - 30)).toNat
  let first ← step ev (.chooseEventOption 0)
  let second ← step ev (.chooseEventOption 1)
  let pSec ← player second
  return first.nav.runState.gold == 100 + expSmall &&
    second.nav.runState.gold == 100 + expLarge &&
    pSec.deck.any (·.modelId == ModelId.mkCard "GREED")

/-- 8. `TRASH_HEAP`: `CurrentHp > 5` gate; `DIVE_IN` deals 8 damage + obtains random relic from 5-relic table
    via Event `Rng`; `GRAB` grants 100 gold + adds random card from 10-card table via Event `Rng`. -/
private def trashHeapTest : Except String Bool := do
  let sLow ← startRun ["STRIKE_SILENT"] [] 5 80 100
  let lowBlocked := !(enterEvent sLow "TRASH_HEAP").isOk
  let s0 ← startRun ["STRIKE_SILENT"] [] 50 80 100
  let ev ← enterEvent s0 "TRASH_HEAP"
  let r0 := ActRoomSet.eventRng 43 false 0 "TRASH_HEAP"
  let relics := ["DARKSTONE_PERIAPT", "DREAM_CATCHER", "HAND_DRILL", "MAW_BANK", "THE_BOOT"]
  let cards := ["CALTROPS", "CLASH", "DISTRACTION", "DUAL_WIELD", "ENTRENCH", "HELLO_WORLD", "OUTMANEUVER", "REBOUND", "RIP_AND_TEAR", "STACK"]
  let (expRelic?, _) := r0.nextItem relics
  let (expCard?, _) := r0.nextItem cards
  let some expRelic := expRelic? | throw "empty relics"
  let some expCard := expCard? | throw "empty cards"
  let dived ← step ev (.chooseEventOption 0)
  let pD ← player dived
  let grabbed ← step ev (.chooseEventOption 1)
  let pG ← player grabbed
  return lowBlocked &&
    dived.currentHp == 42 && pD.relics.any (·.modelId == ModelId.mkRelic expRelic) &&
    grabbed.nav.runState.gold == 200 && pG.deck.any (·.modelId == ModelId.mkCard expCard)

/-- 9. `WATERFALL_OF_OBVIOUS_SECRETS`: 2-page flow; `BE_NICE` adds `DINGY_DAGGER`; `BEAT_UP` pulls relic
    via Event `Rng` + adds 2× `GUILTY`; `NEGOTIATE` (locked if `< 70` gold) spends 70 gold and adds 1
    uniform Rare class card (un-upgraded). -/
private def waterfallOfObviousSecretsTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"] [] 70 80 80
  let ev0 ← enterEvent s0 "WATERFALL_OF_OBVIOUS_SECRETS"
  let ev ← step ev0 (.chooseEventOption 0)
  let nice ← step ev (.chooseEventOption 0)
  let pNice ← player nice
  let beat ← step ev (.chooseEventOption 1)
  let pBeat ← player beat
  let neg ← step ev (.chooseEventOption 2)
  let pNeg ← player neg
  let sPoor ← startRun ["STRIKE_SILENT"] [] 70 80 69
  let evPoor0 ← enterEvent sPoor "WATERFALL_OF_OBVIOUS_SECRETS"
  let evPoor ← step evPoor0 (.chooseEventOption 0)
  let lockedErr := step evPoor (.chooseEventOption 2)
  return pNice.deck.any (·.modelId == ModelId.mkCard "DINGY_DAGGER") &&
    pBeat.relics.length == 1 &&
    pBeat.deck.countP (·.modelId == ModelId.mkCard "GUILTY") == 2 &&
    neg.nav.runState.gold == 10 &&
    pNeg.deck.length == 2 &&
    pNeg.deck.any (fun c => c.instanceId != 1 && c.rarity == .rare && c.upgradeLevel == 0) &&
    (match lockedErr with | .error msg => msg == "event option is locked: NEGOTIATE_LOCKED" | _ => false)

/-- 10. `WATERLOGGED_SCRIPTORIUM`: `gold ≥ 55` gate; `BLOODY_INK` +6 MaxHp; `TENTACLE_QUILL` (`55g`)
    and `PRICKLY_SPONGE` (`120g`, locked when `< 120g`) enchant 1 / 2 cards with `Steady` (`Retain`). -/
private def waterloggedScriptoriumTest : Except String Bool := do
  let sPoor ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 54
  let poorBlocked := !(enterEvent sPoor "WATERLOGGED_SCRIPTORIUM").isOk
  let sMid ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 80
  let evMid ← enterEvent sMid "WATERLOGGED_SCRIPTORIUM"
  let ink ← step evMid (.chooseEventOption 0)
  let quill ← step evMid (.chooseEventOption 1 (some [1]))
  let pQ ← player quill
  let spongeLocked := step evMid (.chooseEventOption 2 (some [1, 2]))
  let sRich ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] [] 70 80 150
  let evRich ← enterEvent sRich "WATERLOGGED_SCRIPTORIUM"
  let sponge ← step evRich (.chooseEventOption 2 (some [1, 2]))
  let pS ← player sponge
  return poorBlocked &&
    ink.maxHp == 86 && ink.currentHp == 76 &&
    quill.nav.runState.gold == 25 &&
    pQ.deck.any (fun c => c.instanceId == 1 && c.hasKeyword .retain &&
      c.enchantment == some { modelId := ModelId.mkEnchantment "STEADY", amount := 1 }) &&
    (match spongeLocked with | .error msg => msg == "event option is locked: PRICKLY_SPONGE_LOCKED" | _ => false) &&
    sponge.nav.runState.gold == 30 &&
    pS.deck.countP (fun c => c.hasKeyword .retain &&
      c.enchantment == some { modelId := ModelId.mkEnchantment "STEADY", amount := 1 }) == 2

/-- 11. `WUPPY_IN_TROUBLE`: `HasEventPet` gate; `HELP_IMMEDIATELY` adds `INJURY` + `WUPPY` (60 MaxHp);
    `BE_CAUTIOUS` deals `5%` CurrentHp damage + `WUPPY` (30 MaxHp); `IGNORE` offers 1 uniform potion. -/
private def wuppyInTroubleTest : Except String Bool := do
  let sPet ← startRun ["STRIKE_SILENT"] ["BYRDPIP"] 80 80 100
  let petBlocked := !(enterEvent sPet "WUPPY_IN_TROUBLE").isOk
  let s0 ← startRun ["STRIKE_SILENT"] [] 80 80 100
  let ev ← enterEvent s0 "WUPPY_IN_TROUBLE"
  let help ← step ev (.chooseEventOption 0)
  let pH ← player help
  let cautious ← step ev (.chooseEventOption 1)
  let pC ← player cautious
  let ignored ← step ev (.chooseEventOption 2)
  return petBlocked &&
    pH.deck.any (·.modelId == ModelId.mkCard "INJURY") &&
    pH.relics.any (fun r => r.modelId == ModelId.mkRelic "WUPPY" &&
      r.counter == 60 && r.internalData.getNatD InternalKey.wuppyMaxHp 0 == 60) &&
    cautious.currentHp == 76 &&
    pC.relics.any (fun r => r.modelId == ModelId.mkRelic "WUPPY" &&
      r.counter == 30 && r.internalData.getNatD InternalKey.wuppyMaxHp 0 == 30) &&
    ignored.phase == .rewards && ignored.rewards.length == 1

/-- 12. Underdocks `12 / 12` event catalog completeness & `generateActRooms underdocksActSpec` integration. -/
private def underdocksEventRosterIntegrationTest : Except String Bool := do
  let (rooms0, _) := generateActRooms underdocksActSpec {} (Rng.ofSeed 321)
  let all12InRegistry := underdocksActSpec.actEvents.all fun id => (vanillaEventRegistry id).isSome
  -- Note: `TRASH_HEAP` is gated behind `EVENT1_EPOCH`, so check with `EVENT1_EPOCH` revealed.
  let (roomsUnlocked, _) := generateActRooms underdocksActSpec { revealedEpochs := ["EVENT1_EPOCH"] } (Rng.ofSeed 321)
  let all12InRooms := underdocksActSpec.actEvents.all roomsUnlocked.events.contains
  let trashGatedWithoutEpoch := !rooms0.events.contains "TRASH_HEAP"
  return all12InRegistry && all12InRooms && trashGatedWithoutEpoch &&
    underdocksActSpec.actEvents.length == 12 &&
    underdocksEventEntries.length == 11 &&
    vanillaEventEntries.length ≥ 27

def allEventUnderdocksWave5CTests : List (String × Bool) :=
  [ ("abyssal_baths_abstain_and_escalating_immerse_linger", abyssalBathsTest.toOption == some true)
  , ("doors_of_light_and_dark_upgrade_and_remove", doorsOfLightAndDarkTest.toOption == some true)
  , ("drowning_beacon_glowwater_potion_and_climb_fresnel_lens", drowningBeaconTest.toOption == some true)
  , ("endless_conveyor_gate_observe_five_grabs_seapunk_and_lock", endlessConveyorTest.toOption == some true)
  , ("punch_off_floor_gate_nab_and_fight_two_punch_constructs", punchOffTest.toOption == some true)
  , ("spiraling_whirlpool_spiral_enchant_replay_and_drink_heal", spiralingWhirlpoolTest.toOption == some true)
  , ("sunken_treasury_small_and_large_chest_greed", sunkenTreasuryTest.toOption == some true)
  , ("trash_heap_hp_gate_dive_relic_and_grab_gold_card", trashHeapTest.toOption == some true)
  , ("waterfall_of_obvious_secrets_nice_beat_up_and_negotiate", waterfallOfObviousSecretsTest.toOption == some true)
  , ("waterlogged_scriptorium_steady_retain_and_gold_locks", waterloggedScriptoriumTest.toOption == some true)
  , ("wuppy_in_trouble_pet_gate_wuppy_60_30_and_ignore_potion", wuppyInTroubleTest.toOption == some true)
  , ("underdocks_full_12_event_pool_and_epoch_gate_integration", underdocksEventRosterIntegrationTest.toOption == some true) ]

end Sts2Tests.EventUnderdocksWave5CTests
