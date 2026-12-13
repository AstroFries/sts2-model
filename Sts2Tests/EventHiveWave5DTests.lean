import Sts2Model

namespace Sts2Tests.EventHiveWave5DTests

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

private def startRun (ids : List String) (hp : Nat := 60) (maxHp : Nat := 80) (gold : Nat := 200)
    (unlockedEpochIds : Option (List String) := none) :
    Except String Expedition := do
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player :=
    { playerId := 1, creatureId := 101, characterId := silentCharacterId, deck
    , relics := [], potions := [none, none, none], unlockedEpochIds }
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
                    runState := { currentActIndex := 1, totalFloors := 18, ascensionLevel := 0
                                  players := [p], gold := gold, runSeed := 55
                                  rngSet := RunRngSet.fromNativeSeed 55 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def enterEvent (s : Expedition) (eventId : String) : Except String Expedition := do
  let r ← step s (.enterPoint ⟨3, 1⟩ .event)
  step r (.enterEvent eventId)

/-- 1. `AMALGAMATOR`: requires ≥ 2 basic removable Strikes & ≥ 2 basic removable Defends;
    `COMBINE_STRIKES` removes 2 Strikes and adds `ULTIMATE_STRIKE`; `COMBINE_DEFENDS` adds `ULTIMATE_DEFEND`. -/
private def amalgamatorTest : Except String Bool := do
  let sFew ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "DEFEND_SILENT"]
  let fewBlocked := !(enterEvent sFew "AMALGAMATOR").isOk
  let s0 ← startRun ["STRIKE_SILENT", "STRIKE_SILENT", "STRIKE_SILENT", "DEFEND_SILENT", "DEFEND_SILENT"]
  let ev ← enterEvent s0 "AMALGAMATOR"
  let strikes ← step ev (.chooseEventOption 0 (some [1, 2]))
  let defends ← step ev (.chooseEventOption 1 none)
  let badTag := step ev (.chooseEventOption 0 (some [4, 5]))
  let pS ← player strikes
  let pD ← player defends
  return fewBlocked &&
    pS.deck.length == 4 && pS.deck.any (·.modelId == ModelId.mkCard "ULTIMATE_STRIKE") &&
    !pS.deck.any (fun c => c.instanceId == 1 || c.instanceId == 2) &&
    pD.deck.length == 4 && pD.deck.any (·.modelId == ModelId.mkCard "ULTIMATE_DEFEND") &&
    !badTag.isOk

/-- 2. `BUGSLAYER`: `EXTERMINATION` adds `EXTERMINATE`; `SQUASH` adds `SQUASH`. -/
private def bugslayerTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"]
  let ev ← enterEvent s0 "BUGSLAYER"
  let ext ← step ev (.chooseEventOption 0)
  let sq ← step ev (.chooseEventOption 1)
  return (← player ext).deck.any (·.modelId == ModelId.mkCard "EXTERMINATE") &&
    (← player sq).deck.any (·.modelId == ModelId.mkCard "SQUASH")

/-- 3. `COLORFUL_PHILOSOPHERS`: unlocked-class gate; trims other unlocked character pools to ≤ 3
    in `CardPoolColorOrder` and offers 3 uniform `[Common, Uncommon, Rare]` card rewards from the chosen pool. -/
private def colorfulPhilosophersTest : Except String Bool := do
  let sSolo ← startRun ["STRIKE_SILENT"] 60 80 200 (some [])
  let soloBlocked := !(enterEvent sSolo "COLORFUL_PHILOSOPHERS").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 60 80 200 none
  let ev ← enterEvent s0 "COLORFUL_PHILOSOPHERS"
  let poolCount ← match ev.phase with
    | .event (.active "COLORFUL_PHILOSOPHERS" "INITIAL" _ vars) => pure (vars.getNatD "poolCount" 0)
    | _ => throw "expected active colorful philosophers"
  let offered ← step ev (.chooseEventOption 0)
  return soloBlocked &&
    poolCount == 3 &&
    offered.phase == .rewards && offered.rewards.length == 3

/-- 4. `COLOSSAL_FLOWER`: `CurrentHp ≥ 19` gate; 3-stage dig (`5, 6, 7` dmg) with `35 / 75 / 135` gold
    cash-out or `POLLINOUS_CORE` relic on dig 3. -/
private def colossalFlowerTest : Except String Bool := do
  let sLow ← startRun ["STRIKE_SILENT"] 18 80 100
  let lowBlocked := !(enterEvent sLow "COLOSSAL_FLOWER").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 50 80 100
  let ev ← enterEvent s0 "COLOSSAL_FLOWER"
  let cash1 ← step ev (.chooseEventOption 0)
  let dig1 ← step ev (.chooseEventOption 1)
  let cash2 ← step dig1 (.chooseEventOption 0)
  let dig2 ← step dig1 (.chooseEventOption 1)
  let cash3 ← step dig2 (.chooseEventOption 0)
  let core ← step dig2 (.chooseEventOption 1)
  return lowBlocked &&
    cash1.nav.runState.gold == 135 &&
    dig1.currentHp == 45 && cash2.nav.runState.gold == 175 &&
    dig2.currentHp == 39 && cash3.nav.runState.gold == 235 &&
    core.currentHp == 32 &&
    (← player core).relics.any (·.modelId == ModelId.mkRelic "POLLINOUS_CORE")

/-- 5. `FIELD_OF_MAN_SIZED_HOLES` & `PerfectFit`: `RESIST` removes 2 cards + adds `NORMALITY`;
    `ENTER_YOUR_HOLE` enchants `PERFECT_FIT` which moves the enchanted card to top of draw pile on reshuffle. -/
private def fieldOfManSizedHolesTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"]
  let ev ← enterEvent s0 "FIELD_OF_MAN_SIZED_HOLES"
  let res ← step ev (.chooseEventOption 0 (some [1, 2]))
  let pRes ← player res
  let hole ← step ev (.chooseEventOption 1 (some [3]))
  let pHole ← player hole
  let some pfCard := pHole.deck.find? (·.instanceId == 3) | throw "missing perfect fit card"
  -- Verify `PerfectFit.ModifyShuffleOrder` puts the enchanted card at draw pile index 0 on non-initial shuffle.
  let c1 := { pHole.deck[0]! with instanceId := 11, isCanonical := false }
  let c2 := { pHole.deck[1]! with instanceId := 12, isCanonical := false }
  let c3 := { pfCard with instanceId := 13, isCanonical := false }
  let pc : Creature := { id := 101, modelId := silentCharacterId, playerId := some 1, side := .player, currentHp := 60, maxHp := 80 }
  let enemy : Creature := { id := 200, modelId := ModelId.mkMonster "NIBBIT", side := .enemy, currentHp := 40, maxHp := 40 }
  let cp := { pHole with combatState := some { energy := 3, piles := { draw := [], discard := [c1, c2, c3] } } }
  let cs0 : CombatState := { isInProgress := true, allies := [pc], enemies := [enemy], players := [cp], shuffleRng := some (Rng.ofSeed 99) }
  let cs1 := shufflePlayerDraw cs0 (vanillaBehaviorRegistry cs0) 1
  let topDraw := ((cs1.findPlayer 1).bind (·.combatState)).bind (·.piles.draw.head?)
  return pRes.deck.length == 2 && pRes.deck.any (·.modelId == ModelId.mkCard "NORMALITY") &&
    pfCard.enchantment == some { modelId := ModelId.mkEnchantment "PERFECT_FIT", amount := 1 } &&
    topDraw.map (·.instanceId) == some 13

/-- 6. `INFESTED_AUTOMATON`: `STUDY` adds a Power card; `TOUCH_CORE` adds a 0-cost non-X card. -/
private def infestedAutomatonTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"]
  let ev ← enterEvent s0 "INFESTED_AUTOMATON"
  let study ← step ev (.chooseEventOption 0)
  let touch ← step ev (.chooseEventOption 1)
  let pStudy ← player study
  let pTouch ← player touch
  return pStudy.deck.length == 2 &&
    pStudy.deck.any (fun c => c.instanceId != 1 && c.cardType == .power) &&
    pTouch.deck.length == 2 &&
    pTouch.deck.any (fun c => c.instanceId != 1 && c.energyCost.canonical == 0 && !c.energyCost.costsX)

/-- 7. `LOST_WISP`: `CLAIM` adds `DECAY` + obtains `LOST_WISP`; `SEARCH` grants rolled `60 + NextInt(-15, 16)` gold. -/
private def lostWispTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"] 60 80 100
  let ev ← enterEvent s0 "LOST_WISP"
  let r0 := ActRoomSet.eventRng 55 false 0 "LOST_WISP"
  let (delta, _) := r0.nextIntRange (-15) 16
  let expGold := (60 + delta).toNat
  let claim ← step ev (.chooseEventOption 0)
  let search ← step ev (.chooseEventOption 1)
  let pC ← player claim
  return pC.deck.any (·.modelId == ModelId.mkCard "DECAY") &&
    pC.relics.any (·.modelId == ModelId.mkRelic "LOST_WISP") &&
    search.nav.runState.gold == 100 + expGold

/-- 8. `SPIRIT_GRAFTER`: `LET_IT_IN` heals 25 + adds `METAMORPHOSIS`; `REJECTION` upgrades 1 card + deals 10 dmg. -/
private def spiritGrafterTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] 40 80 100
  let ev ← enterEvent s0 "SPIRIT_GRAFTER"
  let letIn ← step ev (.chooseEventOption 0)
  let rej ← step ev (.chooseEventOption 1 (some [1]))
  let pL ← player letIn
  let pR ← player rej
  return letIn.currentHp == 65 && pL.deck.any (·.modelId == ModelId.mkCard "METAMORPHOSIS") &&
    rej.currentHp == 30 && pR.deck.any (fun c => c.instanceId == 1 && c.upgradeLevel == 1)

/-- 9. `ZEN_WEAVER`: `gold ≥ 125` gate; `BREATHING_TECHNIQUES` (`25g`, `ENLIGHTENMENT`), `EMOTIONAL_AWARENESS`
    (`125g`, remove 1), and `ARACHNID_ACUPUNCTURE` (`250g`, remove 2, locked when `< 250g`). -/
private def zenWeaverTest : Except String Bool := do
  let sPoor ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] 60 80 124
  let poorBlocked := !(enterEvent sPoor "ZEN_WEAVER").isOk
  let sMid ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] 60 80 200
  let evMid ← enterEvent sMid "ZEN_WEAVER"
  let breath ← step evMid (.chooseEventOption 0)
  let emo ← step evMid (.chooseEventOption 1 (some [1]))
  let locked3 := step evMid (.chooseEventOption 2 (some [1, 2]))
  let sRich ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] 60 80 300
  let evRich ← enterEvent sRich "ZEN_WEAVER"
  let acu ← step evRich (.chooseEventOption 2 (some [1, 2]))
  return poorBlocked &&
    breath.nav.runState.gold == 175 && (← player breath).deck.any (·.modelId == ModelId.mkCard "ENLIGHTENMENT") &&
    emo.nav.runState.gold == 75 && (← player emo).deck.length == 2 &&
    (match locked3 with | .error msg => msg == "event option is locked: LOCKED" | _ => false) &&
    acu.nav.runState.gold == 50 && (← player acu).deck.length == 1

/-- 10. Hive `10 / 10` event catalog completeness & `EVENT3_EPOCH` gate integration. -/
private def hiveEventRosterIntegrationTest : Except String Bool := do
  let (rooms0, _) := generateActRooms hiveActSpec {} (Rng.ofSeed 321)
  let (roomsUnlocked, _) := generateActRooms hiveActSpec { revealedEpochs := ["EVENT3_EPOCH"] } (Rng.ofSeed 321)
  let all10InRegistry := hiveActSpec.actEvents.all fun id => (vanillaEventRegistry id).isSome
  let all10InRooms := hiveActSpec.actEvents.all roomsUnlocked.events.contains
  let philoGated := !rooms0.events.contains "COLORFUL_PHILOSOPHERS"
  return all10InRegistry && all10InRooms && philoGated &&
    hiveActSpec.actEvents.length == 10 &&
    hiveEventEntries.length == 9 &&
    vanillaEventEntries.length ≥ 36

def allEventHiveWave5DTests : List (String × Bool) :=
  [ ("amalgamator_basic_tag_gate_and_ultimate_cards", amalgamatorTest.toOption == some true)
  , ("bugslayer_exterminate_and_squash", bugslayerTest.toOption == some true)
  , ("colorful_philosophers_unlocked_gate_trim_and_three_rewards", colorfulPhilosophersTest.toOption == some true)
  , ("colossal_flower_hp_gate_three_digs_and_pollinous_core", colossalFlowerTest.toOption == some true)
  , ("field_of_man_sized_holes_normality_and_perfect_fit_shuffle", fieldOfManSizedHolesTest.toOption == some true)
  , ("infested_automaton_power_and_zero_cost_cards", infestedAutomatonTest.toOption == some true)
  , ("lost_wisp_decay_relic_and_rolled_gold", lostWispTest.toOption == some true)
  , ("spirit_grafter_heal_metamorphosis_and_upgrade_damage", spiritGrafterTest.toOption == some true)
  , ("zen_weaver_gold_gate_enlightenment_removals_and_lock", zenWeaverTest.toOption == some true)
  , ("hive_full_10_event_pool_and_epoch_gate_integration", hiveEventRosterIntegrationTest.toOption == some true) ]

end Sts2Tests.EventHiveWave5DTests
