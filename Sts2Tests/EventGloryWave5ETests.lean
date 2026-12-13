import Sts2Model

namespace Sts2Tests.EventGloryWave5ETests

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
    (seed : UInt64 := 77) (ancient : Option ModelId := none) :
    Except String Expedition := do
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
                    runState := { currentActIndex := 2, totalFloors := 35, ascensionLevel := 0
                                  players := [p], gold := gold, runSeed := seed
                                  currentActAncient := ancient
                                  rngSet := RunRngSet.fromNativeSeed seed } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def enterEvent (s : Expedition) (eventId : String) : Except String Expedition := do
  let r ← step s (.enterPoint ⟨3, 1⟩ .event)
  step r (.enterEvent eventId)

private def killDummy (s : Expedition) : Except String Expedition := do
  let some cs := s.combat | throw "missing dummy combat"
  let some dummy := cs.enemies.head? | throw "missing battle friend"
  let weak := { s with combat := some (cs.updateCreature dummy.id fun c => { c with currentHp := 1 }) }
  let some strike := ((weak.combat.bind (·.findPlayer 1)).bind (·.combatState)).bind
    (·.piles.hand.find? (·.modelId.entry == "STRIKE_SILENT")) | throw "missing strike"
  step weak (.combatInput (.playCard strike.instanceId (some dummy.id)))

/-- 1. `BATTLEWORN_DUMMY` victories: V1 (75 HP → uniform potion reward), V2 (150 HP → 2 random deck upgrades),
    V3 (300 HP → event-RNG relic reward), all with `shouldGiveRewards := false`. -/
private def battlewornDummyVictoryTest : Except String Bool := do
  let s0 ← startRun (List.replicate 5 "STRIKE_SILENT")
  let ev ← enterEvent s0 "BATTLEWORN_DUMMY"
  -- Setting 1 (V1, 75 HP)
  let c1 ← step ev (.chooseEventOption 0)
  let e1 := c1.combat.bind (·.enemies.head?)
  let v1Stats := e1.map (fun d => (d.modelId, d.maxHp, d.getPowerAmount (ModelId.mkPower "BATTLEWORN_DUMMY_TIME_LIMIT_POWER"))) ==
    some (ModelId.mkMonster "BATTLE_FRIEND_V1", 75, 3)
  let after1 ← killDummy c1
  let v1Res := after1.phase == .rewards && after1.rewards.length == 1 &&
    (match after1.rewards.head? with | some (.independent (.potion _) _) => true | _ => false)
  -- Setting 2 (V2, 150 HP)
  let c2 ← step ev (.chooseEventOption 1)
  let e2Hp := (c2.combat.bind (·.enemies.head?)).map (·.maxHp)
  let after2 ← killDummy c2
  let p2 ← player after2
  let v2Res := after2.phase == .event (.settled "BATTLEWORN_DUMMY") &&
    after2.rewards.isEmpty && p2.deck.countP (·.upgradeLevel == 1) == 2
  -- Setting 3 (V3, 300 HP)
  let c3 ← step ev (.chooseEventOption 2)
  let e3Hp := (c3.combat.bind (·.enemies.head?)).map (·.maxHp)
  let after3 ← killDummy c3
  let v3Res := after3.phase == .rewards && after3.rewards.length == 1 &&
    (match after3.rewards.head? with | some (.independent (.relic _) _) => true | _ => false)
  return v1Stats && v1Res && e2Hp == some 150 && v2Res && e3Hp == some 300 && v3Res

/-- 2. `BATTLEWORN_DUMMY` time limit: `BATTLEWORN_DUMMY_TIME_LIMIT_POWER` ticks `3 → 2 → 1 → escape`
    across 3 enemy turns, settling the event with zero rewards (`RanOutOfTime`). -/
private def battlewornDummyEscapeTest : Except String Bool := do
  let s0 ← startRun (List.replicate 5 "STRIKE_SILENT")
  let ev ← enterEvent s0 "BATTLEWORN_DUMMY"
  let c0 ← step ev (.chooseEventOption 0)
  let c1 ← step c0 (.combatInput .endTurn)
  let t1 := (c1.combat.bind (·.enemies.head?)).map (·.getPowerAmount (ModelId.mkPower "BATTLEWORN_DUMMY_TIME_LIMIT_POWER"))
  let c2 ← step c1 (.combatInput .endTurn)
  let t2 := (c2.combat.bind (·.enemies.head?)).map (·.getPowerAmount (ModelId.mkPower "BATTLEWORN_DUMMY_TIME_LIMIT_POWER"))
  let c3 ← step c2 (.combatInput .endTurn)
  return t1 == some 2 && t2 == some 1 &&
    c3.phase == .event (.settled "BATTLEWORN_DUMMY") && c3.rewards.isEmpty

/-- 3. `GRAVE_OF_THE_FORGOTTEN`: requires an Exhaust card for `SoulsPower`; `CONFRONT` adds `DECAY`
    and enchants `SOULS_POWER` (removing `.exhaust`); `ACCEPT` obtains `FORGOTTEN_SOUL`. -/
private def graveOfTheForgottenTest : Except String Bool := do
  let sNoExhaust ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"]
  let blocked := !(enterEvent sNoExhaust "GRAVE_OF_THE_FORGOTTEN").isOk
  let s0 ← startRun ["STRIKE_SILENT", "BACKSTAB", "BACKSTAB"]
  let ev ← enterEvent s0 "GRAVE_OF_THE_FORGOTTEN"
  let confront ← step ev (.chooseEventOption 0 (some [2]))
  let accept ← step ev (.chooseEventOption 1)
  let pC ← player confront
  let some bs := pC.deck.find? (·.instanceId == 2) | throw "missing backstab"
  return blocked &&
    pC.deck.any (·.modelId == ModelId.mkCard "DECAY") &&
    bs.enchantment == some { modelId := ModelId.mkEnchantment "SOULS_POWER", amount := 1 } &&
    !bs.hasKeyword .exhaust &&
    (← player accept).relics.any (·.modelId == ModelId.mkRelic "FORGOTTEN_SOUL")

/-- 4. `HUNGRY_FOR_MUSHROOMS`: `BIG_MUSHROOM` (+20 max HP) vs `FRAGRANT_MUSHROOM` (-15 HP, upgrades 2 random cards once). -/
private def hungryForMushroomsTest : Except String Bool := do
  let s0 ← startRun (List.replicate 4 "STRIKE_SILENT") 60 80
  let ev ← enterEvent s0 "HUNGRY_FOR_MUSHROOMS"
  let big ← step ev (.chooseEventOption 0)
  let frag ← step ev (.chooseEventOption 1)
  let pBig ← player big
  let pFrag ← player frag
  return big.maxHp == 100 && pBig.relics.any (·.modelId == ModelId.mkRelic "BIG_MUSHROOM") &&
    frag.currentHp == 45 && pFrag.relics.any (·.modelId == ModelId.mkRelic "FRAGRANT_MUSHROOM") &&
    pFrag.deck.countP (·.upgradeLevel == 1) == 2

/-- 5. `REFLECTIONS`: `TOUCH_A_MIRROR` downgrades 2 upgraded cards then upgrades 4 upgradable cards;
    `SHATTER` clones the entire deck and adds `BAD_LUCK`. -/
private def reflectionsTest : Except String Bool := do
  let sRaw ← startRun ["STRIKE_SILENT", "STRIKE_SILENT", "DEFEND_SILENT", "DEFEND_SILENT", "SURVIVOR", "NEUTRALIZE"]
  let p0 ← player sRaw
  let up1 ← vanillaUpgradeCard p0.deck[0]!
  let up2 ← vanillaUpgradeCard p0.deck[1]!
  let deckWith2Up := [up1, up2] ++ p0.deck.drop 2
  let s0 := { sRaw with nav.runState.players := [{ p0 with deck := deckWith2Up }] }
  let ev ← enterEvent s0 "REFLECTIONS"
  let touch ← step ev (.chooseEventOption 0)
  let pT ← player touch
  let shatter ← step ev (.chooseEventOption 1)
  let pS ← player shatter
  return pT.deck.length == 6 && pT.deck.countP (·.upgradeLevel == 1) == 4 &&
    pS.deck.length == 13 && pS.deck.any (·.modelId == ModelId.mkCard "BAD_LUCK") &&
    pS.deck.countP (·.upgradeLevel == 1) == 4

/-- 6. `ROUND_TEA_PARTY`: `CurrentHp ≥ 12` gate; `ENJOY_TEA` obtains `ROYAL_POISON` and heals to full;
    `PICK_FIGHT` → `CONTINUE_FIGHT` deals 11 HP loss and pulls a relic. -/
private def roundTeaPartyTest : Except String Bool := do
  let sLow ← startRun ["STRIKE_SILENT"] 11 80
  let lowBlocked := !(enterEvent sLow "ROUND_TEA_PARTY").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 40 80
  let ev ← enterEvent s0 "ROUND_TEA_PARTY"
  let tea ← step ev (.chooseEventOption 0)
  let fight1 ← step ev (.chooseEventOption 1)
  let fight2 ← step fight1 (.chooseEventOption 0)
  return lowBlocked &&
    tea.currentHp == 80 && (← player tea).relics.any (·.modelId == ModelId.mkRelic "ROYAL_POISON") &&
    fight2.currentHp == 29 && (← player fight2).relics.length == 1

/-- 7. `SHRINE_OF_THE_WARLORD`: disallowed when act ancient is `TANX`; grants `MIGHTY_WEAPON`, `MIGHTY_SHIELD`,
    or `CLUMSY` + `MIGHTY_WINGS`. -/
private def shrineOfTheWarlordTest : Except String Bool := do
  let sTanx ← startRun ["STRIKE_SILENT"] 60 80 200 77 (some (ModelId.mkEvent "TANX"))
  let tanxBlocked := !(enterEvent sTanx "SHRINE_OF_THE_WARLORD").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 60 80 200 77 (some (ModelId.mkEvent "VAKUU"))
  let ev ← enterEvent s0 "SHRINE_OF_THE_WARLORD"
  let weap ← step ev (.chooseEventOption 0)
  let shld ← step ev (.chooseEventOption 1)
  let wing ← step ev (.chooseEventOption 2)
  let pW ← player wing
  return tanxBlocked &&
    (← player weap).deck.any (·.modelId == ModelId.mkCard "MIGHTY_WEAPON") &&
    (← player shld).deck.any (·.modelId == ModelId.mkCard "MIGHTY_SHIELD") &&
    pW.deck.any (·.modelId == ModelId.mkCard "CLUMSY") &&
    pW.relics.any (·.modelId == ModelId.mkRelic "MIGHTY_WINGS")

/-- 8. `THERMAE_NONUPEIPE`: gates (`gold > 175`, `curHp ≤ 75% maxHp`, ancient ≠ `NONUPEIPE`);
    `THERMAL_BATHS`, `PRIVATE_OASIS`, and `DRINK_WATERS` (`-31hp`, 3× `GUILTY`, exact rolled Nonupeipe relic). -/
private def thermaeNonupeipeTest : Except String Bool := do
  let sPoor ← startRun ["STRIKE_SILENT"] 60 80 175 77 (some (ModelId.mkEvent "VAKUU"))
  let sHighHp ← startRun ["STRIKE_SILENT"] 61 80 200 77 (some (ModelId.mkEvent "VAKUU"))
  let sNonu ← startRun ["STRIKE_SILENT"] 60 80 200 77 (some (ModelId.mkEvent "NONUPEIPE"))
  let gatesOk := !(enterEvent sPoor "THERMAE_NONUPEIPE").isOk &&
    !(enterEvent sHighHp "THERMAE_NONUPEIPE").isOk &&
    !(enterEvent sNonu "THERMAE_NONUPEIPE").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 60 80 200 77 (some (ModelId.mkEvent "VAKUU"))
  let ev ← enterEvent s0 "THERMAE_NONUPEIPE"
  let r0 := ActRoomSet.eventRng 77 false 0 "THERMAE_NONUPEIPE"
  let drinkPool :=
    [ "BLESSED_ANTLER", "BRILLIANT_SCARF", "DELICATE_FROND", "DIAMOND_DIADEM"
    , "FUR_COAT", "GLITTER", "JEWELRY_BOX", "SIGNET_RING", "BEAUTIFUL_BRACELET" ]
  let expRelic := (r0.nextItem drinkPool).1.getD "BLESSED_ANTLER"
  let baths ← step ev (.chooseEventOption 0)
  let oasis ← step ev (.chooseEventOption 1)
  let drink ← step ev (.chooseEventOption 2)
  let pD ← player drink
  return gatesOk &&
    baths.nav.runState.gold == 112 && (← player baths).relics.any (·.modelId == ModelId.mkRelic "BATH_TOWEL") &&
    oasis.nav.runState.gold == 0 && (← player oasis).relics.any (·.modelId == ModelId.mkRelic "BATH_ROBES") &&
    drink.currentHp == 29 && pD.deck.countP (·.modelId == ModelId.mkCard "GUILTY") == 3 &&
    pD.relics.any (·.modelId == ModelId.mkRelic expRelic)

/-- 9. `TINKER_TIME`: 3-stage `CHOOSE_CARD_TYPE` → `CHOOSE_RIDER` → adds configured `MAD_SCIENCE`. -/
private def tinkerTimeTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"]
  let ev ← enterEvent s0 "TINKER_TIME"
  let p1 ← step ev (.chooseEventOption 0)
  let type0 ← match p1.phase with
    | .event (.active "TINKER_TIME" "CHOOSE_CARD_TYPE" _ vars) =>
        (vars.getStr? "type0").elim (throw "missing type0") pure
    | _ => throw "expected CHOOSE_CARD_TYPE"
  let p2 ← step p1 (.chooseEventOption 0)
  let rider0 ← match p2.phase with
    | .event (.active "TINKER_TIME" "CHOOSE_RIDER" _ vars) =>
        (vars.getStr? "rider0").elim (throw "missing rider0") pure
    | _ => throw "expected CHOOSE_RIDER"
  let done ← step p2 (.chooseEventOption 0)
  let pEnd ← player done
  let some ms := pEnd.deck.find? (·.modelId == ModelId.mkCard "MAD_SCIENCE") | throw "missing MAD_SCIENCE"
  let expCt := match type0 with | "SKILL" => CardType.skill | "POWER" => .power | _ => .attack
  return ms.cardType == expCt &&
    ms.gainsBlock == (expCt == .skill) &&
    ms.internalData.getStr? InternalKey.madScienceRider == some rider0

/-- 10. `TRIAL`: `REJECT` → `DOUBLE_DOWN` abandons run; `ACCEPT` covers all 3 defendants (Merchant, Noble, Nondescript). -/
private def trialTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] 50 80 100 77
  let ev0 ← enterEvent s0 "TRIAL"
  let rej ← step ev0 (.chooseEventOption 1)
  let abandoned ← step rej (.chooseEventOption 1)
  let abandonOk := abandoned.phase == .terminal .abandoned
  -- Find seeds producing defendants 0 (Merchant), 1 (Noble), 2 (Nondescript).
  let findSeed (target : Nat) : UInt64 :=
    (List.range 64).find? (fun k =>
      ((ActRoomSet.eventRng k.toUInt64 false 0 "TRIAL").nextInt 3).1 == target) |>.getD 0 |>.toUInt64
  -- Defendant 0: Merchant (Guilty: REGRET + 2 relics; Innocent: SHAME + upgrade 2)
  let sM ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] 50 80 100 (findSeed 0)
  let trM ← step (← enterEvent sM "TRIAL") (.chooseEventOption 0)
  let mG ← step trM (.chooseEventOption 0)
  let mI ← step trM (.chooseEventOption 1 (some [1, 2]))
  let pMG ← player mG
  let pMI ← player mI
  let merchantOk := pMG.deck.any (·.modelId == ModelId.mkCard "REGRET") && pMG.relics.length == 2 &&
    pMI.deck.any (·.modelId == ModelId.mkCard "SHAME") && pMI.deck.countP (·.upgradeLevel == 1) == 2
  -- Defendant 1: Noble (Guilty: heal 10; Innocent: REGRET + 300 gold)
  let sN ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] 50 80 100 (findSeed 1)
  let trN ← step (← enterEvent sN "TRIAL") (.chooseEventOption 0)
  let nG ← step trN (.chooseEventOption 0)
  let nI ← step trN (.chooseEventOption 1)
  let nobleOk := nG.currentHp == 60 &&
    nI.nav.runState.gold == 400 && (← player nI).deck.any (·.modelId == ModelId.mkCard "REGRET")
  -- Defendant 2: Nondescript (Guilty: DOUBT + 2 card rewards; Innocent: DOUBT + transform 2)
  let sD ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] 50 80 100 (findSeed 2)
  let trD ← step (← enterEvent sD "TRIAL") (.chooseEventOption 0)
  let dG ← step trD (.chooseEventOption 0)
  let dI ← step trD (.chooseEventOption 1 (some [1, 2]))
  let pDG ← player dG
  let pDI ← player dI
  let nondescriptOk := pDG.deck.any (·.modelId == ModelId.mkCard "DOUBT") &&
    dG.phase == .rewards && dG.rewards.length == 2 &&
    pDI.deck.any (·.modelId == ModelId.mkCard "DOUBT") && pDI.deck.length == 4
  return abandonOk && merchantOk && nobleOk && nondescriptOk

/-- 11. Glory `9 / 9` event catalog completeness & `EVENT2_EPOCH` gate on `REFLECTIONS`. -/
private def gloryEventRosterIntegrationTest : Except String Bool := do
  let (rooms0, _) := generateActRooms gloryActSpec {} (Rng.ofSeed 321)
  let (roomsUnlocked, _) := generateActRooms gloryActSpec { revealedEpochs := ["EVENT2_EPOCH"] } (Rng.ofSeed 321)
  let all9InRegistry := gloryActSpec.actEvents.all fun id => (vanillaEventRegistry id).isSome
  let all9InRooms := gloryActSpec.actEvents.all roomsUnlocked.events.contains
  let reflGated := !rooms0.events.contains "REFLECTIONS"
  return gloryActSpec.actEvents.length == 9 &&
    all9InRegistry && all9InRooms && reflGated &&
    vanillaEventEntries.length ≥ 45

def allEventGloryWave5ETests : List (String × Bool) :=
  [ ("glory_battleworn_dummy_v1_v2_v3_victories_and_resume_rewards", battlewornDummyVictoryTest.toOption == some true)
  , ("glory_battleworn_dummy_time_limit_escape_no_rewards", battlewornDummyEscapeTest.toOption == some true)
  , ("glory_grave_of_the_forgotten_souls_power_and_accept", graveOfTheForgottenTest.toOption == some true)
  , ("glory_hungry_for_mushrooms_big_and_fragrant", hungryForMushroomsTest.toOption == some true)
  , ("glory_reflections_touch_mirror_and_shatter", reflectionsTest.toOption == some true)
  , ("glory_round_tea_party_gate_tea_and_fight", roundTeaPartyTest.toOption == some true)
  , ("glory_shrine_of_the_warlord_tanx_gate_and_options", shrineOfTheWarlordTest.toOption == some true)
  , ("glory_thermae_nonupeipe_gates_and_drink_waters_rng", thermaeNonupeipeTest.toOption == some true)
  , ("glory_tinker_time_mad_science_type_and_rider", tinkerTimeTest.toOption == some true)
  , ("glory_trial_all_three_defendants_and_double_down_abandon", trialTest.toOption == some true)
  , ("glory_9_event_roster_and_event2_epoch_gate", gloryEventRosterIntegrationTest.toOption == some true) ]

end Sts2Tests.EventGloryWave5ETests
