import Sts2Model

namespace Sts2Tests.EventQuestWave5ATests

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Command Sts2Model.Combat Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def mkRelic (id : String) : RelicInstance :=
  let mid := ModelId.mkRelic id
  let beh := vanillaRunRelicRegistry mid
  { modelId := mid, rarity := beh.rarity.getD .event, counter := beh.initialCounter }

private def sampleBag : RelicGrabBag :=
  { common := ["ANCHOR", "BAG_OF_MARBLES", "LANTERN"].map ModelId.mkRelic
  , uncommon := ["GREMLIN_HORN", "MERCURY_HOURGLASS"].map ModelId.mkRelic
  , rare := ["CALIPERS", "CAPTAINS_WHEEL"].map ModelId.mkRelic }

private def baseMap : ActMap :=
  { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 5⟩, mapLength := 5
    points :=
      [ ⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩
      , ⟨⟨3, 1⟩, .unknown, [⟨3, 2⟩]⟩
      , ⟨⟨3, 2⟩, .treasure, [⟨3, 3⟩]⟩
      , ⟨⟨3, 3⟩, .restSite, [⟨3, 4⟩]⟩
      , ⟨⟨3, 4⟩, .monster, [⟨3, 5⟩]⟩
      , ⟨⟨3, 5⟩, .boss, []⟩ ] }

private def startBase (act : Nat) (ids : List String) (items : List String := [])
    (hp : Nat := 75) (maxHp : Nat := 80) (asc : Nat := 0)
    (charId : ModelId := silentCharacterId) : Except String Expedition := do
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player :=
    { playerId := 1, creatureId := 101, characterId := charId, deck
    , relics := items.map mkRelic, potions := [none, none, none] }
  let streams : PlayerRunRngs :=
    { rewards := some (Rng.ofSeed 67), transformations := some (Rng.ofSeed 813)
    , nonCombatGeneration := some (Rng.ofSeed 3), shops := some (Rng.ofSeed 9) }
  let pools ← silentRewardPools {}
  return { currentHp := hp, maxHp := maxHp, actCount := 3
           standardRewardPools := if asc == 0 then some pools else none
           personalRelicBag := some sampleBag
           nav := { actMap := baseMap, currentCoord := ⟨3, 0⟩, visited := [⟨3, 0⟩]
                    grabBag := sampleBag, playerRngs := [(1, streams)]
                    runState := { currentActIndex := act, ascensionLevel := asc, players := [p]
                                  gold := 100, runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def enterEventPoint (s : Expedition) (eventId : String) : Except String Expedition := do
  let r ← step s (.enterPoint ⟨3, 1⟩ .event)
  step r (.enterEvent eventId)

/-- 1. `BYRDONIS_NEST` + `BYRDONIS_EGG` + `.restHatch`:
    `EAT` grants +7 MaxHp; `TAKE` adds `BYRDONIS_EGG`, blocks re-entry via `HasEventPet`,
    deduplicates `.hatch` across 2 eggs, and `.restHatch` obtains `BYRDPIP` transforming all eggs to `BYRD_SWOOP`. -/
private def byrdonisNestAndHatchTest : Except String Bool := do
  let s0 ← startBase 0 (List.replicate 5 "STRIKE_SILENT")
  let evEat ← enterEventPoint s0 "BYRDONIS_NEST"
  let ate ← step evEat (.chooseEventOption 0)
  let leftEat ← step ate .leaveRoom
  let evTake ← enterEventPoint s0 "BYRDONIS_NEST"
  let took ← step evTake (.chooseEventOption 1)
  let afterTake ← step took .leaveRoom
  let pTook ← player afterTake
  -- Re-entering `BYRDONIS_NEST` with `BYRDONIS_EGG` (or any pet relic) must be rejected.
  let sReenter := { afterTake with nav.visited := [⟨3, 0⟩], phase := .map }
  let rejectedWithEgg := !(enterEventPoint sReenter "BYRDONIS_NEST").isOk
  let sWithWuppy ← startBase 0 (List.replicate 5 "STRIKE_SILENT") ["WUPPY"]
  let rejectedWithPet := !(enterEventPoint sWithWuppy "BYRDONIS_NEST").isOk
  -- Add a second `BYRDONIS_EGG` to verify `.hatch` is deduplicated and transforms both.
  let some egg2 := instantiateCard "BYRDONIS_EGG" 1 500 | throw "missing egg2"
  let twoEggState := { afterTake with nav.runState.players := [{ pTook with deck := pTook.deck ++ [egg2] }] }
  let toTreasure ← step (← step twoEggState (.enterPoint ⟨3, 2⟩ .treasure)) .leaveRoom
  let atRest ← step toTreasure (.enterPoint ⟨3, 3⟩ .restSite)
  let optsBefore := availableRestSiteOptions vanillaRunRelicRegistry (← player atRest)
  let rngBefore := (atRest.nav.rngsFor 1).transformations
  let hatched ← step atRest .restHatch
  let pHatched ← player hatched
  return ate.currentHp == 82 && ate.maxHp == 87 &&
    leftEat.phase == .map &&
    pTook.deck.countP (·.modelId.entry == "BYRDONIS_EGG") == 1 &&
    rejectedWithEgg && rejectedWithPet &&
    optsBefore.countP (· == .hatch) == 1 &&
    (hatched.nav.rngsFor 1).transformations == rngBefore &&
    pHatched.relics.map (·.modelId.entry) == ["BYRDPIP"] &&
    pHatched.deck.countP (·.modelId.entry == "BYRDONIS_EGG") == 0 &&
    pHatched.deck.countP (·.modelId.entry == "BYRD_SWOOP") == 2 &&
    !(step hatched .restHatch).isOk

/-- 2. `BYRDONIS_EGG` is modeled (`inheritsEmptyOnPlay := true`), unplayable in combat, and
    all 717 vanilla cards have an explicit `onPlay`. -/
private def byrdonisEggCardSemanticsTest : Bool :=
  let eggDef? := lookupCardDef "BYRDONIS_EGG"
  let eggInst? := instantiateCard "BYRDONIS_EGG" 1 42
  eggDef?.any (fun d => d.inheritsEmptyOnPlay && d.onPlay.isSome && d.restSiteHatchRelic == some (ModelId.mkRelic "BYRDPIP")) &&
    eggInst?.any (fun c => c.hasKeyword .unplayable && (vanillaCardEffect c).isSome) &&
    (allCardDefs.filter (·.onPlay.isSome)).length == 717

/-- 3. `THE_LANTERN_KEY` Option 0 (`RETURN_THE_KEY`): grants 100 gold (respecting gold hooks) and settles. -/
private def lanternKeyReturnGoldTest : Except String Bool := do
  let s0 ← startBase 1 (List.replicate 5 "STRIKE_SILENT") ["BOWLER_HAT"]
  let ev ← enterEventPoint s0 "THE_LANTERN_KEY"
  let returned ← step ev (.chooseEventOption 0)
  let left ← step returned .leaveRoom
  return returned.nav.runState.gold == 225 &&
    (match returned.phase with | .event (.settled "THE_LANTERN_KEY") => true | _ => false) &&
    left.phase == .map

/-- 4. `THE_LANTERN_KEY` Option 1 (`KEEP_THE_KEY` → `FIGHT`): multi-page event launches combat vs
    `MYSTERIOUS_KNIGHT` (HP 101 / A8 108, +6 Strength, +6 Plating), drops `SpecialCardReward(LANTERN_KEY)`,
    and returns straight to `.map` (`shouldResume := false`). -/
private def lanternKeyFightMysteriousKnightTest : Except String Bool := do
  let s0 ← startBase 1 (List.replicate 5 "STRIKE_SILENT")
  let ev ← enterEventPoint s0 "THE_LANTERN_KEY"
  let page2 ← step ev (.chooseEventOption 1)
  let cannotLeaveEarly := !(step page2 .leaveRoom).isOk
  let inCombat ← step page2 (.chooseEventOption 0)
  let some cs := inCombat.combat | throw "missing knight combat"
  let some knight := cs.enemies.head? | throw "missing mysterious knight"
  let a0Stats := knight.modelId == ModelId.mkMonster "MYSTERIOUS_KNIGHT" &&
    knight.currentHp == 101 && knight.maxHp == 101 &&
    knight.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 6 &&
    knight.getPowerAmount (ModelId.mkPower "PLATING_POWER") == 6
  -- Verify A8 HP scaling (`ToughEnemies = 8`: 108 HP).
  let sA8 ← startBase 1 (List.replicate 5 "STRIKE_SILENT") [] 75 80 8
  let inCombatA8 ← step (← step (← enterEventPoint sA8 "THE_LANTERN_KEY") (.chooseEventOption 1)) (.chooseEventOption 0)
  let a8Hp := (inCombatA8.combat.bind (·.enemies.head?)).map (·.maxHp)
  -- Drop knight to 1 HP, kill with Strike, claim LANTERN_KEY from SpecialCardReward, leave rewards -> `.map`.
  let weakKnight := { inCombat with combat := some (cs.updateCreature knight.id fun c => { c with currentHp := 1 }) }
  let some strike := ((weakKnight.combat.bind (·.findPlayer 1)).bind (·.combatState)).bind
    (·.piles.hand.find? (·.modelId.entry == "STRIKE_SILENT")) | throw "missing strike"
  let won ← step weakKnight (.combatInput (.playCard strike.instanceId (some knight.id)))
  let some keyRewardIdx := (won.rewards.findIdx? fun r =>
    match r with
    | .independent (.cards [c] true true) _ => c.modelId == ModelId.mkCard "LANTERN_KEY"
    | _ => false)
    | throw "missing SpecialCardReward for LANTERN_KEY"
  let claimed ← step won (.chooseCard keyRewardIdx 0)
  let mut settled := claimed
  for i in [:settled.rewards.length] do
    if settled.rewards[i]!.status == .pending then
      settled ← step settled (.skipReward i)
  let afterRewards ← step settled .leaveRewards
  let pEnd ← player afterRewards
  return cannotLeaveEarly && a0Stats && a8Hp == some 108 &&
    pEnd.deck.any (·.modelId == ModelId.mkCard "LANTERN_KEY") &&
    afterRewards.phase == .map

/-- 5. `LANTERN_KEY`: inert in Act 2; in Act 3 forces unknown map points to `.event` only and
    overrides `ActRoomSet.pullNextEvent` to `WAR_HISTORIAN_REPY`. -/
private def lanternKeyAct3OverrideTest : Except String Bool := do
  let sAct2 ← startBase 1 (["LANTERN_KEY"] ++ List.replicate 4 "STRIKE_SILENT")
  let act2Excl := sAct2.nav.unknownExclusions vanillaRunRelicRegistry
  let rooms : ActRoomSet := { events := ["THE_LANTERN_KEY", "BYRDONIS_NEST"] }
  let (pulledAct2, _, _) := rooms.pullNextEvent sAct2.nav.runState sAct2.currentHp sAct2.maxHp vanillaEventRegistry
  let repyBlockedAct2 := !(enterEventPoint sAct2 "WAR_HISTORIAN_REPY").isOk
  let sAct3 ← startBase 2 (["LANTERN_KEY"] ++ List.replicate 4 "STRIKE_SILENT")
  let act3Excl := sAct3.nav.unknownExclusions vanillaRunRelicRegistry
  let monsterRejectedAct3 := !(step sAct3 (.enterPoint ⟨3, 1⟩ .monster)).isOk
  let atEvRoom ← step sAct3 (.enterPoint ⟨3, 1⟩ .event)
  let (enteredRepy, roomsAfter) ← Expedition.enterNextActEvent vanillaEffectEnv atEvRoom rooms
  return act2Excl.isEmpty &&
    pulledAct2 == some (ModelId.mkEvent "THE_LANTERN_KEY") &&
    repyBlockedAct2 &&
    act3Excl == [.monster, .elite, .treasure, .shop] &&
    monsterRejectedAct3 &&
    (match enteredRepy.phase with | .event (.active "WAR_HISTORIAN_REPY" "INITIAL" _) => true | _ => false) &&
    enteredRepy.nav.runState.visitedEventIds.contains (ModelId.mkEvent "WAR_HISTORIAN_REPY") &&
    roomsAfter.eventsVisited == 1

/-- 6. `WAR_HISTORIAN_REPY` (solo, 1 `LANTERN_KEY`): `UNLOCK_CAGE` frees Repy + grants `HISTORY_COURSE`;
    `UNLOCK_CHEST` grants 2 potions + 2 relics and returns to `.event (.settled)` after leaving rewards. -/
private def warHistorianRepySingleKeyTest : Except String Bool := do
  let s0 ← startBase 2 (["LANTERN_KEY"] ++ List.replicate 4 "STRIKE_SILENT")
  -- Branch A: UNLOCK_CAGE
  let evA ← enterEventPoint s0 "WAR_HISTORIAN_REPY"
  let caged ← step evA (.chooseEventOption 0)
  let pA ← player caged
  let leftA ← step caged .leaveRoom
  -- Branch B: UNLOCK_CHEST
  let evB ← enterEventPoint s0 "WAR_HISTORIAN_REPY"
  let chested ← step evB (.chooseEventOption 1)
  let potionCount := chested.rewards.countP fun r => match r with | .independent (.potion _) _ => true | _ => false
  let relicCount := chested.rewards.countP fun r => match r with | .independent (.relic _) _ => true | _ => false
  let mut skipped := chested
  for i in [:skipped.rewards.length] do
    skipped ← step skipped (.skipReward i)
  let backToEvent ← step skipped .leaveRewards
  let leftB ← step backToEvent .leaveRoom
  return !pA.deck.any (·.modelId == ModelId.mkCard "LANTERN_KEY") &&
    pA.relics.any (·.modelId == ModelId.mkRelic "HISTORY_COURSE") &&
    caged.nav.runState.extraFlags.contains "freedRepy" &&
    caged.nav.completedQuests.length == 1 &&
    (match caged.phase with | .event (.settled "WAR_HISTORIAN_REPY") => true | _ => false) &&
    leftA.phase == .map &&
    chested.phase == .rewards && potionCount == 2 && relicCount == 2 &&
    (match backToEvent.phase with | .event (.settled "WAR_HISTORIAN_REPY") => true | _ => false) &&
    leftB.phase == .map

/-- 7. `WAR_HISTORIAN_REPY` (solo, 2 `LANTERN_KEY`s): both `CAGE → SECOND_CHEST` and
    `CHEST → Rewards → SECOND_CAGE` unlock the second page and complete both keys. -/
private def warHistorianRepyDoubleKeyTest : Except String Bool := do
  let s0 ← startBase 2 (["LANTERN_KEY", "LANTERN_KEY"] ++ List.replicate 3 "STRIKE_SILENT")
  -- Order A: Cage first -> SECOND_CHEST -> Chest rewards -> settled
  let evA ← enterEventPoint s0 "WAR_HISTORIAN_REPY"
  let afterCage ← step evA (.chooseEventOption 0)
  let midPageA := match afterCage.phase with | .event (.active "WAR_HISTORIAN_REPY" "SECOND_CHEST" _) => true | _ => false
  let keysLeftA := (← player afterCage).deck.countP (·.modelId == ModelId.mkCard "LANTERN_KEY")
  let afterChestA ← step afterCage (.chooseEventOption 0)
  let mut skA := afterChestA
  for i in [:skA.rewards.length] do skA ← step skA (.skipReward i)
  let doneA ← step skA .leaveRewards
  -- Order B: Chest first -> Rewards -> resumes SECOND_CAGE -> Cage -> settled
  let evB ← enterEventPoint s0 "WAR_HISTORIAN_REPY"
  let afterChestB ← step evB (.chooseEventOption 1)
  let mut skB := afterChestB
  for i in [:skB.rewards.length] do skB ← step skB (.skipReward i)
  let resumedB ← step skB .leaveRewards
  let midPageB := match resumedB.phase with | .event (.active "WAR_HISTORIAN_REPY" "SECOND_CAGE" _) => true | _ => false
  let doneB ← step resumedB (.chooseEventOption 0)
  let pDoneB ← player doneB
  return midPageA && keysLeftA == 1 &&
    (← player doneA).deck.countP (·.modelId == ModelId.mkCard "LANTERN_KEY") == 0 &&
    doneA.nav.completedQuests.length == 2 &&
    (match doneA.phase with | .event (.settled "WAR_HISTORIAN_REPY") => true | _ => false) &&
    midPageB &&
    pDoneB.deck.countP (·.modelId == ModelId.mkCard "LANTERN_KEY") == 0 &&
    pDoneB.relics.any (·.modelId == ModelId.mkRelic "HISTORY_COURSE") &&
    doneB.nav.runState.extraFlags.contains "freedRepy" &&
    doneB.nav.completedQuests.length == 2 &&
    (match doneB.phase with | .event (.settled "WAR_HISTORIAN_REPY") => true | _ => false)

/-- 8. `THE_LEGENDS_WERE_TRUE`: gated to Act 1 + non-empty deck + HP ≥ 10; `NAB_THE_MAP` adds
    `SPOILS_MAP`; `SLOWLY_FIND_AN_EXIT` deals 8 unblockable damage (7 with Tungsten Rod) and rolls
    1 uniform potion consuming exactly 1 `Rewards` RNG step. -/
private def theLegendsWereTrueTest : Except String Bool := do
  let sAct2 ← startBase 1 (List.replicate 5 "STRIKE_SILENT")
  let sLowHp ← startBase 0 (List.replicate 5 "STRIKE_SILENT") [] 9 80
  let sEmptyDeck ← startBase 0 []
  let gatesOk := !(enterEventPoint sAct2 "THE_LEGENDS_WERE_TRUE").isOk &&
    !(enterEventPoint sLowHp "THE_LEGENDS_WERE_TRUE").isOk &&
    !(enterEventPoint sEmptyDeck "THE_LEGENDS_WERE_TRUE").isOk
  let s0 ← startBase 0 (List.replicate 5 "STRIKE_SILENT") ["TUNGSTEN_ROD"] 50 80
  -- Branch A: NAB_THE_MAP
  let evA ← enterEventPoint s0 "THE_LEGENDS_WERE_TRUE"
  let nabbed ← step evA (.chooseEventOption 0)
  let hasSpoils := (← player nabbed).deck.any (·.modelId == ModelId.mkCard "SPOILS_MAP")
  -- Branch B: SLOWLY_FIND_AN_EXIT
  let evB ← enterEventPoint s0 "THE_LEGENDS_WERE_TRUE"
  let rngBefore := ((evB.nav.rngsFor 1).rewards.map (·.counter)).getD 99
  let exited ← step evB (.chooseEventOption 1)
  let rngAfter := ((exited.nav.rngsFor 1).rewards.map (·.counter)).getD 99
  let hasPotionReward := exited.rewards.length == 1 && exited.rewards.all fun r =>
    match r with | .independent (.potion _) _ => true | _ => false
  let doneB ← step (← step exited (.skipReward 0)) .leaveRewards
  return gatesOk && hasSpoils &&
    exited.currentHp == 43 &&
    rngAfter == rngBefore + 1 &&
    hasPotionReward &&
    (match doneB.phase with | .event (.settled "THE_LEGENDS_WERE_TRUE") => true | _ => false)

/-- 9. `SPOILS_MAP` full lifecycle: entering Act 2 binds first `.treasure` coord and attaches quest
    marker; `.openTreasureChest` rolls `[42, 52]` gold + pays 600 gold, completes & removes card,
    and rejects duplicate open. -/
private def spoilsMapAct2TreasurePayoutTest : Except String Bool := do
  let s0 ← startBase 0 (["SPOILS_MAP"] ++ List.replicate 4 "STRIKE_SILENT")
  let readyNextAct := { s0 with phase := .nextAct }
  let inAct2 ← step readyNextAct (.enterNextAct baseMap)
  let coordBound := (← player inAct2).deck.any fun c =>
    c.modelId == ModelId.mkCard "SPOILS_MAP" &&
      c.spoilsMapQuest == some ⟨1, 600, some (3, 2)⟩
  let markerAttached := (inAct2.nav.actMap.questsAt ⟨3, 2⟩).contains (ModelId.mkCard "SPOILS_MAP")
  -- Traverse Act 2: start (3,0) -> unknown (3,1) -> treasure (3,2)
  let step0 ← step (← step inAct2 (.enterPoint ⟨3, 0⟩ .event)) .leaveRoom
  let step1 ← step (← step step0 (.enterPoint ⟨3, 1⟩ .event)) .leaveRoom
  let atChest ← step step1 (.enterPoint ⟨3, 2⟩ .treasure)
  let goldBefore := atChest.nav.runState.gold
  let opened ← step atChest .openTreasureChest
  let gained := opened.nav.runState.gold - goldBefore
  let duplicateRejected := !(step opened .openTreasureChest).isOk
  return coordBound && markerAttached &&
    gained ≥ 642 && gained ≤ 652 &&
    !(← player opened).deck.any (·.modelId == ModelId.mkCard "SPOILS_MAP") &&
    !(opened.nav.actMap.questsAt ⟨3, 2⟩).contains (ModelId.mkCard "SPOILS_MAP") &&
    opened.nav.completedQuests.length == 1 &&
    duplicateRejected

/-- 10. `SPOILS_MAP` edge cases: A3 Poverty scales base chest gold (`× 0.75`) but keeps full 600,
    2 copies pay 1200, Blitz & `SILVER_CRUCIBLE` suppression grant 0 gold / 0 RNG / keep card. -/
private def spoilsMapEdgeCasesTest : Except String Bool := do
  -- A3 Poverty + 2 SpoilsMap copies
  let sA3 ← startBase 0 (["SPOILS_MAP", "SPOILS_MAP"] ++ List.replicate 3 "STRIKE_SILENT") [] 75 80 3
  let act2A3 ← step { sA3 with phase := .nextAct } (.enterNextAct baseMap)
  let atChestA3 ← step (← step (← step (← step (← step act2A3 (.enterPoint ⟨3, 0⟩ .event)) .leaveRoom)
    (.enterPoint ⟨3, 1⟩ .event)) .leaveRoom) (.enterPoint ⟨3, 2⟩ .treasure)
  let openedA3 ← step atChestA3 .openTreasureChest
  let gainedA3 := openedA3.nav.runState.gold - atChestA3.nav.runState.gold
  -- Blitz mode: 0 gold, 0 RNG, SpoilsMap untouched
  let blitzChest := { atChestA3 with isBlitz := true }
  let openedBlitz ← step blitzChest .openTreasureChest
  -- Silver Crucible suppression on 1st treasure visit
  let sCruc ← startBase 0 (["SPOILS_MAP"] ++ List.replicate 4 "STRIKE_SILENT") ["SILVER_CRUCIBLE"]
  let act2Cruc ← step { sCruc with phase := .nextAct } (.enterNextAct baseMap)
  let atChestCruc ← step (← step (← step (← step (← step act2Cruc (.enterPoint ⟨3, 0⟩ .event)) .leaveRoom)
    (.enterPoint ⟨3, 1⟩ .event)) .leaveRoom) (.enterPoint ⟨3, 2⟩ .treasure)
  let openedCruc ← step atChestCruc .openTreasureChest
  -- Base gold at A3 Poverty: floor([42..52] * 0.75) ∈ [31..39], plus 2 * 600 = [1231..1239].
  return gainedA3 ≥ 1231 && gainedA3 ≤ 1239 &&
    openedA3.nav.completedQuests.length == 2 &&
    !(← player openedA3).deck.any (·.modelId == ModelId.mkCard "SPOILS_MAP") &&
    openedBlitz.nav.runState.gold == blitzChest.nav.runState.gold &&
    (openedBlitz.nav.rngsFor 1).rewards == (blitzChest.nav.rngsFor 1).rewards &&
    (← player openedBlitz).deck.countP (·.modelId == ModelId.mkCard "SPOILS_MAP") == 2 &&
    openedCruc.nav.runState.gold == atChestCruc.nav.runState.gold &&
    (openedCruc.nav.rngsFor 1).rewards == (atChestCruc.nav.rngsFor 1).rewards &&
    (← player openedCruc).deck.countP (·.modelId == ModelId.mkCard "SPOILS_MAP") == 1

/-- 11. `ActRoomSet.pullNextEvent` skips disallowed & visited events, and `eventRng` matches
    `EventModel.cs:241` (`runSeed + slotOffset + xxh64(entry)`). -/
private def pullNextEventAndRngTest : Except String Bool := do
  let s0 ← startBase 0 (List.replicate 5 "STRIKE_SILENT")
  let rooms0 : ActRoomSet := { events := ["WAR_HISTORIAN_REPY", "BYRDONIS_NEST", "THE_LANTERN_KEY"] }
  let (ev1, rooms1, rs1) := rooms0.pullNextEvent s0.nav.runState s0.currentHp s0.maxHp vanillaEventRegistry
  let rooms1Next := rooms1.markVisited .event
  let (ev2, _, rs2) := rooms1Next.pullNextEvent rs1 s0.currentHp s0.maxHp vanillaEventRegistry
  let sharedSlot0 := ActRoomSet.eventRng 43 true 0 "THE_LANTERN_KEY"
  let sharedSlot2 := ActRoomSet.eventRng 43 true 2 "THE_LANTERN_KEY"
  let privSlot0 := ActRoomSet.eventRng 43 false 0 "BYRDONIS_NEST"
  let privSlot2 := ActRoomSet.eventRng 43 false 2 "BYRDONIS_NEST"
  return ev1 == some (ModelId.mkEvent "BYRDONIS_NEST") &&
    ev2 == some (ModelId.mkEvent "THE_LANTERN_KEY") &&
    rs2.visitedEventIds == [ModelId.mkEvent "BYRDONIS_NEST", ModelId.mkEvent "THE_LANTERN_KEY"] &&
    sharedSlot0 == sharedSlot2 &&
    privSlot0 != privSlot2

/-- 12. Wave 5A runtime sanity: 717/717 cards, 110 monsters, 4 quest events, and strict rejections. -/
private def wave5ACatalogAndRejectionsTest : Except String Bool := do
  let s0 ← startBase 0 (List.replicate 5 "STRIKE_SILENT")
  let atEv ← step s0 (.enterPoint ⟨3, 1⟩ .event)
  let unknownRejected := !(step atEv (.enterEvent "UNKNOWN_EVENT_999")).isOk
  let active ← step atEv (.enterEvent "BYRDONIS_NEST")
  let oobRejected := !(step active (.chooseEventOption 9)).isOk
  let earlyLeaveRejected := !(step active .leaveRoom).isOk
  return allCardDefs.length == 717 &&
    (allCardDefs.filter (·.onPlay.isSome)).length == 717 &&
    allMonsterDefs.length == 110 &&
    questEventEntries.length == 4 &&
    unknownRejected && oobRejected && earlyLeaveRejected

def allEventQuestWave5ATests : List (String × Bool) :=
  [ ("byrdonis_nest_eat_and_take_egg_then_rest_hatch_to_byrdpip", byrdonisNestAndHatchTest.toOption == some true)
  , ("byrdonis_egg_unplayable_in_combat_and_empty_onplay", byrdonisEggCardSemanticsTest)
  , ("the_lantern_key_return_for_100_gold", lanternKeyReturnGoldTest.toOption == some true)
  , ("the_lantern_key_keep_fight_mysterious_knight_and_claim_key", lanternKeyFightMysteriousKnightTest.toOption == some true)
  , ("lantern_key_act3_unknown_exclusions_and_pull_next_event_override", lanternKeyAct3OverrideTest.toOption == some true)
  , ("war_historian_repy_solo_single_key_cage_and_chest", warHistorianRepySingleKeyTest.toOption == some true)
  , ("war_historian_repy_solo_double_key_second_page_both_orders", warHistorianRepyDoubleKeyTest.toOption == some true)
  , ("the_legends_were_true_eligibility_nab_map_and_exit_damage_potion", theLegendsWereTrueTest.toOption == some true)
  , ("spoils_map_act2_attach_and_open_treasure_chest_payout", spoilsMapAct2TreasurePayoutTest.toOption == some true)
  , ("spoils_map_poverty_a3_double_copy_blitz_and_silver_crucible", spoilsMapEdgeCasesTest.toOption == some true)
  , ("act_room_set_pull_next_event_skips_disallowed_and_visited", pullNextEventAndRngTest.toOption == some true)
  , ("wave5a_catalog_717_cards_110_monsters_4_events_sanity", wave5ACatalogAndRejectionsTest.toOption == some true) ]

end Sts2Tests.EventQuestWave5ATests
