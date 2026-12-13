import Sts2Model

namespace Sts2Tests.EventOvergrowthWave5BTests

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
    (hp : Nat := 70) (maxHp : Nat := 80) (gold : Nat := 150) (asc : Nat := 0)
    (bag : RelicGrabBag := sampleBag) : Except String Expedition := do
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player :=
    { playerId := 1, creatureId := 101, characterId := silentCharacterId, deck
    , relics := items.map mkRelic, potions := [none, none, none] }
  let streams : PlayerRunRngs :=
    { rewards := some (Rng.ofSeed 67), transformations := some (Rng.ofSeed 813)
    , nonCombatGeneration := some (Rng.ofSeed 3), shops := some (Rng.ofSeed 9) }
  let pools ← silentRewardPools {}
  return { currentHp := hp, maxHp := maxHp, actCount := 3
           standardRewardPools := if asc == 0 then some pools else none
           personalRelicBag := some bag
           nav := { actMap := baseMap, currentCoord := ⟨3, 0⟩, visited := [⟨3, 0⟩]
                    grabBag := bag, playerRngs := [(1, streams)]
                    runState := { currentActIndex := 0, ascensionLevel := asc, players := [p]
                                  gold := gold, runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def enterEvent (s : Expedition) (eventId : String) : Except String Expedition := do
  let r ← step s (.enterPoint ⟨3, 1⟩ .event)
  step r (.enterEvent eventId)

/-- 1. `AROMA_OF_CHAOS`: `LET_GO` transforms 1 card via Event `Rng` (without consuming player
    `Transformations` RNG), and `MAINTAIN_CONTROL` upgrades 1 chosen card. -/
private def aromaOfChaosTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"]
  let ev ← enterEvent s0 "AROMA_OF_CHAOS"
  let p0 ← player s0
  let targetCard := p0.deck[0]!
  let evRng := ActRoomSet.eventRng 43 false 0 "AROMA_OF_CHAOS"
  let pool ← vanillaEffectEnv.transformationPool p0 targetCard
  let (expectedEntry?, _) := evRng.nextItem pool
  let some expectedEntry := expectedEntry? | throw "empty transform pool"
  let afterTransform ← step ev (.chooseEventOption 0 (some [1]))
  let pT ← player afterTransform
  let leftT ← step afterTransform .leaveRoom
  let afterUpgrade ← step ev (.chooseEventOption 1 (some [2]))
  let pU ← player afterUpgrade
  let badSelRejected := !(step ev (.chooseEventOption 1 none)).isOk
  return leftT.phase == .map &&
    (afterTransform.nav.rngsFor 1).transformations == (s0.nav.rngsFor 1).transformations &&
    pT.deck.any (·.modelId == ModelId.mkCard expectedEntry) &&
    !pT.deck.any (·.instanceId == 1) &&
    afterTransform.nav.relicCardHistory.length == 1 &&
    pU.deck.any (fun c => c.instanceId == 2 && c.upgradeLevel == 1) &&
    badSelRejected

/-- 2. `DENSE_VEGETATION`: `TRUDGE_ON` deals 8 damage then grants rolled gold `[61, 100)`;
    `REST` runs `MimicRestSiteHeal` (triggering `STONE_HUMIDIFIER` + `TINY_MAILBOX` rewards),
    resumes page `"REST"`, and `FIGHT` spawns 4 `WRIGGLER`s in `wriggler1..wriggler4`. -/
private def denseVegetationTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] ["STONE_HUMIDIFIER", "TINY_MAILBOX"] 40 80 100
  let ev ← enterEvent s0 "DENSE_VEGETATION"
  let evRng := ActRoomSet.eventRng 43 true 0 "DENSE_VEGETATION"
  let (rolledGold, _) := evRng.nextIntRange 61 100
  let trudged ← step ev (.chooseEventOption 0)
  -- Fatal TrudgeOn at 6 HP dies before gaining gold.
  let sLow ← startRun ["STRIKE_SILENT"] [] 6 80 100
  let evLow ← enterEvent sLow "DENSE_VEGETATION"
  let died ← step evLow (.chooseEventOption 0)
  -- Rest branch: heal 30% of 80 (= 24 -> 64) + Stone Humidifier (+5 -> 69/85) + Tiny Mailbox (2 potions).
  let rested ← step ev (.chooseEventOption 1)
  let rSkip1 ← step rested (.skipReward 0)
  let rSkip2 ← step rSkip1 (.skipReward 1)
  let resumed ← step rSkip2 .leaveRewards
  let combatExp ← step resumed (.chooseEventOption 0)
  let afterTurn1 ← step combatExp (.combatInput .endTurn)
  let some cs := afterTurn1.combat | throw "missing dense vegetation combat"
  let slots := cs.enemies.map fun e => e.monster.map (·.slotName)
  let moves := cs.enemies.map fun e => e.monster.map (·.currentMoveId)
  -- Also check A8 HP bounds (18..22) on DenseVegetationEventEncounter.
  let sA8 ← startRun ["STRIKE_SILENT"] [] 40 80 100 8
  let evA8 ← enterEvent sA8 "DENSE_VEGETATION"
  let restA8 ← step evA8 (.chooseEventOption 1)
  let fightA8 ← step restA8 (.chooseEventOption 0)
  let some csA8 := fightA8.combat | throw "missing A8 dense vegetation combat"
  let hpA8Ok := csA8.enemies.all fun e => 18 ≤ e.maxHp && e.maxHp ≤ 22
  return trudged.currentHp == 32 &&
    trudged.nav.runState.gold == 100 + rolledGold.toNat &&
    died.phase == .terminal .defeat && died.nav.runState.gold == 100 &&
    rested.phase == .rewards && rested.rewards.length == 2 &&
    rested.currentHp == 69 && rested.maxHp == 85 &&
    (match resumed.phase with | .event (.active "DENSE_VEGETATION" "REST" _ _) => true | _ => false) &&
    combatExp.phase == .combat &&
    combatExp.encounter == some (ModelId.mkEncounter "DENSE_VEGETATION_EVENT_ENCOUNTER") &&
    slots == [some "wriggler1", some "wriggler2", some "wriggler3", some "wriggler4"] &&
    moves == [some "NASTY_BITE_MOVE", some "WRIGGLE_MOVE", some "NASTY_BITE_MOVE", some "WRIGGLE_MOVE"] &&
    hpA8Ok

/-- 3. `JUNGLE_MAZE_ADVENTURE`: bit-exact `NextFloat(-15, 15)` decimal gold with `BOWLER_HAT`
    (`× 1.25` before truncation), plus damage-before-gold on `SOLO_QUEST`. -/
private def jungleMazeAdventureTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"] ["BOWLER_HAT"] 50 80 100
  let ev ← enterEvent s0 "JUNGLE_MAZE_ADVENTURE"
  let r0 := ActRoomSet.eventRng 43 true 0 "JUNGLE_MAZE_ADVENTURE"
  let (f1, r1) := r0.nextFloatRange (-15.0) 15.0
  let (f2, _) := r1.nextFloatRange (-15.0) 15.0
  let soloDec := (Dec.ofNat 150).add (Dec.ofFloat32 f1)
  let joinDec := (Dec.ofNat 50).add (Dec.ofFloat32 f2)
  let expSolo := (soloDec.mul (Dec.ofScaled 125 2)).truncate.toNat
  let expJoin := (joinDec.mul (Dec.ofScaled 125 2)).truncate.toNat
  let solo ← step ev (.chooseEventOption 0)
  let join ← step ev (.chooseEventOption 1)
  let sLow ← startRun ["STRIKE_SILENT"] [] 15 80 100
  let evLow ← enterEvent sLow "JUNGLE_MAZE_ADVENTURE"
  let died ← step evLow (.chooseEventOption 0)
  return solo.currentHp == 32 && solo.nav.runState.gold == 100 + expSolo &&
    join.currentHp == 50 && join.nav.runState.gold == 100 + expJoin &&
    died.phase == .terminal .defeat && died.nav.runState.gold == 100

/-- 4. `LUMINOUS_CHOIR`: `gold ≥ 149 && HasAvailableRelics` gate, `ActRoomSet.pullNextEvent`
    skipping when bag empty, `REACH_INTO_THE_FLESH` remove 2 + `SPORE_MIND`, and `OFFER_TRIBUTE`
    using post-`CalculateVars` Event `Rng` (plus locked tribute guard when gold drops). -/
private def luminousChoirTest : Except String Bool := do
  let sLowGold ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 148
  let lowGoldBlocked := !(enterEvent sLowGold "LUMINOUS_CHOIR").isOk
  let sNoRelics ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 200 0 {}
  let noRelicsBlocked := !(enterEvent sNoRelics "LUMINOUS_CHOIR").isOk
  let rooms : ActRoomSet := { events := ["LUMINOUS_CHOIR", "WELLSPRING"] }
  let (pulledNoRelics, _, _) := rooms.pullNextEvent sNoRelics.nav.runState 70 80 vanillaEventRegistry false
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] [] 70 80 149
  let ev ← enterEvent s0 "LUMINOUS_CHOIR"
  let r0 := ActRoomSet.eventRng 43 false 0 "LUMINOUS_CHOIR"
  let (delta, r1) := r0.nextInt 50
  let cost := 149 - delta
  let (sample, _) := CardRarityOddsF32.nextFloat r1
  let expRarity := rarityOfRelicSample sample
  let (_, expRelic?) := sampleBag.pullFromFront expRarity
  let some expRelic := expRelic? | throw "empty sample bag"
  let flesh ← step ev (.chooseEventOption 0 (some [1, 2]))
  let pF ← player flesh
  let tribute ← step ev (.chooseEventOption 1)
  let pT ← player tribute
  -- Simulate insufficient gold on an active Luminous Choir event to verify OFFER_TRIBUTE_LOCKED.
  let poorEv := { ev with nav.runState.gold := 0 }
  let lockedErr := step poorEv (.chooseEventOption 1)
  return lowGoldBlocked && noRelicsBlocked &&
    pulledNoRelics == some (ModelId.mkEvent "WELLSPRING") &&
    pF.deck.length == 2 && pF.deck.any (·.modelId == ModelId.mkCard "SPORE_MIND") &&
    tribute.nav.runState.gold == 149 - cost &&
    pT.relics.any (·.modelId == expRelic) &&
    (tribute.nav.rngsFor 1).rewards == (s0.nav.rngsFor 1).rewards &&
    (match lockedErr with | .error msg => msg == "event option is locked: OFFER_TRIBUTE_LOCKED" | _ => false)

/-- 5. `MORPHIC_GROVE`: `gold ≥ 100` & `≥ 2` removable cards gate; `GROUP` loses ALL gold and
    transforms 2 cards via Event `Rng`; `LONER` grants +5 MaxHp. -/
private def morphicGroveTest : Except String Bool := do
  let sLowGold ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 99
  let lowGoldBlocked := !(enterEvent sLowGold "MORPHIC_GROVE").isOk
  let sOneCard ← startRun ["STRIKE_SILENT"] [] 70 80 150
  let oneCardBlocked := !(enterEvent sOneCard "MORPHIC_GROVE").isOk
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT", "SURVIVOR"] [] 70 80 230
  let ev ← enterEvent s0 "MORPHIC_GROVE"
  let grouped ← step ev (.chooseEventOption 0 (some [1, 3]))
  let pG ← player grouped
  let loner ← step ev (.chooseEventOption 1)
  return lowGoldBlocked && oneCardBlocked &&
    grouped.nav.runState.gold == 0 &&
    pG.deck.length == 3 &&
    !pG.deck.any (·.instanceId == 1) && !pG.deck.any (·.instanceId == 3) &&
    grouped.nav.relicCardHistory.length == 2 &&
    (grouped.nav.rngsFor 1).transformations == (s0.nav.rngsFor 1).transformations &&
    loner.maxHp == 85 && loner.currentHp == 75

/-- 6. `SAPPHIRE_SEED`: `EAT` heals 9 + upgrades 1 chosen card; `PLANT` enchants 1 chosen card with
    `Sown(1)` which grants +1 energy on first play in combat and then disables. -/
private def sapphireSeedTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 60 80 100
  let ev ← enterEvent s0 "SAPPHIRE_SEED"
  let eaten ← step ev (.chooseEventOption 0 (some [1]))
  let pE ← player eaten
  let planted ← step ev (.chooseEventOption 1 (some [1]))
  let pP ← player planted
  let some sownCard := pP.deck.find? (·.instanceId == 1) | throw "missing sown card"
  let enemy : Creature := { id := 200, modelId := ModelId.mkMonster "NIBBIT", side := .enemy, currentHp := 40, maxHp := 40 }
  let pc : Creature := { id := 101, modelId := silentCharacterId, playerId := some 1, side := .player, currentHp := 60, maxHp := 80 }
  let combatCard := { sownCard with instanceId := 10, isCanonical := false }
  let combatPlayer := { pP with
    combatState := some { energy := 3, piles := { hand := [combatCard] } } }
  let cs0 : CombatState :=
    { isInProgress := true, allies := [pc], enemies := [enemy], players := [combatPlayer] }
  let res := execPlayCardHeadless vanillaEffectEnv cs0 1 10 (some 200)
  let cs1 := res.combat
  let some pAfter := cs1.findPlayer 1 | throw "missing combat player"
  let some pcs := pAfter.combatState | throw "missing pcs"
  let some played := pcs.piles.discard.find? (·.instanceId == 10) | throw "missing discarded sown card"
  return eaten.currentHp == 69 &&
    pE.deck.any (fun c => c.instanceId == 1 && c.upgradeLevel == 1) &&
    sownCard.enchantment == some { modelId := ModelId.mkEnchantment "SOWN", amount := 1 } &&
    res.error.isNone && pcs.energy == 3 && -- 3 - 1 (Strike) + 1 (Sown) = 3
    played.enchantment.any (·.disabled)

/-- 7. `SUNKEN_STATUE`: `GRAB_SWORD` obtains `SWORD_OF_STONE`; `DIVE_INTO_WATER` awards exact
    `111 + rng.nextIntRange (-10) 11` gold BEFORE taking 7 unblockable damage. -/
private def sunkenStatueTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT"] [] 50 80 100
  let ev ← enterEvent s0 "SUNKEN_STATUE"
  let r0 := ActRoomSet.eventRng 43 false 0 "SUNKEN_STATUE"
  let (delta, _) := r0.nextIntRange (-10) 11
  let expGold := (111 + delta).toNat
  let grabbed ← step ev (.chooseEventOption 0)
  let pG ← player grabbed
  let dived ← step ev (.chooseEventOption 1)
  let sLow ← startRun ["STRIKE_SILENT"] [] 5 80 100
  let evLow ← enterEvent sLow "SUNKEN_STATUE"
  let diedAfterGold ← step evLow (.chooseEventOption 1)
  return pG.relics.any (fun r => r.modelId == ModelId.mkRelic "SWORD_OF_STONE" && r.counter == 0) &&
    dived.nav.runState.gold == 100 + expGold && dived.currentHp == 43 &&
    diedAfterGold.phase == .terminal .defeat &&
    diedAfterGold.nav.runState.gold == 100 + expGold

/-- 8. `TABLET_OF_TRUTH`: `SMASH` heals 20; 5-step `DECIPHER` chain (`3, 6, 12, 24, maxHp - 1`)
    upgrades 1 random card via advancing Event `Rng` on steps 1–4 and ALL remaining upgradable
    cards on step 5 (down to 1 MaxHp), plus `GIVE_UP` mid-chain. -/
private def tabletOfTruthChainTest : Except String Bool := do
  let s0 ← startRun (List.replicate 6 "STRIKE_SILENT") [] 50 80 100
  let ev ← enterEvent s0 "TABLET_OF_TRUTH"
  let smashed ← step ev (.chooseEventOption 1)
  let d1 ← step ev (.chooseEventOption 0)
  let d2 ← step d1 (.chooseEventOption 0)
  let gaveUp ← step d2 (.chooseEventOption 1)
  let d3 ← step d2 (.chooseEventOption 0)
  let d4 ← step d3 (.chooseEventOption 0)
  let d5 ← step d4 (.chooseEventOption 0)
  let p1 ← player d1
  let p4 ← player d4
  let p5 ← player d5
  return smashed.currentHp == 70 &&
    (match smashed.phase with | .event (.settled "TABLET_OF_TRUTH") => true | _ => false) &&
    d1.maxHp == 77 && p1.deck.countP (·.upgradeLevel == 1) == 1 &&
    (match gaveUp.phase with | .event (.settled "TABLET_OF_TRUTH") => true | _ => false) &&
    d2.maxHp == 71 && d3.maxHp == 59 && d4.maxHp == 35 &&
    p4.deck.countP (·.upgradeLevel == 1) == 4 &&
    d5.maxHp == 1 && d5.currentHp == 1 &&
    p5.deck.all (·.upgradeLevel == 1) &&
    (match d5.phase with | .event (.settled "TABLET_OF_TRUTH") => true | _ => false)

/-- 9. `TABLET_OF_TRUTH` fatal `LoseMaxHpOrKill` (`cost ≥ maxHp`): reduces MaxHp to 1 and kills
    without upgrading; with `LIZARD_TAIL` prevents death while still skipping the upgrade (`return;`). -/
private def tabletOfTruthFatalKillTest : Except String Bool := do
  -- MaxHp = 10: step 1 (-3 -> 7), step 2 (-6 -> 1), step 3 (12 ≥ 1 -> kill without upgrade).
  let s0 ← startRun (List.replicate 4 "STRIKE_SILENT") [] 10 10 100
  let ev ← enterEvent s0 "TABLET_OF_TRUTH"
  let d1 ← step ev (.chooseEventOption 0)
  let d2 ← step d1 (.chooseEventOption 0)
  let d3 ← step d2 (.chooseEventOption 0)
  let p3 ← player d3
  let sLiz ← startRun (List.replicate 4 "STRIKE_SILENT") ["LIZARD_TAIL"] 10 10 100
  let evLiz ← enterEvent sLiz "TABLET_OF_TRUTH"
  let l1 ← step evLiz (.chooseEventOption 0)
  let l2 ← step l1 (.chooseEventOption 0)
  let l3 ← step l2 (.chooseEventOption 0)
  let pL3 ← player l3
  return d3.phase == .terminal .defeat && d3.maxHp == 1 && d3.currentHp == 0 &&
    p3.deck.countP (·.upgradeLevel == 1) == 2 &&
    l3.currentHp == 1 && l3.maxHp == 1 &&
    pL3.deck.countP (·.upgradeLevel == 1) == 2 &&
    (match l3.phase with | .event (.active "TABLET_OF_TRUTH" "DECIPHER_3" _ _) => true | _ => false)

/-- 10. `UNREST_SITE`: exact 70% HP ratio gate (`71/100` blocked, `70/100` allowed);
    `REST` heals to full + `POOR_SLEEP` curse; `KILL` loses 8 MaxHp + pulls relic via Event `Rng`. -/
private def unrestSiteTest : Except String Bool := do
  let sHigh ← startRun ["STRIKE_SILENT"] [] 71 100 100
  let highBlocked := !(enterEvent sHigh "UNREST_SITE").isOk
  let s0 ← startRun ["STRIKE_SILENT"] [] 70 100 100
  let ev ← enterEvent s0 "UNREST_SITE"
  let rested ← step ev (.chooseEventOption 0)
  let pR ← player rested
  let killed ← step ev (.chooseEventOption 1)
  let pK ← player killed
  let r0 := ActRoomSet.eventRng 43 false 0 "UNREST_SITE"
  let (sample, _) := CardRarityOddsF32.nextFloat r0
  let (_, expRelic?) := sampleBag.pullFromFront (rarityOfRelicSample sample)
  let some expRelic := expRelic? | throw "empty bag"
  return highBlocked &&
    rested.currentHp == 100 && rested.maxHp == 100 &&
    pR.deck.any (·.modelId == ModelId.mkCard "POOR_SLEEP") &&
    killed.maxHp == 92 && killed.currentHp == 70 &&
    pK.relics.any (·.modelId == expRelic) &&
    (killed.nav.rngsFor 1).rewards == (s0.nav.rngsFor 1).rewards

/-- 11. `WELLSPRING`: `BOTTLE` offers 1 uniform potion from `Rewards` RNG (resuming settled event);
    `BATHE` removes 1 chosen card and adds `GUILTY` curse. -/
private def wellspringTest : Except String Bool := do
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 100
  let some pools := s0.standardRewardPools | throw "missing reward pools"
  let some rewRng := (s0.nav.rngsFor 1).rewards | throw "missing rewards rng"
  let (expPot?, _) := rewRng.nextItem pools.potions
  let some expPot := expPot? | throw "empty potion pool"
  let ev ← enterEvent s0 "WELLSPRING"
  let bottled ← step ev (.chooseEventOption 0)
  let skipped ← step bottled (.skipReward 0)
  let afterRewards ← step skipped .leaveRewards
  let bathed ← step ev (.chooseEventOption 1 (some [1]))
  let pB ← player bathed
  return bottled.phase == .rewards &&
    bottled.rewards == [.independent (.potion expPot.modelId)] &&
    (match afterRewards.phase with | .event (.settled "WELLSPRING") => true | _ => false) &&
    (bottled.nav.rngsFor 1).rewards != (s0.nav.rngsFor 1).rewards &&
    pB.deck.length == 2 && !pB.deck.any (·.instanceId == 1) &&
    pB.deck.any (·.modelId == ModelId.mkCard "GUILTY")

/-- 12. `WHISPERING_HOLLOW`: `gold ≥ 44` gate; `GOLD` deducts rolled `[26, 44]` gold and offers 2
    `PotionReward`s; `HUG` transforms 1 card via post-`CalculateVars` Event `Rng` then deals 9 damage. -/
private def whisperingHollowTest : Except String Bool := do
  let sPoor ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 43
  let poorBlocked := !(enterEvent sPoor "WHISPERING_HOLLOW").isOk
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 70 80 44
  let ev ← enterEvent s0 "WHISPERING_HOLLOW"
  let r0 := ActRoomSet.eventRng 43 false 0 "WHISPERING_HOLLOW"
  let (delta, r1) := r0.nextIntRange (-9) 10
  let cost := (35 + delta).toNat
  let p0 ← player s0
  let pool ← vanillaEffectEnv.transformationPool p0 p0.deck[0]!
  let (expTransform?, _) := r1.nextItem pool
  let some expTransform := expTransform? | throw "empty pool"
  let bought ← step ev (.chooseEventOption 0)
  let hugged ← step ev (.chooseEventOption 1 (some [1]))
  let pH ← player hugged
  return poorBlocked &&
    bought.phase == .rewards && bought.rewards.length == 2 &&
    bought.nav.runState.gold == 44 - cost &&
    hugged.currentHp == 61 &&
    pH.deck.any (·.modelId == ModelId.mkCard expTransform) &&
    !pH.deck.any (·.instanceId == 1)

/-- 13. `WOOD_CARVINGS`: removable-Basic gate; `BIRD`→fresh `PECK` & `TORUS`→fresh `TORIC_TOUGHNESS`
    (stripping upgrades); `SNAKE_LOCKED` when all cards reject `Slither`; `SNAKE` enchants `SLITHER`
    and randomizes cost via `combatEnergyCostsRng` when drawn in combat. -/
private def woodCarvingsTest : Except String Bool := do
  let sNoBasic ← startRun ["BACKFLIP", "PREPARED"]
  let noBasicBlocked := !(enterEvent sNoBasic "WOOD_CARVINGS").isOk
  -- Deck with an upgraded Basic Strike + X-cost Skewer (Slither rejects Skewer).
  let s0 ← startRun ["STRIKE_SILENT", "SKEWER"]
  let p0 ← player s0
  let upStrike ← vanillaUpgradeCard p0.deck[0]!
  let sUp := { s0 with nav.runState.players := [{ p0 with deck := [upStrike, p0.deck[1]!] }] }
  let ev ← enterEvent sUp "WOOD_CARVINGS"
  -- Bird auto-selects the sole removable Basic card and transforms to fresh un-upgraded PECK.
  let bird ← step ev (.chooseEventOption 0)
  let pBird ← player bird
  let torus ← step ev (.chooseEventOption 2)
  let pTorus ← player torus
  -- Snake auto-selects the sole Slither-eligible card (Strike, since Skewer costs X).
  let snake ← step ev (.chooseEventOption 1)
  let pSnake ← player snake
  let some slitherCard := pSnake.deck.find? (·.instanceId == 1) | throw "missing slither card"
  -- Verify SNAKE_LOCKED when the Basic card is already enchanted and the other card costs X.
  let sLocked := { sUp with nav.runState.players := [pSnake] }
  let evLocked ← enterEvent sLocked "WOOD_CARVINGS"
  let lockedErr := step evLocked (.chooseEventOption 1)
  -- Combat draw of Slither card randomizes cost via combatEnergyCostsRng (`Slither.cs:40–62`).
  let energyRng := Rng.ofSeed 99
  let (expectedCost, _) := energyRng.nextInt 4
  let pc : Creature := { id := 101, modelId := silentCharacterId, playerId := some 1, side := .player, currentHp := 70, maxHp := 80 }
  let enemy : Creature := { id := 200, modelId := ModelId.mkMonster "NIBBIT", side := .enemy, currentHp := 40, maxHp := 40 }
  let drawCard := { slitherCard with instanceId := 10, isCanonical := false }
  let cp := { pSnake with combatState := some { energy := 3, piles := { draw := [drawCard] } } }
  let cs0 : CombatState :=
    { isInProgress := true, allies := [pc], enemies := [enemy], players := [cp]
    , combatEnergyCostsRng := some energyRng }
  let (cs1, _) := drawCards cs0 (vanillaBehaviorRegistry cs0) 1 1 true
  let some drawn := (cs1.findPlayer 1).bind (·.combatState.bind (·.piles.hand.find? (·.instanceId == 10)))
    | throw "missing drawn slither card"
  return noBasicBlocked &&
    pBird.deck.any (fun c => c.modelId == ModelId.mkCard "PECK" && c.upgradeLevel == 0) &&
    pTorus.deck.any (fun c => c.modelId == ModelId.mkCard "TORIC_TOUGHNESS" && c.upgradeLevel == 0) &&
    slitherCard.enchantment == some { modelId := ModelId.mkEnchantment "SLITHER", amount := 1 } &&
    (match lockedErr with | .error msg => msg == "event option is locked: SNAKE_LOCKED" | _ => false) &&
    drawn.energyCost.getWithModifiers false CostModifiers.none == Int.ofNat expectedCost

/-- 14. Overgrowth 13/13 event catalog & `generateActRooms` + `enterNextActEvent` integration. -/
private def overgrowthEventRosterIntegrationTest : Except String Bool := do
  let (rooms0, _) := generateActRooms overgrowthActSpec {} (Rng.ofSeed 777)
  let all13InRooms := overgrowthEvents.all rooms0.events.contains
  let all13InRegistry := overgrowthEvents.all fun id => (vanillaEventRegistry id).isSome
  let s0 ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] [] 50 80 200
  let atEv ← step s0 (.enterPoint ⟨3, 1⟩ .event)
  let actRooms : ActRoomSet := { events := overgrowthEvents }
  let (entered, nextRooms) ← Expedition.enterNextActEvent vanillaEffectEnv atEv actRooms
  return all13InRooms && all13InRegistry &&
    vanillaEventEntries.length == 16 &&
    overgrowthEventEntries.length == 12 &&
    nextRooms.eventsVisited == 1 &&
    (match entered.phase with | .event (.active "AROMA_OF_CHAOS" "INITIAL" _ _) => true | _ => false)

def allEventOvergrowthWave5BTests : List (String × Bool) :=
  [ ("aroma_of_chaos_event_rng_transform_and_upgrade", aromaOfChaosTest.toOption == some true)
  , ("dense_vegetation_trudge_on_and_rest_mimic_heal_fight_four_wrigglers", denseVegetationTest.toOption == some true)
  , ("jungle_maze_adventure_float32_gold_rolls_and_bowler_hat_damage_order", jungleMazeAdventureTest.toOption == some true)
  , ("luminous_choir_gating_locked_tribute_remove_spore_mind_and_event_rng_relic", luminousChoirTest.toOption == some true)
  , ("morphic_grove_gating_lose_all_gold_transform_two_and_loner_max_hp", morphicGroveTest.toOption == some true)
  , ("sapphire_seed_eat_heal_upgrade_and_plant_sown_combat_energy", sapphireSeedTest.toOption == some true)
  , ("sunken_statue_grab_sword_of_stone_and_dive_gold_before_damage", sunkenStatueTest.toOption == some true)
  , ("tablet_of_truth_smash_and_five_step_decipher_to_all_upgrade", tabletOfTruthChainTest.toOption == some true)
  , ("tablet_of_truth_fatal_decipher_kill_skips_upgrade_and_respects_lizard_tail", tabletOfTruthFatalKillTest.toOption == some true)
  , ("unrest_site_hp_ratio_gate_full_heal_poor_sleep_and_kill_relic", unrestSiteTest.toOption == some true)
  , ("wellspring_bottle_uniform_potion_and_bathe_remove_add_guilty", wellspringTest.toOption == some true)
  , ("whispering_hollow_gold_gate_two_potions_and_hug_transform_damage", whisperingHollowTest.toOption == some true)
  , ("wood_carvings_basic_gate_bird_torus_and_slither_lock_plus_combat_draw", woodCarvingsTest.toOption == some true)
  , ("overgrowth_full_event_pool_and_act_room_set_integration", overgrowthEventRosterIntegrationTest.toOption == some true) ]

end Sts2Tests.EventOvergrowthWave5BTests
