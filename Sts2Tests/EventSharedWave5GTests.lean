import Sts2Model

namespace Sts2Tests.EventSharedWave5GTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Command Sts2Model.Combat Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def sampleBag : RelicGrabBag :=
  { common := ["ANCHOR", "BAG_OF_MARBLES", "LANTERN", "VAJRA"].map ModelId.mkRelic
  , uncommon := ["GREMLIN_HORN", "MERCURY_HOURGLASS", "BLUE_CANDLE"].map ModelId.mkRelic
  , rare := ["OLD_COIN", "WHITE_BEAST_STATUE", "CAPTAINS_WHEEL"].map ModelId.mkRelic }

private def baseMap : ActMap :=
  { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 3⟩, mapLength := 3
    points :=
      [ ⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩
      , ⟨⟨3, 1⟩, .unknown, [⟨3, 2⟩]⟩
      , ⟨⟨3, 2⟩, .monster, [⟨3, 3⟩]⟩
      , ⟨⟨3, 3⟩, .boss, []⟩ ] }

private def mkRelic (entry : String) (rarity : RelicRarity) : RelicInstance :=
  { modelId := ModelId.mkRelic entry, rarity }

private def startRun (ids : List String) (actIdx : Nat := 1) (hp : Nat := 60) (maxHp : Nat := 80)
    (gold : Nat := 250) (relics : List RelicInstance := [])
    (potions : List (Option PotionInstance) := [none, none, none])
    (floors : Nat := 18) (seed : UInt64 := 99) (wongoPoints : Nat := 0) :
    Except String Expedition := do
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player :=
    { playerId := 1, creatureId := 101, characterId := silentCharacterId, deck, relics, potions }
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
                    runState := { currentActIndex := actIdx, totalFloors := floors, ascensionLevel := 0
                                  players := [p], gold := gold, runSeed := seed
                                  wongoPoints
                                  rngSet := RunRngSet.fromNativeSeed seed } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def enterEvent (s : Expedition) (eventId : String) : Except String Expedition := do
  let r ← step s (.enterPoint ⟨3, 1⟩ .event)
  step r (.enterEvent eventId)

/-- 1. `CRYSTAL_SPHERE`: Act > 0 & `gold ≥ 100` gate; `UNCOVER_FUTURE` (rolled cost + 3 divinations);
    `PAYMENT_PLAN` (`DEBT` + 6 divinations); clearing a Curse item adds `DOUBT` immediately and clearing
    a Gold item produces rewards when divinations reach `0`. -/
private def crystalSphereTest : Except String Bool := do
  let sAct1 ← startRun ["STRIKE_SILENT"] 0 60 80 200
  let sPoor ← startRun ["STRIKE_SILENT"] 1 60 80 99
  let gatesOk := !(enterEvent sAct1 "CRYSTAL_SPHERE").isOk && !(enterEvent sPoor "CRYSTAL_SPHERE").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80 200
  let ev ← enterEvent s0 "CRYSTAL_SPHERE"
  let r0 := ActRoomSet.eventRng 99 false 0 "CRYSTAL_SPHERE"
  let expCost := 50 + (r0.nextIntRange 1 50).1.toNat
  -- Option 0: UNCOVER_FUTURE (3 divinations)
  let g0 ← step ev (.chooseEventOption 0)
  let (goldOk, game0) ← match g0.phase with
    | .crystalSphere game "CRYSTAL_SPHERE" => pure (g0.nav.runState.gold == 200 - expCost && game.divinationCount == 3 && game.placedAllItems, game)
    | _ => throw "expected crystalSphere phase"
  -- Find the placed Curse (2×2) and a small Gold (1×1) to test exact clearing + rewards!
  let some curseItem := game0.items.find? (·.kind == .curse) | throw "missing curse item"
  let some goldItem := game0.items.find? (·.kind == .gold false) | throw "missing small gold item"
  -- Big tool centered on (curseItem.posX, curseItem.posY) clears all 4 cells of the 2×2 curse in 1 click!
  let g1 ← step g0 (.crystalSphereClick curseItem.posX curseItem.posY)
  let doubtAdded := (← player g1).deck.any (·.modelId == ModelId.mkCard "DOUBT")
  -- Switch to small tool and click the 1×1 gold item, then click (5, 5) to finish 3rd divination.
  let g1s ← step g1 (.crystalSphereSetTool .small)
  let g2 ← step g1s (.crystalSphereClick goldItem.posX goldItem.posY)
  let g3 ← step g2 (.crystalSphereClick 5 5)
  let finishedRewardsOk := g3.phase == .rewards && !g3.rewards.isEmpty &&
    g3.rewards.any fun r => match r with | .independent (.gold 10) _ => true | _ => false
  -- Option 1: PAYMENT_PLAN adds DEBT + 6 divinations
  let pp ← step ev (.chooseEventOption 1)
  let ppOk := (← player pp).deck.any (·.modelId == ModelId.mkCard "DEBT") &&
    (match pp.phase with | .crystalSphere game "CRYSTAL_SPHERE" => game.divinationCount == 6 | _ => false)
  return gatesOk && goldOk && doubtAdded && finishedRewardsOk && ppOk

/-- 2. `FAKE_MERCHANT` shopping: `actIdx ≥ 1` & (`gold ≥ 100` or `FOUL_POTION`) gate;
    shuffles 6 of 9 fake relics, allows repeatable `BUY_<i>` (`50g`), then `LEAVE`. -/
private def fakeMerchantShopTest : Except String Bool := do
  let sAct1 ← startRun ["STRIKE_SILENT"] 0 60 80 200
  let sPoor ← startRun ["STRIKE_SILENT"] 1 60 80 50
  let gatesOk := !(enterEvent sAct1 "FAKE_MERCHANT").isOk && !(enterEvent sPoor "FAKE_MERCHANT").isOk
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80 120
  let ev ← enterEvent s0 "FAKE_MERCHANT"
  let afterBuy1 ← step ev (.chooseEventOption 0)
  let afterBuy2 ← step afterBuy1 (.chooseEventOption 0)
  let p2 ← player afterBuy2
  -- Now gold = 20 < 50: remaining buy options are locked; LEAVE is at index 4 (4 remaining slots).
  let buy3Locked := !(step afterBuy2 (.chooseEventOption 0)).isOk
  let left ← step afterBuy2 (.chooseEventOption 4)
  return gatesOk && afterBuy2.nav.runState.gold == 20 && p2.relics.length == 2 &&
    buy3Locked && left.phase == .event (.settled "FAKE_MERCHANT")

/-- 3. `FAKE_MERCHANT` Foul Potion combat: throwing `FOUL_POTION` discards it, launches
    `FAKE_MERCHANT_MONSTER` (`165` HP, slot `"merchant"`), and victory grants `300` gold +
    `FAKE_MERCHANTS_RUG` + all remaining stocked fake relics. -/
private def fakeMerchantCombatTest : Except String Bool := do
  let s0 ← startRun (List.replicate 5 "STRIKE_SILENT") 1 60 80 50 [] [some ⟨ModelId.mkPotion "FOUL_POTION"⟩, none, none]
  let ev ← enterEvent s0 "FAKE_MERCHANT"
  -- 6 buy slots (indices 0..5), LEAVE (index 6), THROW_FOUL_POTION (index 7).
  let inCombat ← step ev (.chooseEventOption 7)
  let some cs := inCombat.combat | throw "missing fake merchant combat"
  let some m := cs.enemies.head? | throw "missing fake merchant monster"
  let mStats := m.modelId == ModelId.mkMonster "FAKE_MERCHANT_MONSTER" && m.maxHp == 165 &&
    m.monster.map (·.slotName) == some "merchant" &&
    (← player inCombat).potions.all Option.isNone
  let weak := { inCombat with combat := some (cs.updateCreature m.id fun c => { c with currentHp := 1 }) }
  let some strike := ((weak.combat.bind (·.findPlayer 1)).bind (·.combatState)).bind
    (·.piles.hand.find? (·.modelId.entry == "STRIKE_SILENT")) | throw "missing strike"
  let won ← step weak (.combatInput (.playCard strike.instanceId (some m.id)))
  let has300Gold := won.rewards.any fun r => match r with | .independent (.gold 300) _ => true | _ => false
  let hasRug := won.rewards.any fun r => match r with | .independent (.relic mid) _ => mid == ModelId.mkRelic "FAKE_MERCHANTS_RUG" | _ => false
  let relicRewardsCount := won.rewards.countP fun r => match r with | .independent (.relic _) _ => true | _ => false
  return mStats && won.phase == .rewards && has300Gold && hasRug && relicRewardsCount == 7

/-- 4. `RANWID_THE_ELDER`: `locksPotions := true`, tradable relic / gold / potion gates,
    and all 3 trade options (`POTION`, `GOLD`, `RELIC`). -/
private def ranwidTheElderTest : Except String Bool := do
  let nonTradable := [mkRelic "RING_OF_THE_SNAKE" .starter, mkRelic "MANGO" .rare]
  let sNoTrad ← startRun ["STRIKE_SILENT"] 1 60 80 150 nonTradable [some ⟨ModelId.mkPotion "FIRE_POTION"⟩, none]
  let gateBlocked := !(enterEvent sNoTrad "RANWID_THE_ELDER").isOk
  let relics := [mkRelic "RING_OF_THE_SNAKE" .starter, mkRelic "PEN_NIB" .common]
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80 150 relics [some ⟨ModelId.mkPotion "FIRE_POTION"⟩, none]
  let ev ← enterEvent s0 "RANWID_THE_ELDER"
  -- Potion lock prevents discarding potions while event is active.
  let discardLocked := !(step ev (.discardPotion 0)).isOk
  let optPot ← step ev (.chooseEventOption 0)
  let optGold ← step ev (.chooseEventOption 1)
  let optRelic ← step ev (.chooseEventOption 2)
  let pPot ← player optPot
  let pGold ← player optGold
  let pRel ← player optRelic
  return gateBlocked && discardLocked &&
    pPot.potions.all Option.isNone && pPot.relics.length == 3 &&
    optGold.nav.runState.gold == 50 && pGold.relics.length == 3 &&
    !pRel.relics.any (·.modelId == ModelId.mkRelic "PEN_NIB") && pRel.relics.length == 3

/-- 5. `RELIC_TRADER`: Act > 0 & ≥ 5 tradable relics gate (excludes starter/uponPickup/event relics);
    trades 1 of 3 `StableShuffle`d owned relics for 1 of 3 pre-pulled front relics. -/
private def relicTraderTest : Except String Bool := do
  let fourTrad := [mkRelic "PEN_NIB" .common, mkRelic "AKABEKO" .common, mkRelic "ORICHALCUM" .common,
                   mkRelic "KUNAI" .uncommon, mkRelic "MANGO" .rare, mkRelic "RING_OF_THE_SNAKE" .starter]
  let sFew ← startRun ["STRIKE_SILENT"] 1 60 80 100 fourTrad
  let fewBlocked := !(enterEvent sFew "RELIC_TRADER").isOk
  let fiveTrad := mkRelic "SHURIKEN" .uncommon :: fourTrad
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80 100 fiveTrad
  let ev ← enterEvent s0 "RELIC_TRADER"
  let (new0, ownedIdx0) ← match ev.phase with
    | .event (.active "RELIC_TRADER" "INITIAL" _ vars) =>
        pure ((vars.getStr? "newRelic0").getD "", vars.getNatD "ownedIdx0" 99)
    | _ => throw "expected active RELIC_TRADER"
  let traded ← step ev (.chooseEventOption 0)
  let pT ← player traded
  let removedMid := fiveTrad[ownedIdx0]!.modelId
  return fewBlocked && ownedIdx0 < fiveTrad.length &&
    pT.relics.length == fiveTrad.length &&
    !pT.relics.any (·.modelId == removedMid) &&
    pT.relics.any (·.modelId == ModelId.mkRelic new0)

/-- 6. `SLIPPERY_BRIDGE`: `totalFloors > 6` gate; initial non-Basic preference; `HOLD_ON` deals escalating
    `3, 4` damage and rotates card; `OVERCOME` removes the currently offered card instance. -/
private def slipperyBridgeTest : Except String Bool := do
  let sEarly ← startRun ["STRIKE_SILENT", "BACKSTAB"] 0 60 80 100 [] [none] 5
  let earlyBlocked := !(enterEvent sEarly "SLIPPERY_BRIDGE").isOk
  let s0 ← startRun ["STRIKE_SILENT", "BACKSTAB", "DEADLY_POISON"] 0 60 80 100 [] [none] 7
  let ev ← enterEvent s0 "SLIPPERY_BRIDGE"
  let cid0 ← match ev.phase with
    | .event (.active "SLIPPERY_BRIDGE" "INITIAL" _ vars) => pure (vars.getNatD "cardId" 0)
    | _ => throw "expected INITIAL"
  -- Initial pick must prefer non-Basic (instance 2 or 3, never Basic STRIKE_SILENT id 1).
  let initialNonBasic := cid0 == 2 || cid0 == 3
  let h1 ← step ev (.chooseEventOption 1)
  let cid1 ← match h1.phase with
    | .event (.active "SLIPPERY_BRIDGE" "HOLD_ON" _ vars) => pure (vars.getNatD "cardId" 0)
    | _ => throw "expected HOLD_ON"
  let h2 ← step h1 (.chooseEventOption 1)
  let done ← step h1 (.chooseEventOption 0)
  let pDone ← player done
  return earlyBlocked && initialNonBasic &&
    h1.currentHp == 57 && cid1 != cid0 &&
    h2.currentHp == 53 &&
    pDone.deck.length == 2 && !pDone.deck.any (·.instanceId == cid1)

/-- 7. `STONE_OF_ALL_TIME`: Act 2 & potion gate + `locksPotions`; `LIFT` discards potion + gains 10 max HP;
    `PUSH` deals 6 dmg + enchants `VIGOROUS(8)`. -/
private def stoneOfAllTimeTest : Except String Bool := do
  let sNoPot ← startRun ["STRIKE_SILENT"] 1 60 80 100 [] [none, none]
  let noPotBlocked := !(enterEvent sNoPot "STONE_OF_ALL_TIME").isOk
  let s0 ← startRun ["STRIKE_SILENT", "STRIKE_SILENT"] 1 60 80 100 [] [some ⟨ModelId.mkPotion "FIRE_POTION"⟩, none]
  let ev ← enterEvent s0 "STONE_OF_ALL_TIME"
  let lockOk := !(step ev (.discardPotion 0)).isOk
  let lift ← step ev (.chooseEventOption 0)
  let push ← step ev (.chooseEventOption 1 (some [1]))
  let pL ← player lift
  let pP ← player push
  return noPotBlocked && lockOk &&
    lift.maxHp == 90 && pL.potions.all Option.isNone &&
    push.currentHp == 54 &&
    pP.deck.any (fun c => c.instanceId == 1 && c.enchantment == some { modelId := ModelId.mkEnchantment "VIGOROUS", amount := 8 })

/-- 8. `THE_FUTURE_OF_POTIONS`: ≥ 2 potions gate + `locksPotions`; discards chosen potion and offers
    upgraded uniform filtered class card reward (`Event/Rare → Rare`, `Common → Common`). -/
private def theFutureOfPotionsTest : Except String Bool := do
  let sOne ← startRun ["STRIKE_SILENT"] 1 60 80 100 [] [some ⟨ModelId.mkPotion "FIRE_POTION"⟩, none]
  let oneBlocked := !(enterEvent sOne "THE_FUTURE_OF_POTIONS").isOk
  let pots := [some ⟨ModelId.mkPotion "FOUL_POTION"⟩, some ⟨ModelId.mkPotion "FIRE_POTION"⟩, none]
  let s0 ← startRun ["STRIKE_SILENT"] 1 60 80 100 [] pots
  let ev ← enterEvent s0 "THE_FUTURE_OF_POTIONS"
  let lockOk := !(step ev (.discardPotion 0)).isOk
  -- Slot 0 is FOUL_POTION (Event → Rare upgraded cards).
  let trade0 ← step ev (.chooseEventOption 0)
  let p0 ← player trade0
  let rareUpgradedOk := trade0.phase == .rewards && trade0.rewards.length == 1 &&
    (match trade0.rewards.head? with
     | some (.independent (.cards cs _ _) _) =>
         !cs.isEmpty && cs.all (fun c => c.rarity == .rare && c.upgradeLevel == 1)
     | some (.rerollable (.cards cs _ _) _ _) =>
         !cs.isEmpty && cs.all (fun c => c.rarity == .rare && c.upgradeLevel == 1)
     | _ => false)
  return oneBlocked && lockOk && p0.potions[0]! == none && p0.potions[1]!.isSome && rareUpgradedOk

/-- 9. `WELCOME_TO_WONGOS`: Act 2 & `gold ≥ 100` gate; `featuredRelic` skips `IsAllowedInShops=false` (`OLD_COIN`);
    `BARGAIN_BIN` (+32 pts, badge at ≥ 2000), `FEATURED_ITEM` (+16), `MYSTERY_BOX` (+8, ticket), `LEAVE` (downgrade 1). -/
private def welcomeToWongosTest : Except String Bool := do
  let sPoor ← startRun ["STRIKE_SILENT"] 1 60 80 99
  let poorBlocked := !(enterEvent sPoor "WELCOME_TO_WONGOS").isOk
  let sRaw ← startRun ["STRIKE_SILENT", "DEFEND_SILENT"] 1 60 80 350 [] [none] 18 99 1980
  let pRaw ← player sRaw
  let upStrike ← vanillaUpgradeCard pRaw.deck[0]!
  let s0 := { sRaw with nav.runState.players := [{ pRaw with deck := [upStrike, pRaw.deck[1]!] }] }
  let ev ← enterEvent s0 "WELCOME_TO_WONGOS"
  let featured ← match ev.phase with
    | .event (.active "WELCOME_TO_WONGOS" "INITIAL" _ vars) => pure ((vars.getStr? "featuredRelic").getD "")
    | _ => throw "expected WELCOME_TO_WONGOS"
  -- `sampleBag.rare` starts with `OLD_COIN` (`IsAllowedInShops = false`), so `featured` must skip it to `WHITE_BEAST_STATUE`!
  let skippedDisallowed := featured == "WHITE_BEAST_STATUE"
  -- `wongoPoints = 1980 + 32 = 2012 ≥ 2000` → awards `WONGO_CUSTOMER_APPRECIATION_BADGE`!
  let bargain ← step ev (.chooseEventOption 0)
  let pB ← player bargain
  let feat ← step ev (.chooseEventOption 1)
  let pF ← player feat
  let myst ← step ev (.chooseEventOption 2)
  let pM ← player myst
  let leave ← step ev (.chooseEventOption 3)
  let pL ← player leave
  return poorBlocked && skippedDisallowed &&
    bargain.nav.runState.gold == 250 && bargain.nav.runState.wongoPoints == 2012 &&
    pB.relics.any (·.modelId == ModelId.mkRelic "WONGO_CUSTOMER_APPRECIATION_BADGE") &&
    feat.nav.runState.gold == 150 && pF.relics.any (·.modelId == ModelId.mkRelic "WHITE_BEAST_STATUE") &&
    myst.nav.runState.gold == 50 && pM.relics.any (·.modelId == ModelId.mkRelic "WONGOS_MYSTERY_TICKET") &&
    pL.deck.all (·.upgradeLevel == 0)

/-- 10. `FAKE_MERCHANT_MONSTER` AI blueprint well-formedness & Enrage 3-turn cooldown verification. -/
private def fakeMerchantMonsterAiTest : Bool :=
  (lookupVanillaMonster (ModelId.mkMonster "FAKE_MERCHANT_MONSTER")).isSome &&
  match allMonsterDefs.find? (·.id == "FAKE_MERCHANT_MONSTER") with
  | some defn =>
      defn.initialStateId == "SWIPE_MOVE" &&
      defn.moves.length == 4 &&
      (defn.nodes.find? (·.id == "RAND_MOVE")).any fun n =>
        n.dynamicBranches.any fun b => b.target.stateId == "ENRAGE_MOVE" && b.target.cooldown == 3
  | none => false

/-- 11. Wave 5 COMPLETE: ALL 5 vanilla event pools (`Overgrowth 13/13`, `Underdocks 12/12`,
    `Hive 10/10`, `Glory 9/9`, `Shared 19/19` — `62/62` unique non-Ancient events = 100%) in `vanillaEventRegistry`. -/
private def wave5Complete62EventsTest : Bool :=
  let allPools :=
    overgrowthEvents ++ underdocksActSpec.actEvents ++ hiveActSpec.actEvents ++
      gloryActSpec.actEvents ++ allSharedEvents
  vanillaEventEntries.length == 62 &&
    allSharedEvents.length == 19 &&
    allPools.all (fun id => (vanillaEventRegistry id).isSome) &&
    allMonsterDefs.length == 114

def allEventSharedWave5GTests : List (String × Bool) :=
  [ ("shared_crystal_sphere_minigame_curse_rewards_and_payment_plan", crystalSphereTest.toOption == some true)
  , ("shared_fake_merchant_shop_gates_repeatable_buy_and_leave", fakeMerchantShopTest.toOption == some true)
  , ("shared_fake_merchant_foul_potion_combat_300g_rug_and_stocked_relics", fakeMerchantCombatTest.toOption == some true)
  , ("shared_ranwid_the_elder_potion_lock_tradable_gate_and_trades", ranwidTheElderTest.toOption == some true)
  , ("shared_relic_trader_five_tradable_gate_and_three_slot_trade", relicTraderTest.toOption == some true)
  , ("shared_slippery_bridge_floor_gate_escalating_hold_on_and_overcome", slipperyBridgeTest.toOption == some true)
  , ("shared_stone_of_all_time_potion_lock_lift_and_push_vigorous", stoneOfAllTimeTest.toOption == some true)
  , ("shared_the_future_of_potions_lock_and_upgraded_filtered_reward", theFutureOfPotionsTest.toOption == some true)
  , ("shared_welcome_to_wongos_shop_filter_badge_and_leave_downgrade", welcomeToWongosTest.toOption == some true)
  , ("shared_fake_merchant_monster_blueprint_and_enrage_cooldown", fakeMerchantMonsterAiTest)
  , ("wave5_complete_all_62_vanilla_act_and_shared_events_100pct", wave5Complete62EventsTest) ]

end Sts2Tests.EventSharedWave5GTests
