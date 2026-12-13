import Sts2Model

namespace Sts2Tests.EventRelicWave4B8Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Replay

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def ids := List.map ModelId.mkRelic
private def bag : RelicGrabBag :=
  { rare := ids ["MOLTEN_EGG", "TOXIC_EGG", "MANGO", "GIRYA", "SHOVEL"] }
private def pool : StandardCombatRewardPools :=
  let group := fun (rarity : CardRarity) (names : List String) =>
    names.map fun name => RewardCardCandidate.mk (ModelId.mkCard name) rarity none
  { cards := group .common ["ANGER", "BODY_SLAM", "HEADBUTT", "POMMEL_STRIKE"] ++
      group .uncommon ["INFLAME", "BATTLE_TRANCE", "FLAME_BARRIER", "RUPTURE"] ++
      group .rare ["BARRICADE", "DEMON_FORM", "IMPERVIOUS", "BLUDGEON"]
    potions := [⟨ModelId.mkPotion "FIRE_POTION", .common⟩, ⟨ModelId.mkPotion "CUNNING_POTION", .uncommon⟩,
                ⟨ModelId.mkPotion "BEETLE_JUICE", .rare⟩] }
private def base (act : Nat) (items : List String := []) : Except String Expedition := do
  let some strike := instantiateCard "STRIKE_IRONCLAD" 1 1 | throw "missing strike"
  let relics ← (ids items).mapM fun id => do
    let b := vanillaRunRelicRegistry id
    let some rarity := b.rarity | throw "unknown relic"
    return ({ modelId := id, rarity, counter := b.initialCounter } : RelicInstance)
  let p : Player := { playerId := 1, characterId := ironcladCharacterId, creatureId := 101, deck := [strike], relics }
  let route : ActMap :=
    { startPoint := ⟨3,0⟩, bossPoint := ⟨3,17⟩
      points := (List.range 17).map fun i => ⟨⟨3,i⟩, if i == 0 then .ancient else .monster, [⟨3,i+1⟩]⟩ }
  return { currentHp := 50, maxHp := 80, actCount := 3, standardRewardPools := some pool, personalRelicBag := some bag
           nav := { actMap := route, currentCoord := route.startPoint, grabBag := bag
                    playerRngs := [(1, { rewards := some (Rng.ofSeed 67), nonCombatGeneration := some (Rng.ofSeed 111) })]
                    runState := { currentActIndex := act, players := [p], runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def openFight (s : Expedition) : Except String Expedition := do
  let room ← step s (.enterPoint ⟨3,s.nav.currentCoord.row + 1⟩ .monster)
  step room (.startEncounter {
    id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩
    enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 1, maxHp := 1 }] })

private def win (s : Expedition) : Except String Expedition := do
  let fight ← openFight s
  let some pcs := (fight.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing hand"
  let some attack := pcs.piles.hand.head? | throw "empty hand"
  step fight (.combatInput (.playCard attack.instanceId (some 2)))

private def neow (s : Expedition) (curse : String) : Except String Expedition :=
  s.enterResolvedAncient "NEOW" (ids ["GOLDEN_PEARL", "POMANDER", curse])

private def capsule : Except String Bool := do
  let v ← neow (← base 0 ["BING_BONG"]) "LARGE_CAPSULE"
  let got ← step v (.chooseAncientRelic 2)
  let p ← player got
  return p.relics.map (·.modelId) == ids ["BING_BONG", "LARGE_CAPSULE", "MOLTEN_EGG", "TOXIC_EGG"] &&
    (p.deck.drop 1).map (·.modelId.entry) == ["STRIKE_IRONCLAD", "STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "DEFEND_IRONCLAD"] &&
    (p.deck.drop 1).all (·.upgradeLevel == 1) && p.deck.map (·.instanceId) == 1 :: (List.range 4).map (v.nextInstanceId + ·) &&
    got.phase == .ancient .settled && got.rewards.isEmpty && got.personalRelicBag == some got.nav.grabBag &&
    got.nav.grabBag.rare == bag.rare.drop 2 && (got.nav.rngsFor 1).rewards.any (·.counter == 2)

private def combatDrop : Except String Bool := do
  let start ← base 0
  let drops : RelicGrabBag := { rare := ids ["BELLOWS", "MOLTEN_EGG"] }
  let v ← neow { start with personalRelicBag := some drops, nav.grabBag := drops } "LARGE_CAPSULE"
  let ready ← step (← step v (.chooseAncientRelic 2)) .leaveRoom
  let battle ← openFight ready
  let some pcs := (battle.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "no first turn"
  let some strike := pcs.piles.hand.find? (·.modelId.entry == "STRIKE_IRONCLAD") | throw "missing attack"
  let won ← step battle (.combatInput (.playCard strike.instanceId (some 2)))
  let some (.independent (.cards cards ..) .pending) := won.rewards.getLast? | throw "missing card offer"
  return (← player ready).deck.map (·.upgradeLevel) == [0,1,0] &&
    pcs.piles.hand.length == 3 && pcs.piles.hand.all (·.upgradeLevel == 1) &&
    cards.any (·.cardType == .attack) && cards.all (fun c => c.cardType != .attack || c.upgradeLevel == 1)

private def capsuleSources : Except String Bool := do
  let v ← neow (← base 0) "LARGE_CAPSULE"
  let take := fun (s : Expedition) => step s (.chooseAncientRelic 2)
  let empty ← take { v with personalRelicBag := some {}, nav.grabBag := {} }
  let bad : RelicGrabBag := { rare := ids ["MANGO", "UNKNOWN_RELIC"] }
  return !(take { v with nav.playerRngs := [] }).isOk && !(take { v with personalRelicBag := some bad }).isOk &&
    (← player empty).relics.map (·.modelId) == ids ["LARGE_CAPSULE", "CIRCLET", "CIRCLET"] &&
    (empty.nav.rngsFor 1).rewards.any (·.counter == 2)

-- Seed 111 draws Hefty Tablet and Small Capsule in native Neow option order.
private def bones : Except String Bool := do
  let v ← neow (← base 0) "NEOWS_BONES"
  let outer ← step v (.chooseAncientRelic 2)
  let nested ← step outer (.claimRelic 1)
  let resumed ← step (← step nested (.claimRelic 0)) .leaveRewards
  let picking ← step resumed (.claimRelic 0)
  let after ← step picking (.chooseRelicCard none)
  let done ← step after .leaveRewards
  return !(step { v with nav.playerRngs := [] } (.chooseAncientRelic 2)).isOk &&
    !(step outer (.skipReward 0)).isOk && !(step outer .leaveRewards).isOk &&
    (step nested (.skipReward 0)).isOk && !(step resumed (.skipReward 0)).isOk &&
    !(step resumed (.claimRelic 1)).isOk && !(step picking .leaveRewards).isOk &&
    (← player after).deck.map (·.modelId.entry) == ["STRIKE_IRONCLAD", "INJURY"] &&
    (← player done).deck.map (·.modelId.entry) == ["STRIKE_IRONCLAD", "INJURY", "WRITHE"] &&
    (← player done).relics.map (·.modelId) == ids ["NEOWS_BONES", "SMALL_CAPSULE", "MOLTEN_EGG", "HEFTY_TABLET"] &&
    done.phase == .ancient .settled && done.suspendedRewards.isEmpty && done.requiredRewardCurse.isNone &&
    (done.nav.rngsFor 1).nonCombatGeneration.any (·.counter == 2) && (done.nav.rngsFor 1).rewards.any (·.counter == 4)

private def toyBox : Except String Expedition := do
  let start ← base 1
  let v ← start.enterResolvedAncient "TEZCATARA" (ids ["VERY_HOT_COCOA", "STORYBOOK", "TOY_BOX"])
  step v (.chooseAncientRelic 2)

private def wax : Except String Bool := do
  let offered ← toyBox
  let order := [2,0,4,1,3]
  let all ← order.foldlM (fun s i => step s (.claimRelic i)) offered
  let picked := (← player all).relics.drop 1
  unless offered.rewards == bag.rare.map (fun id => .independent (.waxRelic id)) &&
      offered.nav.grabBag.rare.isEmpty && offered.personalRelicBag == some offered.nav.grabBag &&
      (offered.nav.rngsFor 1).rewards.any (·.counter == 5) && picked.all (·.isWax) &&
      picked.map (·.modelId) == order.filterMap (bag.rare[·]?) do return false
  let ready ← step (← step all .leaveRewards) .leaveRoom
  let mut cur := { ready with standardRewardPools := none }
  for i in [1:17] do
    cur ← step (← win cur) .leaveRewards
    let box :: rest := (← player cur).relics | throw "missing Toy Box"
    unless box.internalData.getNatD InternalKey.waxCombats == min i 15 &&
        box.counter == Int.ofNat (min i 15 % 3) && rest.map (·.modelId) == picked.map (·.modelId) &&
        rest.map (·.isMelted) == (List.range 5).map (fun k => decide (k < i / 3)) do return false
  return cur.maxHp == 94 && cur.nav.playerRngs == offered.nav.playerRngs

private def skipWax : Except String Bool := do
  let got ← step (← toyBox) (.claimRelic 0)
  let all ← [1,2,3,4].foldlM (fun s i => step s (.skipReward i)) got
  let ready ← step (← step all .leaveRewards) .leaveRoom
  let mut cur := { ready with standardRewardPools := none }
  for _ in [:6] do cur ← step (← win cur) .leaveRewards
  let [box, egg] := (← player cur).relics | throw "wrong inventory"
  let owner ← player cur
  let some strike := instantiateCard "STRIKE_IRONCLAD" 1 0 | throw "missing card"
  let added ← addNewCardToDeck vanillaRunRelicRegistry lookupCardUpgrade owner strike cur.nextInstanceId
  return egg.isWax && egg.isMelted && box.internalData.getNatD InternalKey.waxCombats == 6 &&
    added.deck.getLast?.any (·.upgradeLevel == 0) && cur.nav.grabBag.rare.isEmpty

private def orobas (s : Expedition) : Except String Expedition :=
  s.enterResolvedAncient "OROBAS" (ids ["GLASS_EYE", "DRIFTWOOD"] ++ [orobasLockedOption])

private def driftwood : Except String Bool := do
  let v ← orobas (← base 1 ["LASTING_CANDY", "PRAYER_WHEEL"])
  let won ← win (← step (← step v (.chooseAncientRelic 1)) .leaveRoom)
  let i := won.rewards.length - 2
  let some (.rerollable (.rolledCards original) (.encounter .regularEncounter true) 3) := won.rewards[i]?
    | throw "missing standard drop"
  let some (.rerollable (.rolledCards extra) (.encounter .regularEncounter false) 3) := won.rewards[i+1]?
    | throw "missing wheel reward"
  let some rng := (won.nav.rngsFor 1).rewards | throw "missing rewards"
  let (first, odds, _) ← rollStandardCombatCards lookupCardUpgrade pool.cards 1 .regularEncounter won.nav.rarityOdds rng
  let rerolled ← step won (.rerollCardReward i)
  let some (.independent (.rolledCards result) .pending) := rerolled.rewards[i]? | throw "missing reroll"
  let both ← step rerolled (.rerollCardReward (i+1))
  let some (.independent (.rolledCards wheel) .pending) := both.rewards[i+1]? | throw "lost extra offer"
  let picked ← step both (.chooseCard i 3)
  let history := (original ++ extra).map fun c =>
    RunHistoryEntryEx.cardChoice 1 won.nav.runState.totalFloors 1 c.modelId false
  return !(step { won with nav.playerRngs := [] } (.rerollCardReward i)).isOk &&
    !(step rerolled (.rerollCardReward i)).isOk && !(step picked (.rerollCardReward i)).isOk &&
    original.length == 3 && result.take 3 == first && result.length == 4 && wheel.length == 3 &&
    rerolled.nav.rarityOdds.currentValue == odds.currentValue && both.nav.relicCardHistory == history &&
    (both.nav.rngsFor 1).rewards.any (·.counter == rng.counter + 21) &&
    (← player picked).deck.getLast?.any (fun c => result[3]?.any (·.modelId == c.modelId) && c.cardType == .power)

private def uniform : Except String Bool := do
  let v ← orobas (← base 1 ["DRIFTWOOD"])
  let offered ← step v (.chooseAncientRelic 0)
  let rerolled ← step offered (.rerollCardReward 4)
  let some (.independent (.rolledCards cards) .pending) := rerolled.rewards.getLast? | throw "missing rare reward"
  let skipped ← step rerolled (.skipReward 2)
  return cards.length == 3 && cards.all (fun c => c.candidate.rarity == .rare && !c.upgraded) &&
    (cards.map (·.modelId)).eraseDups.length == 3 && rerolled.rewards.take 4 == offered.rewards.take 4 &&
    (rerolled.nav.rngsFor 1).rewards.any (·.counter == 18) && rerolled.nav.relicCardHistory.length == 3 &&
    !(step skipped (.rerollCardReward 2)).isOk && !(step skipped (.rerollCardReward 4)).isOk

private def traceState : Except String Bool := do
  let some quest := instantiateCard "DOWSING" 1 31 | throw "no quest"
  let card := { quest with internalData := quest.internalData.setNatNonZero InternalKey.questRoomsEntered 3 }
  let wire : WireCard ← Lean.fromJson? (Lean.toJson (encodeCard card))
  let decoded ← decodeCard wire
  let some scythe := instantiateCard "THE_SCYTHE" 1 32 | throw "no scythe"
  let tooth : RelicInstance := { modelId := ModelId.mkRelic "PAELS_TOOTH", rarity := .ancient,
                                 counter := 1, storedCards := [{ scythe with baseDamage := Dec.ofNat 23 }] }
  let box : RelicInstance := { modelId := ModelId.mkRelic "TOY_BOX", rarity := .ancient, counter := 1,
                               internalData := InternalData.empty.setNatNonZero InternalKey.waxCombats 4 }
  let wax : RelicInstance := { modelId := ModelId.mkRelic "MANGO", rarity := .rare, isWax := true, isMelted := true }
  let wireRelics : List WireRelic ← Lean.fromJson? (Lean.toJson ([tooth, box, wax].map encodeRelic))
  let restored ← wireRelics.mapM decodeRelic
  return decoded == card && restored == [tooth, box, wax]

def allEventRelicWave4B8Tests : List (String × Bool) :=
  [ ("large_capsule_pulls_then_per_card_upgrade_and_clone", capsule.toOption == some true)
  , ("large_capsule_combat_drop_runs_next_battle_and_egg_reward", combatDrop.toOption == some true)
  , ("large_capsule_missing_rng_unknown_drop_and_circlet", capsuleSources.toOption == some true)
  , ("neows_bones_nested_reward_required_parent_and_delayed_curse", bones.toOption == some true)
  , ("toy_box_melts_in_claim_order_and_stops_after_fifteen", wax.toOption == some true)
  , ("toy_box_skips_and_melted_egg_stops_upgrading", skipWax.toOption == some true)
  , ("driftwood_combat_reroll_candy_and_prayer_wheel_sources", driftwood.toOption == some true)
  , ("driftwood_glass_eye_no_upgrade_draw_or_repeat", uniform.toOption == some true)
  , ("quest_wax_and_stored_card_trace_roundtrip", traceState.toOption == some true) ]

end Sts2Tests.EventRelicWave4B8Tests
