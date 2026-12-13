import Sts2Model

namespace Sts2Tests.EventRelicWave4B6Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Combat Sts2Model.Run Sts2Model.Content Sts2Model.Command

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def rewards := Rng.ofSeed 67
private def transforms := Rng.ofSeed 813
private def ncg := Rng.ofSeed 3
private def shops := Rng.ofSeed 9
private def streams : PlayerRunRngs :=
  { rewards := some rewards, transformations := some transforms
  , nonCombatGeneration := some ncg, shops := some shops }

private def relic (id : String) : RelicInstance :=
  let mid := ModelId.mkRelic id
  let beh := vanillaRunRelicRegistry mid
  let rarity := beh.rarity.getD (if ["BURNING_BLOOD", "RING_OF_THE_SNAKE"].contains id then .starter else .ancient)
  { modelId := mid, rarity, counter := beh.initialCounter }

private def mkPool (uncommons : List String := ["INFLAME", "BATTLE_TRANCE"]) : StandardCombatRewardPools :=
  let group := fun (rarity : CardRarity) (ids : List String) => ids.map fun id =>
    ({ modelId := ModelId.mkCard id, rarity } : RewardCardCandidate)
  { potions := []
    cards := group .common ["ANGER", "BODY_SLAM", "HEADBUTT", "IRON_WAVE"] ++
      group .uncommon uncommons ++
      group .rare ["BARRICADE", "DEMON_FORM", "IMPERVIOUS"]
    colorlessCards := group .uncommon ["FINESSE", "FLASH_OF_STEEL"] ++
      group .rare ["MASTER_OF_STRATEGY", "PANACHE"] }

private def basics := ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "STRIKE_IRONCLAD", "BASH", "DEFEND_IRONCLAD"]

private def mkRoute : ActMap :=
  { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 4⟩
    points :=
      [ ⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩
      , ⟨⟨3, 1⟩, .monster, [⟨3, 2⟩]⟩
      , ⟨⟨3, 2⟩, .monster, [⟨3, 3⟩]⟩
      , ⟨⟨3, 3⟩, .monster, [⟨3, 4⟩]⟩
      , ⟨⟨3, 4⟩, .restSite, []⟩ ] }

private def base (act : Nat := 0) (ids : List String := basics) (items : List String := [])
    (charId : ModelId := ironcladCharacterId) (route : ActMap := mkRoute)
    (pool : StandardCombatRewardPools := mkPool) (gold : Nat := 100)
    (streamsOverride : PlayerRunRngs := streams) : Except String Expedition := do
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player := { playerId := 1, characterId := charId, creatureId := 101, deck
                      relics := items.map relic }
  return { currentHp := 75, maxHp := 80, actCount := 3, standardRewardPools := some pool
           nav := { actMap := route, currentCoord := route.startPoint, playerRngs := [(1, streamsOverride)]
                    rarityOdds := { currentValue := 0.4 }
                    runState := { currentActIndex := act, gold, players := [p]
                                  runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def deckEntries (s : Expedition) := (player s).map fun p => p.deck.map (·.modelId.entry)

private def dummyEncounter : ExpeditionEncounter :=
  { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩
    enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 50, maxHp := 50 }] }

private def electricShrympTest : Except String Bool := do
  let s ← base 1 (["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "DEFEND_IRONCLAD", "BASH"] ++ List.replicate 4 "STRIKE_IRONCLAD")
  let p0 ← player s
  let p0 := { p0 with deck := p0.deck.modify 0 (·.addKeyword .innate) }
  let s := { s with nav.runState.players := [p0] }
  let anc ← s.enterResolvedAncient "OROBAS"
    (["ELECTRIC_SHRYMP", "RADIANT_PEARL", "ARCHAIC_TOOTH"].map ModelId.mkRelic)
  let nonSkillRejected := !(step anc (.chooseAncientRelic 0 (some [1]))).isOk
  let missingRejected := !(step anc (.chooseAncientRelic 0 none)).isOk
  let chosen ← step anc (.chooseAncientRelic 0 (some [2]))
  let singleSkillBase ← base 1 ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "BASH"]
  let singleSkillAnc ← singleSkillBase.enterResolvedAncient "OROBAS"
    (["ELECTRIC_SHRYMP", "RADIANT_PEARL", "ARCHAIC_TOOTH"].map ModelId.mkRelic)
  let autoSingle ← step singleSkillAnc (.chooseAncientRelic 0 none)
  let some imbuedCard := (← player chosen).deck[1]? | throw "missing imbued card"
  let orderCheck :=
    let strike := (← player s).deck[4]!
    let innate := (← player s).deck[0]!
    (prepareOpeningDraw [imbuedCard, innate, strike] (Dec.ofNat 5)).1.map (·.instanceId) ==
      [innate.instanceId, strike.instanceId, imbuedCard.instanceId]
  let left ← step chosen .leaveRoom
  let inRoom ← step left (.enterPoint ⟨3, 1⟩ .monster)
  let turn1 ← step inRoom (.startEncounter dummyEncounter)
  let some pc1 := turn1.combat.bind (·.findCreature 101) | throw "missing player turn 1"
  let some pcs1 := (turn1.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing combat state turn 1"
  let turn2 ← step turn1 (.combatInput .endTurn)
  let some pc2 := turn2.combat.bind (·.findCreature 101) | throw "missing player turn 2"
  return nonSkillRejected && missingRejected &&
    (← player autoSingle).deck[1]?.any (·.enchantment == some { modelId := ModelId.mkEnchantment "IMBUED", amount := 1 }) &&
    imbuedCard.enchantment == some { modelId := ModelId.mkEnchantment "IMBUED", amount := 1 } &&
    orderCheck && pc1.block == 5 && pcs1.piles.hand.length == 5 &&
    pcs1.piles.discard.any (·.modelId.entry == "DEFEND_IRONCLAD") && pc2.block == 0

private def nutritiousSoupTest : Except String Bool := do
  let s ← base 1 ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "BASH", "IRON_WAVE"]
  let anc ← s.enterResolvedAncient "TEZCATARA"
    (["NUTRITIOUS_SOUP", "BIIIG_HUG", "SEAL_OF_GOLD"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 0)
  let p ← player got
  let some ember := p.deck[0]? | throw "missing ember card"
  let othersUntouched := (p.deck.drop 1).all (·.enchantment.isNone)
  let inRoom ← step (← step got .leaveRoom) (.enterPoint ⟨3, 1⟩ .monster)
  let csState ← step inRoom (.startEncounter dummyEncounter)
  let some pcs := (csState.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing combat state"
  let some handStrike := pcs.piles.hand.find? (·.modelId.entry == "STRIKE_IRONCLAD") | throw "missing strike"
  let afterPlay ← step csState (.combatInput (.playCard handStrike.instanceId (some 2)))
  let some enemy := afterPlay.combat.bind (·.findCreature 2) | throw "missing enemy"
  let some pAfter := (afterPlay.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing combat state after"
  let unpoweredHp := match csState.combat with
    | some cs => (damageSingleTarget cs (vanillaEffectEnv.behaviorReg cs) 2 (Dec.ofNat 6) DamageProps.cardUnpowered (some 101) (some handStrike)).1.findCreature 2 |>.map (·.currentHp)
    | none => none
  return ember.enchantment == some { modelId := ModelId.mkEnchantment "TEZCATARAS_EMBER", amount := 1 } &&
    ember.energyCost.baseCost == 0 && ember.hasKeyword .eternal && !ember.isRemovable &&
    othersUntouched && enemy.currentHp == 41 && pAfter.energy == 3 && unpoweredHp == some 44

private def clawsTest : Except String Bool := do
  let s ← base 2 ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "BASH", "IRON_WAVE"]
  let p0 ← player s
  let d0 := p0.deck.modify 0 (fun c => { c with upgradeLevel := 1 })
  let d1 := d0.modify 1 (fun c => { c with enchantment := some { modelId := ModelId.mkEnchantment "IMBUED", amount := 1 } })
  let d2 := d1.modify 2 (fun c => { c with enchantment := some { modelId := ModelId.mkEnchantment "SHARP", amount := 2 } })
  let d3 := d2.modify 3 (fun c => { c with enchantment := some { modelId := ModelId.mkEnchantment "SWIFT", amount := 1 } })
  let s := { s with nav.runState.players := [{ p0 with deck := d3 }] }
  let anc ← s.enterResolvedAncient "TANX" (["CLAWS", "MEAT_CLEAVER", "SAI"].map ModelId.mkRelic)
  let zeroPick ← step anc (.chooseAncientRelic 0 (some []))
  let dupRejected := !(step anc (.chooseAncientRelic 0 (some [1, 1]))).isOk
  let got ← step anc (.chooseAncientRelic 0 (some [1, 2, 3]))
  let p ← player got
  return (← deckEntries zeroPick) == ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "BASH", "IRON_WAVE"] &&
    dupRejected && (← deckEntries got) == ["IRON_WAVE", "MAUL", "MAUL", "MAUL"] &&
    p.deck[1]?.any (·.upgradeLevel == 1) &&
    p.deck[2]?.any (·.enchantment.isNone) &&
    p.deck[3]?.any (·.enchantment == some { modelId := ModelId.mkEnchantment "SHARP", amount := 2 }) &&
    got.nav.rngsFor 1 == streams

private def archaicToothTest : Except String Bool := do
  let s0 ← base 1 ["STRIKE_IRONCLAD", "BASH", "DEFEND_IRONCLAD"]
  let p0 ← player s0
  let d0 := p0.deck.modify 1 (fun c =>
    { c with upgradeLevel := 1, enchantment := some { modelId := ModelId.mkEnchantment "SHARP", amount := 2 } })
  let sIron := { s0 with nav.runState.players := [{ p0 with deck := d0 }] }
  let gIron ← step (← sIron.enterResolvedAncient "OROBAS"
    (["GLASS_EYE", "RADIANT_PEARL", "ARCHAIC_TOOTH"].map ModelId.mkRelic)) (.chooseAncientRelic 2)
  let some brk := (← player gIron).deck.find? (·.modelId.entry == "BREAK") | throw "missing BREAK"
  let gSilent ← step (← (← base 1 ["NEUTRALIZE", "DEFEND_SILENT"] [] silentCharacterId).enterResolvedAncient
    "OROBAS" (["GLASS_EYE", "RADIANT_PEARL", "ARCHAIC_TOOTH"].map ModelId.mkRelic)) (.chooseAncientRelic 2)
  let gFool ← step (← (← base 1 ["FOOLISH_SHOT"] [] foolCharacterId).enterResolvedAncient
    "OROBAS" (["GLASS_EYE", "RADIANT_PEARL", "ARCHAIC_TOOTH"].map ModelId.mkRelic)) (.chooseAncientRelic 2)
  return (← deckEntries gIron) == ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "BREAK"] &&
    brk.upgradeLevel == 1 &&
    brk.enchantment == some { modelId := ModelId.mkEnchantment "SHARP", amount := 2 } &&
    gIron.nav.rngsFor 1 == streams &&
    (← deckEntries gSilent) == ["DEFEND_SILENT", "SUPPRESS"] &&
    (← deckEntries gFool) == ["DIVINE_SHOT"]

private def paelsGrowthTest : Except String Bool := do
  let restRoute : ActMap :=
    { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 2⟩
      points := [⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩, ⟨⟨3, 1⟩, .restSite, [⟨3, 2⟩]⟩, ⟨⟨3, 2⟩, .restSite, []⟩] }
  let s ← base 1 ["STRIKE_IRONCLAD", "BASH"] [] ironcladCharacterId restRoute
  let p0 ← player s
  let s := { s with nav.runState.players := [{ p0 with deck := p0.deck.modify 1 (fun c => { c with upgradeLevel := 1 }) }] }
  let anc ← s.enterResolvedAncient "PAEL" (["PAELS_HORN", "PAELS_GROWTH", "PAELS_BLOOD"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 1 (some [2]))
  let r1 ← step (← step got .leaveRoom) (.enterPoint ⟨3, 1⟩ .restSite)
  let cloned1 ← step r1 .restClone
  let r2 ← step (← step cloned1 .leaveRoom) (.enterPoint ⟨3, 2⟩ .restSite)
  let cloned2 ← step r2 .restClone
  let d1 ← player cloned1
  let d2 ← player cloned2
  return d1.deck.map (·.modelId.entry) == ["STRIKE_IRONCLAD", "BASH", "BASH"] &&
    (d1.deck.drop 1).all (fun c => c.upgradeLevel == 1 && c.enchantment == some { modelId := ModelId.mkEnchantment "CLONE", amount := 4 }) &&
    d2.deck.map (·.modelId.entry) == ["STRIKE_IRONCLAD", "BASH", "BASH", "BASH", "BASH"] &&
    (d2.deck.map (·.instanceId)).eraseDups.length == 5

private def meatCleaverTest : Except String Bool := do
  let restRoute : ActMap :=
    { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 1⟩
      points := [⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩, ⟨⟨3, 1⟩, .restSite, []⟩] }
  let s ← base 2 ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "BASH"] [] ironcladCharacterId restRoute
  let anc ← s.enterResolvedAncient "TANX" (["MEAT_CLEAVER", "CLAWS", "SAI"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 0)
  let r ← step (← step got .leaveRoom) (.enterPoint ⟨3, 1⟩ .restSite)
  let dupRejected := !(step r (.restCook [1, 1])).isOk
  let oneRejected := !(step r (.restCook [1])).isOk
  let cooked ← step r (.restCook [1, 2])
  let smallBase ← base 2 ["STRIKE_IRONCLAD", "BASH"] ["MEAT_CLEAVER"] ironcladCharacterId restRoute
  let pb ← player smallBase
  let smallRest ← step { smallBase with
    nav.visited := [⟨3, 0⟩]
    nav.runState.players := [{ pb with deck := pb.deck.modify 1 (·.addKeyword .eternal) }] } (.enterPoint ⟨3, 1⟩ .restSite)
  let smallPlayer ← player smallRest
  return dupRejected && oneRejected && (← deckEntries cooked) == ["BASH"] &&
    cooked.maxHp == 85 && cooked.currentHp == 85 &&
    !(availableRestSiteOptions vanillaRunRelicRegistry smallPlayer).contains .cook &&
    !(step smallRest (.restCook [1, 2])).isOk

private def fishingRodTest : Except String Bool := do
  let rodRoute : ActMap :=
    { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 5⟩
      points :=
        [ ⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩
        , ⟨⟨3, 1⟩, .elite, [⟨3, 2⟩]⟩
        , ⟨⟨3, 2⟩, .monster, [⟨3, 3⟩]⟩
        , ⟨⟨3, 3⟩, .monster, [⟨3, 4⟩]⟩
        , ⟨⟨3, 4⟩, .monster, [⟨3, 5⟩]⟩
        , ⟨⟨3, 5⟩, .unknown, []⟩ ] }
  let s ← base 0 ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "BASH"] [] ironcladCharacterId rodRoute
  let s := { s with standardRewardPools := none }
  let anc ← s.enterResolvedAncient "NEOW" (["FISHING_ROD", "POMANDER", "CURSED_PEARL"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 0)
  let winRoom := fun (fromMap : Bool) (acc : Expedition) (coord : MapCoord) (rm : RoomType) => do
    let baseMap ← if fromMap then pure acc else step acc .leaveRoom
    let r ← step baseMap (.enterPoint coord rm)
    let c ← step r (.startEncounter { id := ⟨"ENCOUNTER", "ONE_SHOT"⟩, enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 1, maxHp := 1 }] })
    let some pcs := (c.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing pcs"
    let some atk := pcs.piles.hand.find? (fun card => card.cardType == .attack) | throw "missing attack"
    step (← step c (.combatInput (.playCard atk.instanceId (some 2)))) .leaveRewards
  let afterElite ← winRoom false got ⟨3, 1⟩ .elite
  let afterM1 ← winRoom true afterElite ⟨3, 2⟩ .monster
  let afterM2 ← winRoom true afterM1 ⟨3, 3⟩ .monster
  let afterM3 ← winRoom true afterM2 ⟨3, 4⟩ .monster
  let p3 ← player afterM3
  let eligible := (← player afterM2).deck.filter (canOfferCardUpgradeWith lookupCardUpgrade)
  let (some expectedPick, nextNcg) := ncg.nextItem eligible | throw "missing roll"
  return (← player afterElite).relics.head?.any (·.counter == 0) &&
    (← player afterM1).relics.head?.any (·.counter == 1) &&
    (← player afterM2).relics.head?.any (·.counter == 2) &&
    (← player afterM2).deck.all (·.upgradeLevel == 0) &&
    p3.relics.head?.any (·.counter == 3) &&
    p3.deck.any (fun c => c.instanceId == expectedPick.instanceId && c.upgradeLevel == 1) &&
    (afterM3.nav.rngsFor 1).nonCombatGeneration == some nextNcg

private def mawBankTest : Except String Bool := do
  let bankRoute : ActMap :=
    { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 2⟩
      points := [⟨⟨3, 0⟩, .unknown, [⟨3, 1⟩]⟩, ⟨⟨3, 1⟩, .shop, [⟨3, 2⟩]⟩, ⟨⟨3, 2⟩, .unknown, []⟩] }
  let s ← base 1 basics ["MAW_BANK", "BOWLER_HAT"] ironcladCharacterId bankRoute
  let r1 ← step s (.enterPoint ⟨3, 0⟩ .event)
  let sub ← step r1 (.enterSubroom .monster)
  let s2 ← step (← step r1 .leaveRoom) (.enterPoint ⟨3, 1⟩ .shop)
  let pActive ← player s2
  let stillActive := afterMerchantPurchase vanillaRunRelicRegistry pActive 0
  let sStock := { s2 with merchantStock := some { removalUsed := false } }
  let bought ← step sStock (.removeMerchantCard 1)
  let r3 ← step (← step bought .leaveRoom) (.enterPoint ⟨3, 2⟩ .event)
  return r1.nav.runState.gold == 115 && sub.nav.runState.gold == 115 &&
    s2.nav.runState.gold == 130 &&
    !stillActive.relics.head!.internalData.getBoolD InternalKey.mawBankBought &&
    (← player bought).relics.head!.internalData.getBoolD InternalKey.mawBankBought &&
    r3.nav.runState.gold == bought.nav.runState.gold

private def wingedBootsTest : Except String Bool := do
  let bootRoute : ActMap :=
    { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 5⟩
      points :=
        [ ⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩
        , ⟨⟨3, 1⟩, .unknown, []⟩
        , ⟨⟨0, 2⟩, .unknown, []⟩
        , ⟨⟨1, 3⟩, .unknown, []⟩
        , ⟨⟨2, 4⟩, .unknown, []⟩
        , ⟨⟨3, 5⟩, .unknown, []⟩ ] }
  let s ← base 0 basics [] ironcladCharacterId bootRoute
  let anc ← s.enterResolvedAncient "NEOW" (["WINGED_BOOTS", "POMANDER", "CURSED_PEARL"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 0)
  let direct ← step (← step got .leaveRoom) (.enterPoint ⟨3, 1⟩ .event)
  let fly1 ← step (← step direct .leaveRoom) (.enterPoint ⟨0, 2⟩ .event)
  let fly2 ← step (← step fly1 .leaveRoom) (.enterPoint ⟨1, 3⟩ .event)
  let fly3 ← step (← step fly2 .leaveRoom) (.enterPoint ⟨2, 4⟩ .event)
  let fly4Rejected := !(step (← step fly3 .leaveRoom) (.enterPoint ⟨3, 5⟩ .event)).isOk
  let p3 ← player fly3
  let multiDisabled := !shouldAllowFreeTravel vanillaRunRelicRegistry [p3, p3]
  return (← player direct).relics.head?.any (·.counter == 0) &&
    (← player fly1).relics.head?.any (·.counter == 1) &&
    (← player fly2).relics.head?.any (·.counter == 2) &&
    p3.relics.head?.any (·.counter == 3) &&
    fly4Rejected && multiDisabled

private def touchOfOrobasTest : Except String Bool := do
  let bag : RelicGrabBag :=
    { common := ["BLACK_BLOOD", "RING_OF_THE_DRAKE", "CIRCLET"].map ModelId.mkRelic }
  let sIron ← base 1 basics ["BURNING_BLOOD"]
  let sIron := { sIron with nav.grabBag := bag, personalRelicBag := some bag }
  let gIron ← step (← sIron.enterResolvedAncient "OROBAS"
    (["GLASS_EYE", "RADIANT_PEARL", "TOUCH_OF_OROBAS"].map ModelId.mkRelic)) (.chooseAncientRelic 2)
  let sSilent ← base 1 basics ["RING_OF_THE_SNAKE"] silentCharacterId
  let gSilent ← step (← sSilent.enterResolvedAncient "OROBAS"
    (["GLASS_EYE", "RADIANT_PEARL", "TOUCH_OF_OROBAS"].map ModelId.mkRelic)) (.chooseAncientRelic 2)
  let sFallback ← base 1 basics []
  let p0 ← player sFallback
  let customStarter : RelicInstance := { modelId := ModelId.mkRelic "CUSTOM_STARTER", rarity := .starter }
  let sFallback := { sFallback with nav.runState.players := [{ p0 with relics := [customStarter] }] }
  let gFallback ← step (← sFallback.enterResolvedAncient "OROBAS"
    (["GLASS_EYE", "RADIANT_PEARL", "TOUCH_OF_OROBAS"].map ModelId.mkRelic)) (.chooseAncientRelic 2)
  return (← player gIron).relics.map (·.modelId.entry) == ["BLACK_BLOOD", "TOUCH_OF_OROBAS"] &&
    !gIron.nav.grabBag.common.contains (ModelId.mkRelic "BLACK_BLOOD") &&
    !gIron.personalRelicBag.any (·.common.contains (ModelId.mkRelic "BLACK_BLOOD")) &&
    (← player gSilent).relics.map (·.modelId.entry) == ["RING_OF_THE_DRAKE", "TOUCH_OF_OROBAS"] &&
    (← player gFallback).relics.map (·.modelId.entry) == ["CIRCLET", "TOUCH_OF_OROBAS"]

private def callingBellTest : Except String Bool := do
  let bag : RelicGrabBag :=
    { common := ["GORGET"].map ModelId.mkRelic
    , uncommon := ["STONE_CRACKER"].map ModelId.mkRelic
    , rare := ["STONE_CALENDAR"].map ModelId.mkRelic }
  let s ← base 1 basics ["DARKSTONE_PERIAPT"]
  let s := { s with nav.grabBag := bag, personalRelicBag := some bag }
  let anc ← s.enterResolvedAncient "DARV" (["CALLING_BELL", "EMPTY_CAGE", "BLACK_STAR"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 0)
  let expected := ["GORGET", "STONE_CRACKER", "STONE_CALENDAR"]
  let offersOk := got.rewards.map (fun r => match r with | .independent (.relic mid) _ => mid.entry | _ => "") == expected
  let mut acc := got
  for i in [:3] do
    acc ← step acc (.claimRelic i 0 none)
  let settled ← step acc .leaveRewards
  return (← deckEntries got) == basics ++ ["CURSE_OF_THE_BELL"] &&
    got.maxHp == 86 && got.currentHp == 86 && offersOk &&
    got.nav.rngsFor 1 == streams && settled.phase == .ancient .settled &&
    (← player settled).relics.map (·.modelId.entry) == ["DARKSTONE_PERIAPT", "CALLING_BELL"] ++ expected

private def scrollBoxesTest : Except String Bool := do
  let offers := ["SCROLL_BOXES", "POMANDER", "CURSED_PEARL"].map ModelId.mkRelic
  let short ← base 0 basics ["DINGY_RUG"] ironcladCharacterId mkRoute (mkPool ["INFLAME"])
  let shortAnc ← short.enterResolvedAncient "NEOW" offers
  if (step shortAnc (.chooseAncientRelic 0)).isOk then return false
  let sIron ← base 0 basics ["DINGY_RUG"]
  let ancIron ← sIron.enterResolvedAncient "NEOW" offers
  let offerIron ← step ancIron (.chooseAncientRelic 0)
  let .relicBundleChoice [b0, b1] _ := offerIron.phase | throw "missing bundles"
  let chosen ← step offerIron (.chooseRelicBundle 1)
  let allEntries := (b0 ++ b1).map (·.modelId.entry)
  let pool : StandardCombatRewardPools := mkPool
  let classOnly := allEntries.all fun id => pool.cards.any (·.modelId.entry == id)
  let sDefect ← base 0 ["STRIKE_DEFECT"] [] defectCharacterId mkRoute mkPool 100 { streams with rewards := some (Rng.ofSeed 9) }
  let ancDef ← sDefect.enterResolvedAncient "NEOW" offers
  let offerDef ← step ancDef (.chooseAncientRelic 0)
  let .relicBundleChoice [db0, db1] _ := offerDef.phase | throw "missing defect bundles"
  let chosenDef ← step offerDef (.chooseRelicBundle 0)
  return b0.length == 3 && b1.length == 3 && allEntries.eraseDups.length == 6 && classOnly &&
    (chosen.nav.rngsFor 1).rewards.any (·.counter == 6) &&
    (chosenDef.nav.rngsFor 1).rewards.any (·.counter == 5) &&
    (← deckEntries chosen) == basics ++ b1.map (·.modelId.entry) &&
    chosen.nav.relicCardHistory.isEmpty && chosen.phase == .ancient .settled &&
    db0.map (·.modelId.entry) == ["CLAW", "CLAW", "CLAW"] &&
    db1.length == 3 && (db1.map (·.modelId.entry)).eraseDups.length == 3 &&
    (← deckEntries chosenDef) == ["STRIKE_DEFECT", "CLAW", "CLAW", "CLAW"]

def allEventRelicWave4B6Tests : List (String × Bool) :=
  [ ("electric_shrymp_imbued_bottom_draw_and_turn1_autoplay", electricShrympTest.toOption == some true)
  , ("nutritious_soup_ember_zero_cost_eternal_and_powered_bonus", nutritiousSoupTest.toOption == some true)
  , ("claws_batch_maul_transform_zero_rng_and_enchantment_compat", clawsTest.toOption == some true)
  , ("archaic_tooth_first_transcendence_and_zero_rng", archaicToothTest.toOption == some true)
  , ("paels_growth_clone_enchant_and_rest_clone", paelsGrowthTest.toOption == some true)
  , ("meat_cleaver_cook_threshold_remove_two_and_max_hp", meatCleaverTest.toOption == some true)
  , ("fishing_rod_monster_counter_and_third_victory_upgrade", fishingRodTest.toOption == some true)
  , ("maw_bank_room_gold_subroom_and_purchase_disable", mawBankTest.toOption == some true)
  , ("winged_boots_solo_three_flights_and_direct_edge", wingedBootsTest.toOption == some true)
  , ("touch_of_orobas_starter_upgrades_and_fallback_circlet", touchOfOrobasTest.toOption == some true)
  , ("calling_bell_curse_and_three_fixed_rarity_relics", callingBellTest.toOption == some true)
  , ("scroll_boxes_ignore_dingy_rug_and_only_defect_rolls_for_claw", scrollBoxesTest.toOption == some true) ]

end Sts2Tests.EventRelicWave4B6Tests
