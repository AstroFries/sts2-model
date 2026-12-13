import Sts2Model

namespace Sts2Tests.EventRelicWave4B5Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Command

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def rewards := Rng.ofSeed 67
private def transforms := Rng.ofSeed 813
private def streams : PlayerRunRngs :=
  { rewards := some rewards, transformations := some transforms, nonCombatGeneration := some (Rng.ofSeed 3) }
private def advance (r : Rng) (n : Nat) := (List.range n).foldl (fun acc _ => acc.nextULong.2) r
private def relic (id : String) : RelicInstance := { modelId := ModelId.mkRelic id, rarity := .ancient, counter := 0 }
private def pool : StandardCombatRewardPools :=
  let group := fun (rarity : CardRarity) (ids : List String) => ids.map fun id =>
    ({ modelId := ModelId.mkCard id, rarity } : RewardCardCandidate)
  { potions := []
    cards := group .common ["ANGER", "BODY_SLAM", "HEADBUTT"] ++
      group .uncommon ["INFLAME", "BATTLE_TRANCE", "FLAME_BARRIER"] ++
      group .rare ["BARRICADE", "DEMON_FORM", "IMPERVIOUS"]
    colorlessCards := group .uncommon ["FINESSE", "FLASH_OF_STEEL"] ++
      group .rare ["MASTER_OF_STRATEGY", "PANACHE"] }

private def basics := ["STRIKE_IRONCLAD", "DEFEND_IRONCLAD", "STRIKE_IRONCLAD", "BASH", "DEFEND_IRONCLAD"]

private def base (act : Nat := 0) (ids : List String := basics) (items : List String := []) :
    Except String Expedition := do
  let route : ActMap :=
    { startPoint := ⟨3,0⟩, bossPoint := ⟨3,2⟩
      points := [⟨⟨3,0⟩, .ancient, [⟨3,1⟩]⟩, ⟨⟨3,1⟩, .monster, []⟩] }
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i+1)).elim (.error s!"missing {id}") .ok
  let p : Player := { playerId := 1, characterId := ironcladCharacterId, creatureId := 101, deck
                      relics := items.map relic }
  return { currentHp := 75, maxHp := 80, actCount := 3, standardRewardPools := some pool
           nav := { actMap := route, currentCoord := ⟨3,0⟩, playerRngs := [(1, streams)]
                    rarityOdds := { currentValue := 0.4 }
                    runState := { currentActIndex := act, players := [p], runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p
private def deck (s : Expedition) := (player s).map fun p => p.deck.map (·.modelId.entry)
private def neow (s : Expedition) (positive curse : String) (slot : Nat)
    (ids : Option (List Nat) := none) : Except String Expedition := do
  let v ← s.enterResolvedAncient "NEOW" ([positive, "POMANDER", curse].map ModelId.mkRelic)
  step v (.chooseAncientRelic slot ids)
private def darv (s : Expedition) (id : String) (ids : Option (List Nat) := none) : Except String Expedition := do
  let v ← s.enterResolvedAncient "DARV" ([id, "BLACK_STAR", "EMPTY_CAGE"].map ModelId.mkRelic)
  step v (.chooseAncientRelic 0 ids)
private def room (s : Expedition) := step s (.enterPoint ⟨3,0⟩ .event)
private def obtain (s : Expedition) (id : String) := step s (.obtainRelic (ModelId.mkRelic id))

private def arcane : Except String Bool := do
  let s ← base 0 basics ["DINGY_RUG", "SILVER_CRUCIBLE"]
  let result ← neow s "ARCANE_SCROLL" "CURSED_PEARL" 0
  let some card := (← player result).deck.getLast? | throw "missing rare"
  let (some expected, next) := rewards.nextItem ["BARRICADE", "DEMON_FORM", "IMPERVIOUS"] | throw "missing roll"
  return card.modelId.entry == expected && card.upgradeLevel == 0 && card.instanceId == 1000 &&
    (result.nav.rngsFor 1) == { streams with rewards := some next } &&
    (← player result).relics[1]?.any (·.counter == 0) && result.phase == .ancient .settled

private def hefty : Except String Bool := do
  let prompt ← neow (← base) "GOLDEN_PEARL" "HEFTY_TABLET" 2
  let .relicCardChoice choices (some "INJURY") _ := prompt.phase | throw "missing prompt"
  let some chosen := choices[1]? | throw "missing second choice"
  let take ← step prompt (.chooseRelicCard (some 1))
  let skip ← step prompt (.chooseRelicCard none)
  return choices.length == 3 && choices.all (fun c => c.rarity == .rare && c.upgradeLevel == 0) &&
    !(step prompt .leaveRoom).isOk && !(step prompt (.chooseRelicCard (some 3))).isOk &&
    (← deck take) == basics ++ [chosen.modelId.entry, "INJURY"] && (← deck skip) == basics ++ ["INJURY"] &&
    take.nav.relicCardHistory.length == 2 && skip.nav.relicCardHistory.length == 3 &&
    take.nav.rngsFor 1 == { streams with rewards := some (advance rewards 3) } &&
    skip.nav.rngsFor 1 == take.nav.rngsFor 1 && !(step take (.chooseRelicCard none)).isOk

private def batchClones : Except String Bool := do
  let prompt ← obtain (← room (← base 0 [] ["BING_BONG", "DARKSTONE_PERIAPT"])) "HEFTY_TABLET"
  let .relicCardChoice (first :: _) .. := prompt.phase | throw "missing choices"
  let s ← step prompt (.chooseRelicCard (some 0))
  let pair := [first.modelId.entry, "INJURY"]
  return s.phase == .room && (← deck s) == pair ++ pair && s.maxHp == 92 && s.currentHp == 87 &&
    (← player s).deck.map (·.instanceId) == [1000,1001,1002,1003]

private def lead : Except String Bool := do
  let prompt ← neow (← base) "LEAD_PAPERWEIGHT" "CURSED_PEARL" 0
  let .relicCardChoice [a,b] none _ := prompt.phase | throw "missing colorless choices"
  let got ← step prompt (.chooseRelicCard (some 1))
  let skip ← step prompt (.chooseRelicCard none)
  let ids := pool.colorlessCards.map (·.modelId)
  return ids.contains a.modelId && ids.contains b.modelId && a.modelId != b.modelId &&
    (← deck got) == basics ++ [b.modelId.entry] && (← deck skip) == basics &&
    (got.nav.rngsFor 1) == { streams with rewards := some (advance rewards 6) } &&
    got.nav.rarityOdds.currentValue == 0.4 && got.nav.relicCardHistory.length == 1 &&
    skip.nav.relicCardHistory.length == 2 && skip.phase == .ancient .settled

private def glassEye : Except String Bool := do
  let v ← (← base 1 ["STRIKE_IRONCLAD"]).enterResolvedAncient "OROBAS"
    [ModelId.mkRelic "GLASS_EYE", ModelId.mkRelic "SAND_CASTLE", orobasLockedOption]
  let offers ← step v (.chooseAncientRelic 0)
  let mut acc := offers
  let expected := [CardRarity.common, .common, .uncommon, .uncommon, .rare]
  for r in offers.rewards, rarity in expected, i in [:5] do
    let .independent (.rolledCards cards) .pending := r | throw "unexpected offer"
    unless cards.length == 3 && (cards.map (·.modelId)).eraseDups.length == 3 &&
      cards.all (fun c => !c.upgraded && c.candidate.rarity == rarity) do return false
    acc ← step acc (if i == 4 then .chooseCard i 0 else .skipReward i)
  let done ← step acc .leaveRewards
  return done.phase == .ancient .settled && (← player done).deck.length == 2 &&
    (done.nav.rngsFor 1) == { streams with rewards := some (advance rewards 15) } &&
    done.nav.rarityOdds.currentValue == 0.4

private def missingSources : Except String Bool := do
  let s ← room (← base)
  let noRng := { s with nav.playerRngs := [] }
  let bad := { s with standardRewardPools := some { pool with
    cards := [{ modelId := ModelId.mkCard "UNKNOWN", rarity := .rare }] } }
  return !(obtain noRng "ARCANE_SCROLL").isOk && !(obtain noRng "PANDORAS_BOX").isOk &&
    !(obtain bad "ARCANE_SCROLL").isOk && !(obtain bad "HEFTY_TABLET").isOk &&
    !(obtain { s with standardRewardPools := none } "LEAD_PAPERWEIGHT").isOk &&
    !(obtain s "UNKNOWN").isOk && !(step s (.obtainRelic (ModelId.mkRelic "ARCANE_SCROLL") (some [1]))).isOk

private def newLeaf : Except String Bool := do
  let s ← base 0 (basics ++ ["LANTERN_KEY", "ASCENDERS_BANE"]) ["LUCKY_FYSH"]
  let pick := fun ids => neow s "NEW_LEAF" "CURSED_PEARL" 0 ids
  let got ← pick (some [1])
  return !(pick none).isOk && !(pick (some [6])).isOk && !(pick (some [7])).isOk &&
    !(pick (some [1,2])).isOk && got.nav.runState.gold == 114 &&
    (← deck got) == basics.tail ++ ["LANTERN_KEY", "ASCENDERS_BANE", "CASCADE"] &&
    got.nav.rngsFor 1 == { streams with transformations := some (advance transforms 1) }

private def astrolabe : Except String Bool := do
  let s ← base 1
  let pick := fun ids => darv s "ASTROLABE" (some ids)
  let got ← pick [5,1,4]
  let p ← player got
  let history := got.nav.relicCardHistory.filterMap fun
    | .cardTransformation _ _ _ a b => some (a.entry, b.entry)
    | _ => none
  return !(pick [1,1,4]).isOk && !(pick [5,1]).isOk &&
    p.deck.map (·.instanceId) == [2,3,1000,1001,1002] && (p.deck.drop 2).all (·.upgradeLevel == 1) &&
    history == [("DEFEND_IRONCLAD","CASCADE"), ("STRIKE_IRONCLAD","TREMBLE"), ("BASH","HEMOKINESIS")] &&
    got.nav.rngsFor 1 == { streams with transformations := some (advance transforms 3) }

private def pandora : Except String Bool := do
  let s ← base 1
  let p ← player s
  let marked := { p with deck := p.deck.modify 1 (·.addKeyword .eternal) }
  let got ← darv { s with nav.runState.players := [marked] } "PANDORAS_BOX"
  let noTargets ← darv (← base 1 ["BASH"]) "PANDORAS_BOX"
  return (← deck got) == ["DEFEND_IRONCLAD", "BASH", "CASCADE", "TREMBLE", "HEMOKINESIS"] &&
    (← player got).deck.map (·.instanceId) == [2,4,1000,1001,1002] &&
    got.nav.rngsFor 1 == { streams with transformations := some (advance transforms 3) } &&
    noTargets.nav.rngsFor 1 == streams && noTargets.nextInstanceId == 1000

private def poultice : Except String Bool := do
  let s ← neow (← base) "GOLDEN_PEARL" "LEAFY_POULTICE" 2
  let one ← neow (← base 0 ["BASH", "DEFEND_IRONCLAD"]) "GOLDEN_PEARL" "LEAFY_POULTICE" 2
  return s.currentHp == 68 && s.maxHp == 68 &&
    (← player s).deck.map (·.instanceId) == [3,4,5,1000,1001] &&
    (← deck s) == ["STRIKE_IRONCLAD", "BASH", "DEFEND_IRONCLAD", "CASCADE", "TREMBLE"] &&
    one.nav.rngsFor 1 == { streams with transformations := some (advance transforms 1) }

private def sourcePools : Except String Bool := do
  let replace := fun name => do
    let s ← base 0 [name]
    deck (← neow s "NEW_LEAF" "CURSED_PEARL" 0)
  let mixed ← darv (← base 1 ["STRIKE_IRONCLAD", "STRIKE_SILENT", "INJURY"]) "ASTROLABE"
  return (← replace "STRIKE_SILENT") == ["BUBBLE_BUBBLE"] &&
    (← replace "INJURY") == ["CURSE_OF_THE_BELL"] && (← replace "APOTHEOSIS") == ["DRAMATIC_ENTRANCE"] &&
    (← player mixed).deck.map (fun c => (c.modelId.entry, c.upgradeLevel)) ==
      [("CASCADE",1), ("SUCKER_PUNCH",1), ("ENTHRALLED",0)]

private def stacking : Except String Bool := do
  let s ← room (← base)
  let ids := ["CIRCLET", "DEPRECATED_RELIC", "FAKE_MERCHANTS_RUG", "WONGO_CUSTOMER_APPRECIATION_BADGE"]
  let bag : RelicGrabBag := { rare := ids.map ModelId.mkRelic }
  let start := { s with personalRelicBag := some bag, nav.grabBag := bag }
  let got ← (ids ++ ["CIRCLET"]).foldlM obtain start
  let kept := (ids.take 2).map ModelId.mkRelic
  return got.nav.grabBag.rare == kept && got.personalRelicBag.any (·.rare == kept) &&
    (← player got).relics.map (·.rarity) == [.none, .none, .event, .event, .none] &&
    got.nav.rngsFor 1 == streams && (← deck got) == basics

private def fight (id : String) : Except String Expedition := do
  let start ← obtain (← room (← base 0 (List.replicate 12 "STRIKE_IRONCLAD"))) id
  let entered ← step (← step start .leaveRoom) (.enterPoint ⟨3,1⟩ .monster)
  let dummy : Creature :=
    { id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 200, maxHp := 200 }
  step entered (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [dummy] })

private def divineDestiny : Except String Bool := do
  let start ← fight "DIVINE_DESTINY"
  let next ← step start (.combatInput .endTurn)
  let stars := fun (s : Expedition) => (s.combat.bind (·.findPlayer 1)).bind (·.combatState) |>.map (·.stars)
  return stars start == some 7 && stars next == some 7

private def storyteller : Except String Bool := do
  let start ← fight "STORYTELLER"
  let second ← step start (.combatInput .endTurn)
  let third ← step second (.combatInput .endTurn)
  let aim := fun (s : Expedition) =>
    (s.combat.bind (·.findCreature 101)).map (·.getPowerAmount (ModelId.mkPower "AIM_POWER"))
  return aim start == some 12 && aim second == some 15 && aim third == some 18

private def mightyWings : Except String Bool := do
  let some cs := (← fight "MIGHTY_WINGS").combat | throw "missing combat"
  let (summoned, _) := summonOsty cs (vanillaBehaviorRegistry cs) 1 (Dec.ofNat 7)
  let some pet := findOsty summoned 1 | throw "missing Osty"
  let hit := fun (s : CombatState) (source amount : Nat) (props : ValueProp) =>
    (damageSingleTarget s (vanillaBehaviorRegistry s) 2 (Dec.ofNat amount) props (some source) none).1
  let first := hit (summoned.updateCreature 2 fun c => { c with block := 20 }) 101 30 DamageProps.card
  let second := hit first pet.id 30 DamageProps.card
  let excluded := hit (hit (hit summoned 101 29 DamageProps.card) 101 40 DamageProps.cardUnpowered)
    2 30 DamageProps.monsterMove
  let strength := fun (s : CombatState) => (s.findCreature 101).bind (·.getPower (ModelId.mkPower "STRENGTH_POWER"))
  return (first.findCreature 2).any (·.currentHp == 190) && (strength first).any (·.amount == 2) &&
    (strength second).any (fun p => p.amount == 4 && p.applierId.isNone) && (strength excluded).isNone

def allEventRelicWave4B5Tests : List (String × Bool) :=
  [ ("arcane_scroll_uniform_without_reward_charges", arcane.toOption == some true)
  , ("hefty_tablet_take_skip_and_history", hefty.toOption == some true)
  , ("hefty_tablet_batch_before_bing_bong", batchClones.toOption == some true)
  , ("lead_paperweight_colorless_base_odds", lead.toOption == some true)
  , ("glass_eye_five_independent_blacklists", glassEye.toOption == some true)
  , ("relic_card_pickup_requires_streams_and_definitions", missingSources.toOption == some true)
  , ("new_leaf_eligible_and_deck_hooks", newLeaf.toOption == some true)
  , ("astrolabe_selection_order_and_upgrades", astrolabe.toOption == some true)
  , ("pandoras_box_only_removable_basics", pandora.toOption == some true)
  , ("leafy_poultice_hp_and_first_basics", poultice.toOption == some true)
  , ("transform_off_class_curse_and_colorless", sourcePools.toOption == some true)
  , ("stackable_relic_bags_and_event_markers", stacking.toOption == some true)
  , ("divine_destiny_first_turn_stars", divineDestiny.toOption == some true)
  , ("storyteller_aim_on_participating_turns", storyteller.toOption == some true)
  , ("mighty_wings_block_osty_and_exclusions", mightyWings.toOption == some true) ]

end Sts2Tests.EventRelicWave4B5Tests
