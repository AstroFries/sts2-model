import Sts2Model

namespace Sts2Tests.EventRelicWave4B6CombatTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Command Sts2Model.Combat Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def mkRelic (id : String) : RelicInstance :=
  let mid := ModelId.mkRelic id
  let beh := vanillaRunRelicRegistry mid
  { modelId := mid, rarity := beh.rarity.getD .ancient, counter := beh.initialCounter }

private def startBase (act : Nat) (ids : List String) (items : List String := [])
    (charId : ModelId := ironcladCharacterId) : Except String Expedition := do
  let route : ActMap :=
    { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 4⟩
      points :=
        [ ⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩
        , ⟨⟨3, 1⟩, .monster, [⟨3, 2⟩]⟩
        , ⟨⟨3, 2⟩, .monster, [⟨3, 3⟩]⟩
        , ⟨⟨3, 3⟩, .restSite, [⟨3, 4⟩]⟩
        , ⟨⟨3, 4⟩, .monster, []⟩ ] }
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player := { playerId := 1, creatureId := 101, characterId := charId, deck, relics := items.map mkRelic }
  let streams : PlayerRunRngs :=
    { rewards := some (Rng.ofSeed 67), transformations := some (Rng.ofSeed 813)
    , nonCombatGeneration := some (Rng.ofSeed 3), shops := some (Rng.ofSeed 9) }
  return { currentHp := 75, maxHp := 80, actCount := 3
           nav := { actMap := route, currentCoord := ⟨3, 0⟩, playerRngs := [(1, streams)]
                    runState := { currentActIndex := act, players := [p], runSeed := 43
                                  rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def fight (s : Expedition) (coord : MapCoord) (hp : Nat := 1)
    (fromMap : Bool := false) : Except String Expedition := do
  let base ← if fromMap then pure s else step s .leaveRoom
  let r ← step base (.enterPoint coord .monster)
  step r (.startEncounter
    { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩
      enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := hp, maxHp := hp }] })

private def pcs (s : Expedition) : Except String PlayerCombatState := do
  let some p := s.combat.bind (·.findPlayer 1) | throw "missing player"
  p.combatState.elim (.error "missing combat state") .ok

private def winDummy (s : Expedition) : Except String Expedition := do
  let some atk := (← pcs s).piles.hand.find? (·.cardType == .attack) | throw "missing attack"
  step (← step s (.combatInput (.playCard atk.instanceId (some 2)))) .leaveRewards

private def pumpkinCandleTest : Except String Bool := do
  let s0 ← startBase 1 (List.replicate 5 "STRIKE_IRONCLAD")
  let anc ← s0.enterResolvedAncient "TEZCATARA" (["VERY_HOT_COCOA", "BIIIG_HUG", "PUMPKIN_CANDLE"].map ModelId.mkRelic)
  let mut cur ← step anc (.chooseAncientRelic 2)
  let c1 ← fight cur ⟨3, 1⟩
  let e1 := (← pcs c1).energy
  cur ← winDummy c1
  cur ← winDummy (← fight cur ⟨3, 2⟩ 1 true)
  let pAfter2 ← player cur
  let curZero := { cur with nav.runState.players := [
    { pAfter2 with relics := pAfter2.relics.set 0 { pAfter2.relics[0]! with counter := 0 } }] }
  let zBase ← startBase 1 (List.replicate 5 "STRIKE_IRONCLAD")
  let pz ← player zBase
  let zZero := { zBase with nav.visited := [⟨3, 0⟩]
                            nav.runState.players := [{ pz with relics := [{ mkRelic "PUMPKIN_CANDLE" with counter := 0 }] }] }
  let c0 ← fight zZero ⟨3, 1⟩ 1 true
  let r3 ← step curZero (.enterPoint ⟨3, 3⟩ .restSite)
  let kindled ← step r3 .restKindle
  let cRe ← fight kindled ⟨3, 4⟩
  return e1 == 4 && pAfter2.relics.head?.any (·.counter == 3) &&
    (← pcs c0).energy == 3 &&
    (← player kindled).relics.head?.any (·.counter == 5) &&
    (← pcs cRe).energy == 4

private def philosophersStoneTest : Except String Bool := do
  let s0 ← startBase 1 (List.replicate 5 "STRIKE_IRONCLAD")
  let anc ← s0.enterResolvedAncient "DARV" (["PHILOSOPHERS_STONE", "EMPTY_CAGE", "BLACK_STAR"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 0)
  let c ← fight got ⟨3, 1⟩ 50
  let some cs := c.combat | throw "missing combat"
  let reg := vanillaEffectEnv.behaviorReg cs
  let (summoned, _) := summonOsty cs reg 1 (Dec.ofNat 10)
  let spec : SpawnMonsterSpec :=
    { modelId := ModelId.mkMonster "BIG_DUMMY", minHpBase := 20, maxHpBase := 20
    , minHpAsc := 20, maxHpAsc := 20, initialMoveId := "" }
  let spawned := spawnRolled summoned reg spec Dec.one
    (some (mkGenPower "THORNS_POWER" .buff .counter .none false, 3)) []
  let some newEnemy := spawned.enemies.getLast? | throw "missing spawned enemy"
  let some pet := findOsty summoned 1 | throw "missing osty"
  return (← pcs c).energy == 4 &&
    (cs.findCreature 2).any (·.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 1) &&
    (cs.findCreature 101).any (·.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 0) &&
    (summoned.findCreature pet.id).any (·.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 0) &&
    newEnemy.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 1 &&
    newEnemy.getPowerAmount (ModelId.mkPower "THORNS_POWER") == 3

private def brilliantScarfTest : Except String Bool := do
  let s0 ← startBase 2 (["DEFEND_REGENT", "CRESCENT_SPEAR"] ++ List.replicate 5 "FLASH_OF_STEEL") [] regentCharacterId
  let p0 ← player s0
  let d0 := p0.deck.modify 0 (fun c => { c with enchantment := some { modelId := ModelId.mkEnchantment "IMBUED", amount := 1 } })
  let s0 := { s0 with nav.runState.players := [{ p0 with deck := d0 }] }
  let anc ← s0.enterResolvedAncient "NONUPEIPE" (["BRILLIANT_SCARF", "GLITTER", "SIGNET_RING"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 0)
  let c0 ← fight got ⟨3, 1⟩ 50
  let mut cur := c0
  let autoCountZero := (cur.combat.bind (·.findPlayer 1)).any (·.relics.head?.any (·.counter == 0))
  let some spearEarly := (← pcs cur).piles.allCards.find? (·.modelId.entry == "CRESCENT_SPEAR") | throw "missing spear"
  let earlyBlocked := !(step cur (.combatInput (.playCard spearEarly.instanceId (some 2)))).isOk
  for _ in [:5] do
    let some flash := (← pcs cur).piles.hand.find? (·.modelId.entry == "FLASH_OF_STEEL") | throw "missing flash"
    cur ← step cur (.combatInput (.playCard flash.instanceId (some 2)))
  let counterAtFive := (cur.combat.bind (·.findPlayer 1)).any (·.relics.head?.any (·.counter == 5))
  let playedSixth ← step cur (.combatInput (.playCard spearEarly.instanceId (some 2)))
  let turn2 ← step playedSixth (.combatInput .endTurn)
  return autoCountZero && earlyBlocked && counterAtFive &&
    (← pcs playedSixth).energy == 3 && (← pcs playedSixth).stars == 0 &&
    (playedSixth.combat.bind (·.findPlayer 1)).any (·.relics.head?.any (·.counter == 6)) &&
    (turn2.combat.bind (·.findPlayer 1)).any (·.relics.head?.any (·.counter == 0))

private def musicBoxTest : Except String Bool := do
  let s0 ← startBase 2 ["DEFEND_IRONCLAD", "STRIKE_IRONCLAD", "ANGER", "DEFEND_IRONCLAD", "STRIKE_IRONCLAD"]
  let anc ← s0.enterResolvedAncient "VAKUU" (["FIDDLE", "PRESERVED_FOG", "MUSIC_BOX"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 2)
  let c0 ← fight got ⟨3, 1⟩ 50
  let some skill := (← pcs c0).piles.hand.find? (·.cardType == .skill) | throw "missing skill"
  let afterSkill ← step c0 (.combatInput (.playCard skill.instanceId none))
  let some atk1 := (← pcs afterSkill).piles.hand.find? (·.modelId.entry == "STRIKE_IRONCLAD") | throw "missing attack 1"
  let afterAtk1 ← step afterSkill (.combatInput (.playCard atk1.instanceId (some 2)))
  let some clone := (← pcs afterAtk1).piles.hand.find?
    (fun c => c.modelId.entry == "STRIKE_IRONCLAD" && c.hasKeyword .ethereal)
    | throw "missing cloned ethereal strike"
  let some atk2 := (← pcs afterAtk1).piles.hand.find? (·.modelId.entry == "ANGER") | throw "missing anger"
  let afterAtk2 ← step afterAtk1 (.combatInput (.playCard atk2.instanceId (some 2)))
  let turn2 ← step afterAtk2 (.combatInput .endTurn)
  let some atkTurn2 := (← pcs turn2).piles.hand.find? (·.modelId.entry == "STRIKE_IRONCLAD") | throw "missing attack turn 2"
  let afterTurn2 ← step turn2 (.combatInput (.playCard atkTurn2.instanceId (some 2)))
  return clone.hasKeyword .ethereal &&
    (← pcs afterAtk1).piles.hand.countP (·.modelId.entry == "STRIKE_IRONCLAD") == 2 &&
    (← pcs afterAtk2).piles.hand.countP (·.modelId.entry == "ANGER") == 0 &&
    (← pcs turn2).piles.exhaust.any (·.instanceId == clone.instanceId) &&
    (← pcs afterTurn2).piles.hand.any (fun c => c.modelId.entry == "STRIKE_IRONCLAD" && c.hasKeyword .ethereal)

private def jeweledMaskTest : Except String Bool := do
  let s0 ← startBase 2 (["INFLAME", "BARRICADE"] ++ List.replicate 5 "STRIKE_IRONCLAD")
  let p0 ← player s0
  let d0 := p0.deck.modify 0 (·.addKeyword .innate)
  let s0 := { s0 with nav.runState.players := [{ p0 with deck := d0 }] }
  let anc ← s0.enterResolvedAncient "VAKUU" (["FIDDLE", "PRESERVED_FOG", "JEWELED_MASK"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 2)
  let c0 ← fight got ⟨3, 1⟩ 50
  let some freeBarricade := (← pcs c0).piles.hand.find? (·.modelId.entry == "BARRICADE") | throw "missing Barricade in hand"
  let afterPlay ← step c0 (.combatInput (.playCard freeBarricade.instanceId none))
  let turn2 ← step afterPlay (.combatInput .endTurn)
  let some inflameT2 := (← pcs turn2).piles.allCards.find? (·.modelId.entry == "INFLAME") | throw "missing Inflame"
  let noPowerStart ← startBase 2 (List.replicate 6 "STRIKE_IRONCLAD") ["JEWELED_MASK"]
  let noPowerFight ← step (← step { noPowerStart with nav.visited := [⟨3, 0⟩] } (.enterPoint ⟨3, 1⟩ .monster))
    (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 50, maxHp := 50 }] })
  let fullHandOk := match c0.combat with
    | some cs =>
        let pcs0 := (cs.findPlayer 1).bind (·.combatState) |>.get!
        let ten := List.replicate 10 ((pcs0.piles.hand.head!).setToFreeThisCombat)
        let pBar := { pcs0.piles.hand.head! with instanceId := 999, modelId := ModelId.mkCard "BARRICADE", cardType := .power }
        let csFull := cs.updatePlayer 1 fun p => { p with combatState := some { pcs0 with piles := { hand := ten, draw := [pBar] } } }
        match runBeforeHandDraw csFull (vanillaEffectEnv.behaviorReg csFull) 1 [] with
        | .ok after => (after.findPlayer 1).bind (·.combatState) |>.any (·.piles.discard.any (·.instanceId == 999))
        | .error _ => false
    | none => false
  return freeBarricade.energyCost.getWithModifiers false CostModifiers.localOnly == 0 &&
    (← pcs afterPlay).energy == 3 &&
    inflameT2.energyCost.getWithModifiers false CostModifiers.localOnly == 1 &&
    noPowerFight.nav.runState.rngSet.combatCardSelection == (RunRngSet.fromNativeSeed 43).combatCardSelection &&
    fullHandOk

private def teaOfDiscourtesyTest : Except String Bool := do
  let s0 ← startBase 0 (List.replicate 5 "STRIKE_IRONCLAD") ["TEA_OF_DISCOURTESY"]
  let c1 ← step (← step { s0 with nav.visited := [⟨3, 0⟩] } (.enterPoint ⟨3, 1⟩ .monster))
    (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 1, maxHp := 1 }] })
  let countAll := fun (s : Expedition) => match s.combat.bind (·.findPlayer 1) |>.bind (·.combatState) with
    | some st => st.piles.allCards.countP (·.modelId.entry == "DAZED")
    | none => 99
  let dazedInCombat1 := countAll c1
  let won ← winDummy c1
  let c2 ← fight won ⟨3, 2⟩ 10 true
  return dazedInCombat1 == 2 &&
    (← player won).relics.head?.any (·.counter == 0) &&
    countAll c2 == 0

def allEventRelicWave4B6CombatTests : List (String × Bool) :=
  [ ("pumpkin_candle_energy_decay_and_rest_kindle", pumpkinCandleTest.toOption == some true)
  , ("philosophers_stone_energy_opening_and_dynamic_spawn_strength", philosophersStoneTest.toOption == some true)
  , ("brilliant_scarf_sixth_manual_card_free_energy_and_stars", brilliantScarfTest.toOption == some true)
  , ("music_box_first_attack_ethereal_clone_per_turn", musicBoxTest.toOption == some true)
  , ("jeweled_mask_turn1_non_innate_power_full_hand_and_zero_rng", jeweledMaskTest.toOption == some true)
  , ("tea_of_discourtesy_two_random_dazed_once", teaOfDiscourtesyTest.toOption == some true) ]

end Sts2Tests.EventRelicWave4B6CombatTests
