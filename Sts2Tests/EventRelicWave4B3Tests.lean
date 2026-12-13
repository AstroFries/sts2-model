import Sts2Model

namespace Sts2Tests.EventRelicWave4B3Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content

private def start : MapCoord := ⟨3,0⟩
private def route : ActMap :=
  { startPoint := start, bossPoint := ⟨3,2⟩
    points := [⟨start, .ancient, [⟨1,1⟩, ⟨2,1⟩]⟩, ⟨⟨1,1⟩, .shop, []⟩, ⟨⟨2,1⟩, .monster, []⟩] }

private def card (name : String) (id : Nat) : Except String CardInstance :=
  (instantiateCard name 1 id).elim (.error s!"missing {name}") .ok

private def initial (act : Nat) (size : Nat := 5) (entry : String := "STRIKE_IRONCLAD")
    (items : List String := []) : Except String Expedition := do
  let deck ← (List.range size).mapM fun i => card entry (i+1)
  let relics ← items.mapM fun id => do
    let modelId := ModelId.mkRelic id
    let b := vanillaRunRelicRegistry modelId
    let some rarity := b.rarity | throw s!"missing {id}"
    return ({ modelId, rarity, counter := b.initialCounter } : RelicInstance)
  let p : Player := { playerId := 1, creatureId := 101, characterId := ironcladCharacterId, deck, relics }
  return { currentHp := 32, maxHp := 80, nextInstanceId := 2, actCount := 3
           nav := { actMap := route, currentCoord := start
                    runState := { currentActIndex := act, players := [p], gold := 100,
                                  runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43 } } }

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p
private def added (s : Expedition) (startSize : Nat := 5) : Except String (List CardInstance) := do
  return (← player s).deck.drop startSize
private def event (s : Expedition) (names : List String) : Except String Expedition := do
  let entered ← step s (.enterPoint start .event)
  names.foldlM (fun acc id => step acc (.obtainRelic (ModelId.mkRelic id))) entered
private def visit (s : Expedition) (id : String) (entries : List String) :=
  s.enterResolvedAncient id (entries.map ModelId.mkRelic)
private def neow (s : Expedition) := visit s "NEOW" ["NEOWS_TORMENT", "POMANDER", "CURSED_PEARL"]
private def vakuu (s : Expedition) (middle : String) := visit s "VAKUU" ["BLOOD_SOAKED_ROSE", middle, "MUSIC_BOX"]
private def fight (s : Expedition) (block : Nat := 0) : Except String Expedition := do
  let room ← step (← step s .leaveRoom) (.enterPoint ⟨2,1⟩ .monster)
  let target : Creature := { id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY",
                             currentHp := 80, maxHp := 80, block }
  step room (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [target] })
private def hero (s : Expedition) : Except String PlayerCombatState := do
  let some pcs := (s.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing hand"
  return pcs
private def creature (s : Expedition) (id : CreatureId) : Except String Creature :=
  (s.combat.bind (·.findCreature id)).elim (.error "missing creature") .ok
private def play (s : Expedition) (entry : String) (target : Option CreatureId := some 2) : Except String Expedition := do
  let some c := (← hero s).piles.hand.find? (·.modelId == ModelId.mkCard entry) | throw s!"not in hand: {entry}"
  step s (.combatInput (.playCard c.instanceId target))

private def torment : Except String Bool := do
  let base ← initial 0 (items := ["MOLTEN_EGG"])
  let s ← step (← neow base) (.chooseAncientRelic 0)
  let [fury] ← added s | throw "expected one Fury"
  return fury.modelId == ModelId.mkCard "NEOWS_FURY" && fury.instanceId == 6 && s.nextInstanceId == 7 &&
    fury.ownerId == 1 && !fury.isCanonical && fury.deckVersionId.isNone && fury.upgradeLevel == 1 &&
    fury.baseDamage == Dec.ofNat 14 && base.nav.runState.rngSet == s.nav.runState.rngSet

private def pearl : Except String Bool := do
  let items := ["DARKSTONE_PERIAPT", "BING_BONG", "LUCKY_FYSH", "DRAGON_FRUIT"]
  let takePearl := fun (s : Expedition) => do step (← neow s) (.chooseAncientRelic 2)
  let s ← takePearl (← initial 0 (items := items))
  let stopped ← takePearl (← initial 0 (items := "ECTOPLASM" :: items))
  let curses ← added s
  return curses.map (·.instanceId) == [6,7] && curses.all (fun c => c.modelId == ModelId.mkCard "GREED" && !c.isRemovable) &&
    s.nextInstanceId == 8 && s.nav.runState.gold == 463 && s.maxHp == 95 && s.currentHp == 95 &&
    stopped.nav.runState.gold == 100 && stopped.maxHp == 92

private def horn : Except String Bool := do
  let v ← visit (← initial 1 (items := ["BING_BONG", "BOOK_OF_FIVE_RINGS", "TOXIC_EGG", "DARKSTONE_PERIAPT"]))
    "PAEL" ["PAELS_HORN", "PAELS_WING", "PAELS_BLOOD"]
  let s ← step v (.chooseAncientRelic 0)
  let cards ← added s
  return cards.map (·.instanceId) == [6,7,8,9] && s.nextInstanceId == 10 && s.maxHp == 80 &&
    cards.all (fun c => c.modelId == ModelId.mkCard "RELAX" && c.upgradeLevel == 1 && c.baseBlock == Dec.ofNat 18) &&
    (← player s).relics.any (fun r => r.modelId == ModelId.mkRelic "BOOK_OF_FIVE_RINGS" && r.counter == 4)

private def fog : Except String Bool := do
  let v ← vakuu (← initial 2 (items := ["DARKSTONE_PERIAPT"])) "PRESERVED_FOG"
  let s ← step v (.chooseAncientRelic 1 (some [5,1,4]))
  let p ← player s
  let some curse := p.deck.getLast? | throw "missing Folly"
  return p.deck.map (·.instanceId) == [2,3,6] && s.nextInstanceId == 7 && s.maxHp == 86 &&
    curse.modelId == ModelId.mkCard "FOLLY" && !curse.isRemovable && curse.hasKeyword .innate &&
    !(step v (.chooseAncientRelic 1)).isOk && !(step v (.chooseAncientRelic 1 (some [2,2,5]))).isOk

private def fogAutomatic : Except String Bool := do
  let v ← vakuu (← initial 2 2) "PRESERVED_FOG"
  let s ← step v (.chooseAncientRelic 1)
  let [c] := (← player s).deck | throw "expected only Folly"
  return c.modelId == ModelId.mkCard "FOLLY" && c.instanceId == 3 && !(step v (.chooseAncientRelic 1 (some [1,2]))).isOk

private def talon : Except String Bool := do
  let base ← initial 2 (items := ["BING_BONG", "BOOK_OF_FIVE_RINGS"])
  let v ← vakuu base "SERE_TALON"
  let full ← step v (.chooseAncientRelic 1)
  let injured ← event base ["SERE_TALON"]
  let cards ← added injured
  return full.maxHp == 71 && full.currentHp == 71 && injured.maxHp == 71 && injured.currentHp == 52 &&
    cards.map (·.instanceId) == [6,7,8,9,10,11] && cards.all (·.modelId == ModelId.mkCard "WISH") &&
    (← player injured).relics.any (fun r => r.modelId == ModelId.mkRelic "BOOK_OF_FIVE_RINGS" && r.counter == 1)

private def talonDeath : Except String Bool := do
  let base ← initial 2
  let low := { base with currentHp := 9, maxHp := 9 }
  let p ← player low
  let fairy : PotionInstance := { modelId := ModelId.mkPotion "FAIRY_IN_A_BOTTLE" }
  let dead ← event low ["SERE_TALON"]
  let saved ← event { low with nav.runState.players := [{ p with potions := [some fairy] }] } ["SERE_TALON"]
  return dead.phase == .terminal .defeat && dead.maxHp == 1 && (← player dead).deck == p.deck &&
    saved.currentHp == 1 && saved.maxHp == 1 && (← player saved).potions == [none] && (← added saved).length == 3

private def rose : Except String Bool := do
  let v ← vakuu (← initial 2 (items := ["DARKSTONE_PERIAPT"])) "PRESERVED_FOG"
  let s ← step v (.chooseAncientRelic 0)
  let [curse] ← added s | throw "expected one curse"
  let first ← fight s
  return !curse.isRemovable && curse.modelId == ModelId.mkCard "ENTHRALLED" && s.maxHp == 86 &&
    (← hero first).energy == 4 && (← hero (← step first (.combatInput .endTurn))).energy == 4

private def nonupeipe : Except String Bool := do
  let v ← visit (← initial 2) "NONUPEIPE" ["JEWELRY_BOX", "LOOMING_FRUIT", "GLITTER"]
  let box ← step v (.chooseAncientRelic 0)
  let fruit ← step v (.chooseAncientRelic 1)
  let [c] ← added box | throw "missing Apotheosis"
  return c.modelId == ModelId.mkCard "APOTHEOSIS" && c.hasKeyword .innate && c.hasKeyword .exhaust &&
    fruit.maxHp == 111 && fruit.currentHp == 111 && (← player fruit).deck == (← player v).deck

private def storybook : Except String Bool := do
  let v ← visit (← initial 1 4) "TEZCATARA" ["YUMMY_COOKIE", "STORYBOOK", "TOY_BOX"]
  let s ← step v (.chooseAncientRelic 1)
  let played ← play (← fight s) "BRIGHTEST_FLAME" none
  return (← hero played).energy == 5 && (← creature played 101).maxHp == 78

private def whistle : Except String Bool := do
  let v ← visit (← initial 2 4 (items := ["MOLTEN_EGG"])) "TANX" ["SAI", "TANXS_WHISTLE", "CROSSBOW"]
  let s ← step v (.chooseAncientRelic 1)
  let played ← play (← fight s) "WHISTLE"
  return (← creature played 2).currentHp == 36 && (← hero played).piles.exhaust.any (·.deckVersionId == some 5)

private def mirror : Except String Bool := do
  let s ← event (← initial 1) ["BING_BONG", "LUCKY_FYSH", "MOLTEN_EGG"]
  let done ← step s (.obtainRelic (ModelId.mkRelic "DOLLYS_MIRROR") (some [3]))
  let copies ← added done
  return copies.map (·.instanceId) == [6,7] && copies.all (·.upgradeLevel == 1) &&
    (← player done).deck.take 5 == (← player s).deck && done.nav.runState.gold == 130

private def shopAndReward : Except String Bool := do
  let s ← step (← event (← initial 0) ["BING_BONG", "DARKSTONE_PERIAPT", "LUCKY_FYSH"]) .leaveRoom
  let shop ← step s (.enterPoint ⟨1,1⟩ .shop)
  let stock ← step shop (.stockMerchant [⟨← card "ANGER" 91, 50⟩])
  let bought ← step stock (.buyMerchantCard 0)
  let room ← step s (.enterPoint ⟨2,1⟩ .monster)
  let rewards ← step room (.restoreRewards [.independent (.cards [← card "INJURY" 92])])
  let claimed ← step rewards (.chooseCard 0 0)
  return (← added bought).map (·.instanceId) == [6,7] && bought.nextInstanceId == 8 && bought.maxHp == 80 &&
    bought.nav.runState.gold == 80 && !(step bought (.buyMerchantCard 0)).isOk &&
    claimed.nav.runState.gold == 130 && claimed.nextInstanceId == 8 && claimed.maxHp == 92 &&
    (← added claimed).map (·.instanceId) == [6,7] && !(step claimed (.chooseCard 0 0)).isOk

private def missingFactory : Except String Bool := do
  let v ← neow (← initial 0)
  let broken := { vanillaEffectEnv with cardFactory := fun _ _ _ => none }
  let .error reason := v.step broken (.chooseAncientRelic 2) | throw "accepted unknown card"
  return reason == "unknown granted card: GREED" && !(step v (.chooseAncientRelic 0 (some [1]))).isOk &&
    (← step v (.chooseAncientRelic 2)).nav.runState.gold == 433

private def tools : Except String Bool := do
  let s ← event (← initial 0 6 "TWIN_STRIKE") ["HAND_DRILL", "THUMBSCREW"]
  let played ← play (← fight s 5) "TWIN_STRIKE"
  let enemy ← creature played 2
  return enemy.currentHp == 66 && enemy.getPowerAmount (ModelId.mkPower "VULNERABLE_POWER") == 2

private def soulAndVice : Except String Bool := do
  let s ← event (← initial 0 8 "RELAX") ["FORGOTTEN_SOUL", "OBSIDIAN_VICE"]
  let played ← play (← fight s) "RELAX" none
  let next ← step played (.combatInput .endTurn)
  return (← creature played 2).currentHp == 79 && (← creature next 2).currentHp == 75

def allEventRelicWave4B3Tests : List (String × Bool) :=
  [ ("neows_torment_preinsertion_egg", torment.toOption == some true)
  , ("cursed_pearl_clone_gold_and_max_hp", pearl.toOption == some true)
  , ("paels_horn_two_adds_with_nested_clones", horn.toOption == some true)
  , ("preserved_fog_removal_before_folly", fog.toOption == some true)
  , ("preserved_fog_short_deck_fresh_identity", fogAutomatic.toOption == some true)
  , ("sere_talon_max_hp_before_wishes", talon.toOption == some true)
  , ("sere_talon_lethal_and_fairy", talonDeath.toOption == some true)
  , ("blood_soaked_rose_curse_and_energy", rose.toOption == some true)
  , ("nonupeipe_jewelry_box_and_looming_fruit", nonupeipe.toOption == some true)
  , ("storybook_play_brightest_flame", storybook.toOption == some true)
  , ("tanxs_whistle_upgraded_combat_copy", whistle.toOption == some true)
  , ("dollys_mirror_triggers_bing_bong_once", mirror.toOption == some true)
  , ("deck_hooks_merchant_and_reward", shopAndReward.toOption == some true)
  , ("deck_grant_rejects_unknown_and_stray_input", missingFactory.toOption == some true)
  , ("hand_drill_between_thumbscrew_hits", tools.toOption == some true)
  , ("forgotten_soul_exhaust_then_obsidian_vice", soulAndVice.toOption == some true) ]

end Sts2Tests.EventRelicWave4B3Tests
