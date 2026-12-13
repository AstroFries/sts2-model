import Sts2Model

namespace Sts2Tests.EventRelicWave4B2Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Command

private def start : MapCoord := ⟨3,0⟩
private def route : ActMap :=
  { startPoint := start, bossPoint := ⟨3,2⟩
    points := [⟨start, .ancient, [⟨1,1⟩, ⟨2,1⟩, ⟨3,1⟩]⟩, ⟨⟨1,1⟩, .restSite, []⟩,
      ⟨⟨2,1⟩, .monster, []⟩, ⟨⟨3,1⟩, .elite, []⟩] }
private def stream := Rng.ofSeed 538
private def strike := "STRIKE_IRONCLAD"
private def defend := "DEFEND_IRONCLAD"
private def mixed := [strike, "TWIN_STRIKE", "ANGER", "IRON_WAVE", defend, "SHRUG_IT_OFF", "HEADBUTT", "POMMEL_STRIKE"]

private def initial (act : Nat) (names : List String := mixed) : Except String Expedition := do
  let deck ← names.zipIdx.mapM fun (name, i) =>
    (instantiateCard name 1 (i+1)).elim (.error s!"missing {name}") .ok
  let p : Player := { playerId := 1, creatureId := 101, characterId := ironcladCharacterId, deck }
  return { currentHp := 37, maxHp := 81, actCount := 3
           nav := { actMap := route, currentCoord := start
                    playerRngs := [(1, { nonCombatGeneration := some stream, rewards := some (Rng.ofSeed 3) })]
                    runState := { runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43,
                                  currentActIndex := act, players := [p] } } }

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def visit (s : Expedition) (id : String) (entries : List String) :=
  s.enterResolvedAncient id (entries.map ModelId.mkRelic)
private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p
private def upgraded (p : Player) := (p.deck.filter (·.upgradeLevel == 1)).map (·.instanceId)
private def event (s : Expedition) (entries : List String) : Except String Expedition := do
  let room ← step s (.enterPoint start .event)
  entries.foldlM (fun acc id => step acc (.obtainRelic (ModelId.mkRelic id))) room
private def fight (s : Expedition) (elite : Bool := false) (hp : Nat := 80) : Except String Expedition := do
  let room ← step (← step s .leaveRoom) (if elite then .enterPoint ⟨3,1⟩ .elite else .enterPoint ⟨2,1⟩ .monster)
  let enemy : Creature := { id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY",
                            currentHp := hp, maxHp := hp }
  step room (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [enemy] })
private def battle (s : Expedition) : Except String CombatState := s.combat.elim (.error "missing combat") .ok
private def piles (s : Expedition) : Except String PlayerPiles := do
  let some pcs := ((← battle s).findPlayer 1).bind (·.combatState) | throw "missing combat player"
  return pcs.piles
private def play (s : Expedition) (target : Option CreatureId := some 2) : Except String Expedition := do
  let some card := (← piles s).hand.head? | throw "empty hand"
  step s (.combatInput (.playCard card.instanceId target))

private def sandCastle : Except String Bool := do
  let base ← initial 1
  let p ← player base
  let offers := [ModelId.mkRelic "SEA_GLASS", ModelId.mkRelic "SAND_CASTLE", orobasLockedOption]
  let takeCastle := fun (s : Expedition) => do
    step (← s.enterResolvedAncient "OROBAS" offers (some silentCharacterId)) (.chooseAncientRelic 1)
  let result ← takeCastle base
  let reversed ← takeCastle { base with nav.runState.players := [{ p with deck := p.deck.reverse }] }
  -- Explicit model-ID order, independent of pile order and of the implementation's comparator.
  let chosen := (Rng.unstableShuffle [3,5,7,4,8,6,1,2] stream).1.take 6
  let after ← player result
  return after.deck.map (·.instanceId) == p.deck.map (·.instanceId) &&
    upgraded after == ((p.deck.map (·.instanceId)).filter chosen.contains) &&
    upgraded (← player reversed) == (upgraded after).reverse &&
    result.nav.rngsFor 1 == { base.nav.rngsFor 1 with nonCombatGeneration := some stream.nextULong.2 } &&
    result.nav.runState.rngSet == base.nav.runState.rngSet

private def noTargets : Except String Bool := do
  let base ← initial 1 [strike]
  let p ← player base
  let deck ← p.deck.mapM (upgradeCardWith lookupCardUpgrade)
  let room ← event { base with nav.runState.players := [{ p with deck }] } []
  let pick := fun s => step s (.obtainRelic (ModelId.mkRelic "SAND_CASTLE"))
  let done ← pick room
  return (← player done).deck == deck && (done.nav.rngsFor 1).nonCombatGeneration == some stream.nextULong.2 &&
    !(pick { room with nav.playerRngs := [] }).isOk

private def fragrant : Except String Bool := do
  let base ← initial 0
  let p ← player base
  let rod : RelicInstance := { modelId := ModelId.mkRelic "TUNGSTEN_ROD" }
  let result ← event { base with nav.runState.players := [{ p with relics := [rod] }] } ["FRAGRANT_MUSHROOM"]
  let chosen := (Rng.unstableShuffle [3,5,7,4,8,6,1,2] stream).1.take 2
  return result.currentHp == 23 && (upgraded (← player result)) == ((p.deck.map (·.instanceId)).filter chosen.contains) &&
    (result.nav.rngsFor 1).nonCombatGeneration == some stream.nextULong.2

private def mushroomDeath : Except String Bool := do
  let base ← initial 0
  let p ← player base
  let fairy : PotionInstance := { modelId := ModelId.mkPotion "FAIRY_IN_A_BOTTLE" }
  let lethal ← event { base with currentHp := 15 } ["FRAGRANT_MUSHROOM"]
  let saved ← event { base with currentHp := 15, nav.runState.players := [{ p with potions := [some fairy] }] }
    ["FRAGRANT_MUSHROOM"]
  return lethal.phase == .terminal .defeat && lethal.currentHp == 0 && !(step lethal .leaveRoom).isOk &&
    saved.phase == .room && saved.currentHp == 24 && (← player saved).potions == [none] &&
    (upgraded (← player saved)).length == 2

private def hammer : Except String Bool := do
  let v ← visit (← initial 2 (List.replicate 9 strike)) "TANX" ["WAR_HAMMER", "SAI", "CROSSBOW"]
  let s ← step v (.chooseAncientRelic 0)
  let normal ← play (← fight s false 6)
  let elite ← play (← fight s true 6)
  let missing := { s with nav.playerRngs := [] }
  let noStream ← fight missing true 6
  return normal.phase == .rewards && (upgraded (← player normal)).isEmpty && normal.nav.rngsFor 1 == s.nav.rngsFor 1 &&
    elite.phase == .rewards && (upgraded (← player elite)).length == 4 &&
    (elite.nav.rngsFor 1).nonCombatGeneration == some stream.nextULong.2 &&
    elite.nav.runState.rngSet.combatCardSelection == s.nav.runState.rngSet.combatCardSelection &&
    !(play noStream).isOk && (play (← fight missing false 6)).isOk

private def talisman : Except String Bool := do
  let base ← initial 0 [strike, defend, strike, defend, "TWIN_STRIKE"]
  let p ← player base
  let some last := p.deck[2]? | throw "missing Strike"
  let deck := p.deck.set 2 (← upgradeCardWith lookupCardUpgrade last)
  let v ← visit { base with nav.runState.players := [{ p with deck }] } "NEOW"
    ["NEOWS_TALISMAN", "FISHING_ROD", "SILKEN_TRESS"]
  let done ← step v (.chooseAncientRelic 0)
  return upgraded (← player done) == [3,4] && done.nav.playerRngs == base.nav.playerRngs

private def pomander : Except String Bool := do
  let v ← visit (← initial 0) "NEOW" ["POMANDER", "FISHING_ROD", "SILKEN_TRESS"]
  let done ← step v (.chooseAncientRelic 0 (some [5]))
  return !(step v (.chooseAncientRelic 0)).isOk && !(step v (.chooseAncientRelic 0 (some [99]))).isOk &&
    upgraded (← player done) == [5] && done.nav.playerRngs == v.nav.playerRngs

private def tez (s : Expedition) := visit s "TEZCATARA" ["YUMMY_COOKIE", "BIIIG_HUG", "TOY_BOX"]
private def cookie : Except String Bool := do
  let v ← tez (← initial 1)
  let done ← step v (.chooseAncientRelic 0 (some [8,3,2,5]))
  let small ← tez (← initial 1 [strike, defend])
  let allCards ← step small (.chooseAncientRelic 0)
  return upgraded (← player done) == [2,3,5,8] && upgraded (← player allCards) == [1,2] &&
    !(step small (.chooseAncientRelic 0 (some [1,2]))).isOk &&
    !(step v (.chooseAncientRelic 0 (some [1,1,2,3]))).isOk && !(step v (.chooseAncientRelic 0 (some [1,2,3]))).isOk

private def cage : Except String Bool := do
  let base ← initial 2 [strike, defend, strike, defend]
  let p ← player base
  let locked := p.deck.modify 2 (·.addKeyword .eternal)
  let v ← visit { base with nav.runState.players := [{ p with deck := locked }] } "DARV"
    ["EMPTY_CAGE", "VELVET_CHOKER", "SNECKO_EYE"]
  let taken ← step v (.chooseAncientRelic 0 (some [4,1]))
  return (← player taken).deck.map (·.instanceId) == [2,3] && !(step v (.chooseAncientRelic 0 (some [3,1]))).isOk &&
    !(step v (.chooseAncientRelic 0 (some [2,2]))).isOk && taken.shopRemovals == 0

private def scissors : Except String Bool := do
  let base ← initial 0 [strike, defend]
  let p ← player base
  let deck := p.deck.modify 0 (·.addKeyword .eternal)
  let v ← visit { base with nav.runState.players := [{ p with deck }] } "NEOW"
    ["PRECISE_SCISSORS", "GOLDEN_PEARL", "SILVER_CRUCIBLE"]
  let taken ← step v (.chooseAncientRelic 0)
  return (← player taken).deck == deck.take 1 && taken.currentHp == 81

private def shears : Except String Bool := do
  let v ← visit (← initial 0) "NEOW" ["POMANDER", "GOLDEN_PEARL", "PRECARIOUS_SHEARS"]
  let taken ← step v (.chooseAncientRelic 2 (some [2,7]))
  return taken.currentHp == 65 && (← player taken).deck.map (·.instanceId) == [1,3,4,5,6,8] &&
    !(step v (.chooseAncientRelic 2 (some [1]))).isOk

private def hug : Except String Bool := do
  let v ← tez (← initial 1 (List.replicate 9 strike))
  let taken ← step v (.chooseAncientRelic 1 (some [1,2,3,4]))
  let second ← step (← fight taken) (.combatInput .endTurn)
  return (← player taken).deck.map (·.instanceId) == [5,6,7,8,9] &&
    (← piles second).allCards.countP (·.modelId == ModelId.mkCard "SOOT") == 1

private def humidifier : Except String Bool := do
  let v ← visit (← initial 0) "NEOW" ["STONE_HUMIDIFIER", "GOLDEN_PEARL", "SILKEN_TRESS"]
  let picked ← step v (.chooseAncientRelic 0)
  let room ← step (← step picked .leaveRoom) (.enterPoint ⟨1,1⟩ .restSite)
  let injured := { room with currentHp := 17 }
  let healed ← step injured .restHeal
  let smithed ← step injured (.restSmith 1)
  return healed.currentHp == 46 && healed.maxHp == 86 && smithed.maxHp == 81 && !(step healed .restHeal).isOk

private def fakeMerchant : Except String Bool := do
  let base ← initial 0 (List.replicate 8 strike)
  let bought ← event base ["FAKE_LEES_WAFFLE", "FAKE_BLOOD_VIAL", "FAKE_ANCHOR", "FAKE_STRIKE_DUMMY", "BATH_TOWEL"]
  let s ← fight bought
  let cs ← battle s
  let hit ← battle (← play s)
  return bought.currentHp == 45 && (cs.findCreature 101).any (fun c => c.currentHp == 54 && c.block == 4) &&
    (hit.findCreature 2).any (·.currentHp == 73)

private def fakeEye : Except String Bool := do
  let s ← event (← initial 0 (List.replicate 8 strike)) ["FAKE_SNECKO_EYE"]
  let f ← fight s
  let cs ← battle f
  return (← piles f).hand.length == 5 && (cs.findCreature 101).any (·.hasPower (ModelId.mkPower "CONFUSED_POWER")) &&
    cs.combatEnergyCostsRng.any (·.counter == s.nav.runState.rngSet.combatEnergyCosts.counter + 5)

private def fakeOrichalcum : Except String Bool := do
  let s ← event (← initial 0 (List.replicate 8 "BARRICADE")) ["FAKE_ORICHALCUM"]
  let played ← play (← fight s) none
  let cs ← battle (← step played (.combatInput .endTurn))
  return (cs.findCreature 101).any (·.block == 3)

def allEventRelicWave4B2Tests : List (String × Bool) :=
  [ ("sand_castle_sorted_selection", sandCastle.toOption == some true)
  , ("stable_upgrade_empty_pool_and_missing_stream", noTargets.toOption == some true)
  , ("fragrant_mushroom_rod_and_two_upgrades", fragrant.toOption == some true)
  , ("fragrant_mushroom_defeat_and_fairy", mushroomDeath.toOption == some true)
  , ("war_hammer_elite_victory_rng", hammer.toOption == some true)
  , ("neows_talisman_last_basic_not_last_upgradable", talisman.toOption == some true)
  , ("pomander_permanent_selection", pomander.toOption == some true)
  , ("yummy_cookie_fixed_quota", cookie.toOption == some true)
  , ("empty_cage_eternal_and_duplicate", cage.toOption == some true)
  , ("precise_scissors_automatic_removal", scissors.toOption == some true)
  , ("precarious_shears_then_damage", shears.toOption == some true)
  , ("biiig_hug_removal_then_shuffle", hug.toOption == some true)
  , ("stone_humidifier_rest_order", humidifier.toOption == some true)
  , ("resolved_fake_merchant_to_combat", fakeMerchant.toOption == some true)
  , ("fake_eye_no_extra_draw", fakeEye.toOption == some true)
  , ("fake_orichalcum_empty_block", fakeOrichalcum.toOption == some true) ]

end Sts2Tests.EventRelicWave4B2Tests
