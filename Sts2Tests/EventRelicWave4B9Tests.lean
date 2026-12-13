import Sts2Model

namespace Sts2Tests.EventRelicWave4B9Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Command

private def env := vanillaEffectEnv
private def step (s : Expedition) (a : ExpeditionAction) := s.step env a
private def coat := ModelId.mkRelic "FUR_COAT"
private def scroll := ModelId.mkRelic "MASSIVE_SCROLL"
private def base (act : Nat) (multi := false) : Except String Expedition := do
  let some strike := instantiateCard "STRIKE_IRONCLAD" 1 1 | throw "missing strike"
  let p : Player := { playerId := 1, characterId := ironcladCharacterId, creatureId := 101, deck := [strike] }
  let other : Player := { playerId := 2, characterId := silentCharacterId, creatureId := 102 }
  let route := linearActMap (List.replicate 10 .monster ++ [.elite, .restSite])
  let players := if multi then [p, other] else [p]
  return { currentHp := 50, maxHp := 80, actCount := 3, personalRelicBag := some {}
           nav := { actMap := route, currentCoord := route.startPoint
                    playerRngs := [(1, { rewards := some (Rng.ofSeed 67) }), (2, { rewards := some (Rng.ofSeed 11) })]
                    runState := { currentActIndex := act, players, runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43 } } }

private def compass : Except String Bool := do
  let s ← base 1
  let v ← s.enterResolvedAncient "TEZCATARA" (["VERY_HOT_COCOA", "STORYBOOK", "GOLDEN_COMPASS"].map ModelId.mkRelic)
  let ready ← step (← step v (.chooseAncientRelic 2)) .leaveRoom
  let route := ready.nav.actMap
  let s ← step ready (.enterPoint ⟨3,1⟩ .monster)
  let battle ← step s (.startEncounter {
    id := ⟨"ENCOUNTER","DUMMY"⟩
    enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 1, maxHp := 1 }] })
  let some pcs := (battle.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing player"
  let [strike] := pcs.piles.hand | throw "missing hand"
  let resume ← step (← step battle (.combatInput (.playCard strike.instanceId (some 2)))) .leaveRewards
  return route.points.map (·.pointType) == [.ancient, .monster, .unknown, .monster, .restSite, .monster,
    .restSite, .unknown, .treasure, .unknown, .treasure, .unknown, .shop, .elite, .restSite, .elite, .restSite, .boss] &&
    ready.nav.runState.rngSet == v.nav.runState.rngSet && !(step ready (.enterPoint ⟨3,2⟩ .event)).isOk &&
    (step resume (.enterPoint ⟨3,2⟩ .event)).isOk && !(step resume (.enterPoint ⟨3,2⟩ .shop)).isOk &&
    !(step resume (.enterPoint ⟨3,2⟩ .monster)).isOk

private def shorter : Except String Bool := do
  let s ← base 1 true
  let nav ← obtainRunRelic env.runRelic s.nav 2 (ModelId.mkRelic "GOLDEN_COMPASS")
  let later := { nav with runState.currentActIndex := 2 }
  return nav.actMap.bossPoint == ⟨3,16⟩ && (nav.actMap.getPoint ⟨3,3⟩).any (·.pointType == .restSite) &&
    (nav.unknownOdds.rollFromSample (nav.unknownExclusions env.runRelic [.event]) Dec.zero).1 == .event &&
    later.unknownExclusions env.runRelic [.event] == [.event]

private def marked : Except String Expedition := do
  let s ← base 2
  let v ← s.enterNonupeipe [coat, ModelId.mkRelic "GLITTER", ModelId.mkRelic "DIAMOND_DIADEM"]
  step (← step v (.chooseAncientRelic 0)) .leaveRoom

private def twoCoats : Except String Bool := do
  let s ← base 2 true
  let nav ← obtainRunRelic env.runRelic { s.nav with actMap.points := s.nav.actMap.points.reverse } 1 coat
  let both ← obtainRunRelic env.runRelic nav 2 coat
  let [(1,_,a),(2,_,b)] := both.markedCombats | throw "missing one coat"
  let restored ← markCombatRooms { both with runState.rngSet := RunRngSet.fromNativeSeed 17 } 1 coat 8
  let smaller ← markCombatRooms { nav with actMap := linearActMap [.restSite,.elite] } 1 coat 8
  return a.map (·.row) == [4,6,11,5,1,8,9,2] && b.length == 3 && (a ++ b).eraseDups.length == 11 &&
    (a ++ b).all (fun c => c.row > 0 && c.row ≤ 11) && restored.markedCombats == both.markedCombats &&
    smaller.markedCombats == [(1,coat,[⟨3,2⟩])] && both.runState.rngSet == s.nav.runState.rngSet &&
    nav.markedCombats == (← marked).nav.markedCombats

private def dummy (id : Nat) (visible := true) : Creature :=
  { id, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", isHittableFlag := visible
    currentHp := 45, maxHp := 50, block := 7 }

private def fight (active : Bool) : Except String (Expedition × CombatState) := do
  let s ← marked
  let [(_,_,coords)] := s.nav.markedCombats | throw "missing marks"
  let some c := s.nav.actMap.points.find? (fun p => p.pointType == .monster && coords.contains p.coord == active)
    | throw "missing monster room"
  let room ← step { s with nav.currentCoord := ⟨3,c.coord.row-1⟩ } (.enterPoint c.coord .monster)
  let battle ← step room (.startEncounter { id := ⟨"ENCOUNTER","DUMMY"⟩, enemies := [dummy 2, dummy 3 false] })
  let some cs := battle.combat | throw "missing combat"
  return (battle,cs)

private def opening : Except String Bool := do
  let (s,cs) ← fight true
  return s.nav.markedCombatHistory == [(s.nav.runState.totalFloors,1,coat)] &&
    cs.enemies.map (·.currentHp) == [1,45] && cs.enemies.map (·.maxHp) == [50,50] &&
    cs.enemies.map (·.block) == [7,7] && cs.allies.map (·.currentHp) == [s.currentHp]

private def spawn (active : Bool) : Except String Bool := do
  let (s,cs) ← fight active
  let joined := { cs with enemies := cs.enemies ++ [dummy 4 false] }
  let after := dispatchCreatureAddedToCombat joined (vanillaBehaviorRegistry joined) 4
  let ally := dispatchCreatureAddedToCombat after (vanillaBehaviorRegistry after) 101
  return ally.allies == cs.allies && s.nav.markedCombatHistory.isEmpty == !active &&
    ally.enemies.map (·.currentHp) == (if active then [1,45,1] else [45,45,45]) &&
    (ally.findCreature 4).any (fun c => c.block == 7 && c.maxHp == 50)

private def offer (nav : RunNavigationState) :=
  Expedition.offerMultiplayerRelic env nav {} 1 50 80 2 scroll

private def choose : Except String Bool := do
  let s ← base 0 true
  let o ← offer s.nav
  let (nav,r) ← o.choose env (some 1)
  let some card := o.cards[1]? | throw "missing option"
  return o.cards.map (·.modelId.entry) == ["TAG_TEAM","INTERCEPT","THE_BALL"] &&
    r.owner.deck.map (·.modelId) == [ModelId.mkCard "STRIKE_IRONCLAD",card.modelId] &&
    r.owner.deck.map (·.instanceId) == [1,2] && nav.relicCardHistory.length == 2 &&
    (nav.rngsFor 1).rewards.any (·.counter == 9) && (nav.rngsFor 2).rewards == (s.nav.rngsFor 2).rewards &&
    nav.runState.players[1]? == s.nav.runState.players[1]?

private def skip : Except String Bool := do
  let s ← base 0 true
  let o ← offer s.nav
  let (nav,r) ← o.choose env none
  return r.owner.deck.length == 1 && r.owner.relics.map (·.modelId) == [scroll] &&
    nav.relicCardHistory.length == 3 && !(o.choose env (some 3)).isOk &&
    !(offer (← base 0).nav).isOk && !(offer { s.nav with playerRngs := [] }).isOk &&
    !(obtainRunRelic env.runRelic s.nav 1 scroll).isOk

def allEventRelicWave4B9Tests : List (String × Bool) :=
  [ ("golden_compass_solo_route_and_unknown", compass.toOption == some true)
  , ("golden_compass_multi_shorter_and_expires", shorter.toOption == some true)
  , ("fur_coat_owners_disjoint_reload_and_regenerate", twoCoats.toOption == some true)
  , ("fur_coat_opening_only_hittable_and_history", opening.toOption == some true)
  , ("fur_coat_summon_including_hidden_enemy", (spawn true).toOption == some true)
  , ("fur_coat_unmarked_opening_and_summons", (spawn false).toOption == some true)
  , ("massive_scroll_rewards_draw_choose_and_peer_isolation", choose.toOption == some true)
  , ("massive_scroll_skip_solo_missing_rng_and_invalid_choices", skip.toOption == some true) ]

end Sts2Tests.EventRelicWave4B9Tests
