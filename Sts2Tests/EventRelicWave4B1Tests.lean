import Sts2Model

namespace Sts2Tests.EventRelicWave4B1Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Command

private def start : MapCoord := ⟨3, 0⟩
private def route : ActMap :=
  { startPoint := start, bossPoint := ⟨4,1⟩, secondBossPoint := some ⟨4,2⟩
    points := [⟨start, .ancient, [⟨1,1⟩, ⟨2,1⟩, ⟨3,1⟩, ⟨4,1⟩]⟩,
      ⟨⟨1,1⟩, .restSite, [⟨3,2⟩]⟩, ⟨⟨2,1⟩, .elite, []⟩,
      ⟨⟨4,1⟩, .boss, [⟨4,2⟩]⟩, ⟨⟨4,2⟩, .boss, []⟩] ++
      (List.range 6).map fun i => ⟨⟨3,i+1⟩, .monster, if i == 5 then [] else [⟨3,i+2⟩]⟩ }

private def initial (card : String := "SLICE") (relics : List RelicInstance := []) : Except String Expedition := do
  let deck ← (List.range 15).mapM fun i =>
    (instantiateCard card 1 (i+1)).elim (.error s!"missing card {card}") .ok
  let p : Player := { playerId := 1, creatureId := 101, characterId := ModelId.mkCharacter "SILENT", deck, relics }
  return { currentHp := 40, maxHp := 80, actCount := 3
         , nav := { actMap := route, currentCoord := start
                  , runState := { runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43, gold := 99
                                , currentActIndex := 2, players := [p] } } }

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def event (ids : List String) (card : String := "SLICE") : Except String Expedition := do
  let room ← step (← initial card) (.enterPoint start .event)
  let picked ← ids.foldlM (fun s id => step s (.obtainRelic (ModelId.mkRelic id))) room
  step picked .leaveRoom

private def choose (s : Expedition) (id : String) (entries : List String) (slot : Nat) : Except String Expedition := do
  let visit ← s.enterResolvedAncient id (entries.map ModelId.mkRelic)
  step (← step visit (.chooseAncientRelic slot)) .leaveRoom

private def tanx (s : Expedition) (slot : Nat) := choose s "TANX" ["CROSSBOW", "IRON_CLUB", "THROWING_AXE"] slot
private def darv (s : Expedition) (slot : Nat) := choose s "DARV" ["VELVET_CHOKER", "SNECKO_EYE", "BLACK_STAR"] slot

private def fight (s : Expedition) (hp : Nat := 90) (kind : RoomType := .monster) (pair : Bool := false) :
    Except String Expedition := do
  let col := if kind == .boss then 4 else if kind == .elite then 2 else 3
  let room ← step s (.enterPoint ⟨col, s.nav.visited.length⟩ kind)
  let enemy (id : CreatureId) : Creature :=
    { id, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := hp, maxHp := hp }
  step room (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩
                             , enemies := if pair then [enemy 2, enemy 3] else [enemy 2] })

private def battle (s : Expedition) : Except String CombatState := s.combat.elim (.error "missing combat") .ok
private def creature (s : Expedition) (id : CreatureId) : Except String Creature := do
  ((← battle s).findCreature id).elim (.error "missing creature") .ok
private def hero (s : Expedition) : Except String PlayerCombatState := do
  let some pcs := ((← battle s).findPlayer 1).bind (·.combatState) | throw "missing player"
  return pcs
private def play (s : Expedition) (target : Option CreatureId := some 2) : Except String Expedition := do
  let some c := (← hero s).piles.hand.head? | throw "empty hand"
  step s (.combatInput (.playCard c.instanceId target))
private def next (s : Expedition) := step s (.combatInput .endTurn)
private def win (s : Expedition) : Except String Expedition := do
  step (← play s) .leaveRewards

private def robesAndPoison : Except String Bool := do
  let s ← event ["BATH_ROBES", "ROYAL_POISON"]
  let normal ← fight s
  let boss ← fight s 6 .boss
  let second ← fight (← win boss) 6 .boss
  return (← creature normal 101).currentHp == 36 && (← creature (← next normal) 101).currentHp == 36 &&
    (← creature boss 101).currentHp == 76 && (← creature second 101).currentHp == 72

private def mushroom : Except String Bool := do
  let s ← event ["BIG_MUSHROOM"]
  let first ← fight s
  return s.maxHp == 100 && s.currentHp == 60 && (← hero first).piles.hand.length == 3 &&
    (← hero (← next first)).piles.hand.length == 5

private def cheese : Except String Bool := do
  let s ← event ["FAKE_MANGO", "CHOSEN_CHEESE"]
  let done ← win (← fight s 6)
  return s.maxHp == 83 && s.currentHp == 43 && done.maxHp == 84 && done.currentHp == 44

private def boneTea : Except String Bool := do
  let first ← fight (← event ["BONE_TEA"]) 9
  let opening := (← hero first).piles.hand
  let second ← fight (← win first)
  return opening.length == 5 && opening.all (·.upgradeLevel == 1) &&
    (← hero second).piles.hand.all (·.upgradeLevel == 0)

private def emberAndJade : Except String Bool := do
  let mut s ← event ["EMBER_TEA", "SWORD_OF_JADE"]
  for _ in [:5] do
    let f ← fight s 11
    unless (← creature f 101).getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 5 do return false
    s ← win f
  let sixth ← fight s
  return (← creature sixth 101).getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 3

private def flower : Except String Bool := do
  let mut s ← event ["FAKE_HAPPY_FLOWER"]
  for expected in [3, 3, 3, 3, 4, 3] do
    let f ← fight s 6
    unless (← hero f).energy == expected do return false
    s ← win f
  return true

private def teaSet : Except String Bool := do
  let s ← event ["FAKE_VENERABLE_TEA_SET"]
  let rest ← step s (.enterPoint ⟨1,1⟩ .restSite)
  let first ← fight (← step rest .leaveRoom)
  return (← hero (← fight s)).energy == 3 && (← hero first).energy == 4 && (← hero (← next first)).energy == 3

private def collar : Except String Bool := do
  let s ← event ["TORMENTOUS_COLLAR"]
  let weak := ModelId.mkPower "WEAK_POWER"
  let elite ← fight s 90 .elite true
  return !(← creature (← fight s) 2).hasPower weak && (← creature elite 2).getPowerAmount weak == 2 &&
    (← creature elite 3).getPowerAmount weak == 2 && (← creature (← next elite) 2).getPowerAmount weak == 1

private def wisp : Except String Bool := do
  let f ← fight (← event ["LOST_WISP", "SWORD_OF_JADE"] "INFLAME") 90 .monster true
  let played ← play f none
  return (← creature played 2).currentHp == 82 && (← creature played 3).currentHp == 82

private def struggles : Except String Bool := do
  let f ← fight (← event ["MR_STRUGGLES"]) 90 .monster true
  let third ← next (← next f)
  return (← creature f 2).currentHp == 89 && (← creature third 2).currentHp == 84 &&
    (← creature third 3).currentHp == 84

private def axeAndWind : Except String Bool := do
  let s ← initial "SLICE" [{ modelId := ModelId.mkRelic "DAUGHTER_OF_THE_WIND", rarity := .event }]
  let first ← play (← fight (← tanx s 2) 18)
  let second ← fight (← win first)
  let repeated ← play second
  return (← creature first 2).currentHp == 6 && (← creature first 101).block == 2 &&
    (← creature repeated 2).currentHp == 78 && (← creature repeated 101).block == 2

private def ironClub : Except String Bool := do
  let first ← fight (← tanx (← initial) 1) 18
  let two ← play (← play first)
  let second ← fight (← win two)
  let fourth ← play second
  return (← hero two).piles.hand.length == 3 && (← hero fourth).piles.hand.length == 5 &&
    (← hero (← play fourth)).piles.hand.length == 4

private def velvet : Except String Bool := do
  let s ← initial "SLICE" [{ modelId := ModelId.mkRelic "RING_OF_THE_SNAKE", rarity := .starter }]
  let f ← fight (← darv s 0)
  let mut six := f
  for _ in [:6] do six ← play six
  let fresh ← next six
  return (← hero f).energy == 4 && (← hero six).piles.hand.length == 1 &&
    !(play six).isOk && (← creature (← play fresh) 2).currentHp == 48

private def snecko : Except String Bool := do
  let base ← initial
  let s ← darv base 1
  let f ← fight s
  let cs ← battle f
  return s.nav.runState.rngSet == base.nav.runState.rngSet && (← hero f).piles.hand.length == 7 &&
    (← creature f 101).hasPower (ModelId.mkPower "CONFUSED_POWER") &&
    cs.combatEnergyCostsRng.any (·.counter == base.nav.runState.rngSet.combatEnergyCosts.counter + 7)

private def crossbow : Except String Bool := do
  let s ← tanx (← initial) 0
  let [p] := s.nav.runState.players | throw "missing owner"
  let attacks := vanillaCombatCardPool lookupCardDef .character p false (.cardType .attack)
  let mut rng := s.nav.runState.rngSet.combatCardGeneration
  let first ← fight s
  for f in [first, ← next first] do
    let cs ← battle f
    let (picked, advanced) := Rng.takeRandom attacks 1 rng
    let [card] := (← hero f).piles.hand.filter (·.deckVersionId.isNone) | return false
    unless picked == [card.modelId.entry] && card.cardType == .attack &&
        effectiveEnergyCost cs (vanillaBehaviorRegistry cs) card == 0 && cs.combatCardGenerationRng == some advanced do
      return false
    rng := advanced
  return true

private def signet : Except String Bool := do
  let takeRing := fun s => choose s "NONUPEIPE" ["GLITTER", "SIGNET_RING", "FUR_COAT"] 1
  let plain ← takeRing (← initial)
  let blocked ← takeRing (← initial "SLICE" [{ modelId := ModelId.mkRelic "ECTOPLASM", rarity := .ancient }])
  return plain.nav.runState.gold == 987 && blocked.nav.runState.gold == 99

def allEventRelicWave4B1Tests : List (String × Bool) :=
  [ ("bath_robes_double_boss_and_royal_poison", robesAndPoison.toOption == some true)
  , ("big_mushroom_hp_and_opening", mushroom.toOption == some true)
  , ("fake_mango_and_chosen_cheese", cheese.toOption == some true)
  , ("bone_tea_only_first_combat_hand", boneTea.toOption == some true)
  , ("ember_tea_expires_but_jade_persists", emberAndJade.toOption == some true)
  , ("fake_flower_fifth_turn_across_rooms", flower.toOption == some true)
  , ("fake_tea_set_rest_charge", teaSet.toOption == some true)
  , ("tormentous_collar_elite_only", collar.toOption == some true)
  , ("lost_wisp_unpowered_all_enemies", wisp.toOption == some true)
  , ("mr_struggles_turn_scaling", struggles.toOption == some true)
  , ("throwing_axe_replays_trigger_daughter", axeAndWind.toOption == some true)
  , ("iron_club_fourth_play_across_rooms", ironClub.toOption == some true)
  , ("velvet_choker_six_plays_then_reset", velvet.toOption == some true)
  , ("snecko_eye_ancient_to_first_draw", snecko.toOption == some true)
  , ("crossbow_generation_on_both_turns", crossbow.toOption == some true)
  , ("signet_ring_obeys_ectoplasm", signet.toOption == some true) ]

end Sts2Tests.EventRelicWave4B1Tests
