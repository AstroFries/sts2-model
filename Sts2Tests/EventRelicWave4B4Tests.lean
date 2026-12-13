import Sts2Model

namespace Sts2Tests.EventRelicWave4B4Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content

private def point (row : Nat) : MapCoord := ⟨3,row⟩
private def path (kind : MapPointType) : ActMap :=
  { startPoint := point 0, bossPoint := point 6
    points := ⟨point 0, .ancient, [point 1]⟩ :: (List.range 6).map fun i =>
      ⟨point (i+1), kind, if i < 5 then [point (i+2)] else []⟩ }
private def potion (id : String) : Option PotionInstance := some ⟨ModelId.mkPotion id⟩
private def potions (rarity : PotionRewardRarity) (ids : List String) : List RewardPotionCandidate :=
  ids.map fun id => ⟨ModelId.mkPotion id, rarity⟩
private def batchPool :=
  potions .common ["FIRE_POTION", "ENERGY_POTION", "BLOCK_POTION", "FLEX_POTION"] ++
  potions .uncommon ["FORTIFIER", "FYSH_OIL", "GAMBLERS_BREW", "LIQUID_BRONZE"] ++
  potions .rare ["FAIRY_IN_A_BOTTLE", "FRUIT_JUICE", "ENTROPIC_BREW", "LIQUID_MEMORIES"]
private def pool : StandardCombatRewardPools :=
  let group := fun (rarity : CardRarity) (ids : List String) => ids.map fun id =>
    ({ modelId := ModelId.mkCard id, rarity } : RewardCardCandidate)
  { potions := potions .common ["FIRE_POTION"] ++ potions .uncommon ["CUNNING_POTION"] ++ potions .rare ["BEETLE_JUICE"]
    cards := group .common ["ANGER", "BODY_SLAM", "HEADBUTT"] ++
      group .uncommon ["INFLAME", "BATTLE_TRANCE", "FLAME_BARRIER"] ++ group .rare ["BARRICADE", "DEMON_FORM", "IMPERVIOUS"] }
private def rewardStream := Rng.ofSeed 67
private def nonCombat := Rng.ofSeed 813
private def streams : PlayerRunRngs := { rewards := some rewardStream, nonCombatGeneration := some nonCombat }
private def after (r : Rng) (n : Nat) := (List.range n).foldl (fun acc _ => acc.nextULong.2) r
private def bag : RelicGrabBag :=
  { rare := ["MANGO", "GIRYA", "SHOVEL", "MOLTEN_EGG", "TOXIC_EGG"].map ModelId.mkRelic }
private def base (act : Nat) (kind : MapPointType := .monster)
    (slots : List (Option PotionInstance) := [none, none, none]) : Except String Expedition := do
  let some strike := instantiateCard "STRIKE_IRONCLAD" 1 1 | throw "missing strike"
  let p : Player := { playerId := 1, characterId := ironcladCharacterId, creatureId := 101, deck := [strike], potions := slots }
  return { currentHp := 30, maxHp := 80, actCount := 3, standardRewardPools := some pool, personalRelicBag := some bag
           nav := { actMap := path kind, currentCoord := point 0, grabBag := bag, playerRngs := [(1, streams)]
                    rarityOdds := { currentValue := 0.4 }
                    runState := { currentActIndex := act, players := [p], runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43 } } }
private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p
private def choose (s : Expedition) (name : String) (offers : List String) (i : Nat) := do
  step (← s.enterResolvedAncient name (offers.map ModelId.mkRelic)) (.chooseAncientRelic i)
private def neow (s : Expedition) (id : String) := choose s "NEOW" [id, "POMANDER", "CURSED_PEARL"] 0
private def event (s : Expedition) (items : List String) : Except String Expedition := do
  let room ← step s (.enterPoint (point 0) .event)
  items.foldlM (fun acc id => step acc (.obtainRelic (ModelId.mkRelic id))) room
private def finish (s : Expedition) : Except String Expedition := do
  let mut acc := s
  for r in s.rewards, i in [:s.rewards.length] do
    if r.status == .pending then acc ← step acc (.skipReward i)
  step acc .leaveRewards
private def fight (s : Expedition) (room : RoomType := .monster) : Except String Expedition := do
  let entered ← step s (.enterPoint (point (s.nav.currentCoord.row + 1)) room)
  let enemy : Creature := { id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 5, maxHp := 5 }
  step entered (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [enemy] })
private def win (s : Expedition) : Except String Expedition := do
  let some pcs := (s.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing combat player"
  let some c := pcs.piles.hand.head? | throw "missing attack"
  step s (.combatInput (.playCard c.instanceId (some 2)))
private def drops (s : Expedition) := s.rewards.filterMap fun
  | .independent (.relic mid) _ => some mid.entry
  | _ => none

private def alchemical : Except String Bool := do
  let slots := [none, potion "BLOCK_POTION", none]
  let s ← base 1 (slots := slots)
  let v ← s.enterResolvedAncient "OROBAS" [ModelId.mkRelic "GLASS_EYE", ModelId.mkRelic "ALCHEMICAL_COFFER", orobasLockedOption]
  let result ← step { v with standardRewardPools := some { pool with potions := batchPool } } (.chooseAncientRelic 1)
  let inventory := (← player result).potions
  let fresh := (inventory.drop 3).filterMap (·.map (·.modelId))
  return inventory.take 3 == slots && fresh.eraseDups.length == 4 && inventory.length == 7 &&
    result.nav.rngsFor 1 == { streams with nonCombatGeneration := some (after nonCombat 8) } &&
    result.nav.runState.rngSet == s.nav.runState.rngSet

private def holster : Except String Bool := do
  let existing := potion "FIRE_POTION"
  let take := fun (slots : List (Option PotionInstance)) => do
    let s ← base 0 (slots := slots)
    neow { s with standardRewardPools := some { pool with potions := batchPool } } "PHIAL_HOLSTER"
  let openSlots ← take [none, existing, none]
  let full ← take [existing, existing]
  let [some first, old, some second, none] := (← player openSlots).potions | throw "wrong slot order"
  return old == existing && first != second && (← player full).potions == [existing, existing, some first] &&
    full.nav.rngsFor 1 == openSlots.nav.rngsFor 1 && full.nav.rngsFor 1 == { streams with nonCombatGeneration := some (after nonCombat 4) }

private def missingStreams : Except String Bool := do
  let s ← base 0
  let noPools := { s with standardRewardPools := none }
  let noStreams := { s with nav.playerRngs := [] }
  let invalid := { s with standardRewardPools := some { pool with potions := batchPool ++ batchPool } }
  return !(neow noPools "PHIAL_HOLSTER").isOk && !(neow noStreams "PHIAL_HOLSTER").isOk &&
    !(neow invalid "PHIAL_HOLSTER").isOk && !(neow noStreams "SMALL_CAPSULE").isOk &&
    !(neow noPools "LOST_COFFER").isOk && !(neow noStreams "LOST_COFFER").isOk &&
    !(rollDistinctPotions pool.potions 4 nonCombat).isOk

private def frond : Except String Bool := do
  let s ← base 2 (slots := [none, potion "BLOCK_POTION", none, none, none])
  let taken ← choose s "NONUPEIPE" ["DELICATE_FROND", "LOOMING_FRUIT", "GLITTER"] 0
  let first ← win (← fight (← step taken .leaveRoom))
  let inv := (← player first).potions
  let second ← win (← fight (← finish first))
  return inv[1]? == some (potion "BLOCK_POTION") && inv.all (·.isSome) && inv.eraseDups.length < 5 &&
    (first.nav.rngsFor 1).nonCombatGeneration == some (after nonCombat 8) &&
    (← player second).potions == inv && (second.nav.rngsFor 1).nonCombatGeneration == some (after nonCombat 8)

private def sozu : Except String Bool := do
  let s ← base 1
  let darv ← choose s "DARV" ["SOZU", "BLACK_STAR", "EMPTY_CAGE"] 0
  let p ← player darv
  let both ← event { s with nav.runState.players := [p] } ["DELICATE_FROND"]
  let combat ← fight (← step both .leaveRoom)
  let some hero := combat.combat.bind (·.findPlayer 1) | throw "missing hero"
  let won ← win combat
  let onMap ← finish won
  let next ← base 0
  let blocked ← neow { next with nav.runState.players := [p], standardRewardPools := some { pool with potions := batchPool } } "PHIAL_HOLSTER"
  return hero.combatState.any (·.energy == 4) && hero.potions == p.potions && (← player won).potions == p.potions &&
    (onMap.nav.rngsFor 1).nonCombatGeneration == some (after nonCombat 2) &&
    (← player blocked).potions == p.potions ++ [none] && (blocked.nav.rngsFor 1).nonCombatGeneration == some (after nonCombat 4)

private def lostCoffer : Except String Bool := do
  let s ← base 0
  let offered ← neow s "LOST_COFFER"
  let [.independent (.potion mid) .pending, .independent (.rolledCards choices) .pending] := offered.rewards | throw "wrong offer order"
  let (expected, next) ← rollPotionCandidate pool.potions (after rewardStream 9)
  let zero := { s with nav.rarityOdds.currentValue := 0 }
  let again ← neow zero "LOST_COFFER"
  let picked ← step (← step offered (.chooseCard 1 0)) (.claimPotion 0)
  let done ← step picked .leaveRewards
  return choices.length == 3 && again.rewards == offered.rewards && offered.nav.rarityOdds == s.nav.rarityOdds &&
    mid == expected.modelId && offered.nav.rngsFor 1 == { streams with rewards := some next } && !(step offered .leaveRewards).isOk &&
    (← player done).potions == [some ⟨mid⟩, none, none] && (← player done).deck.length == 2 &&
    done.phase == .ancient .settled && !(step done (.chooseAncientRelic 0)).isOk && (← step done .leaveRoom).phase == .map

private def capsule : Except String Bool := do
  let s ← base 0
  let offered ← neow { s with standardRewardPools := none } "SMALL_CAPSULE"
  let skipped ← finish offered
  let picked ← step (← step offered (.claimRelic 0)) .leaveRewards
  return drops offered == ["MANGO"] && skipped.nav.grabBag.rare == bag.rare.drop 1 &&
    skipped.personalRelicBag == some skipped.nav.grabBag && skipped.maxHp == 80 && picked.maxHp == 94 &&
    picked.personalRelicBag == skipped.personalRelicBag && picked.nav.rngsFor 1 == { streams with rewards := some rewardStream.nextULong.2 }

private def rest : Except String Bool := do
  let s ← event (← base 0 .restSite) ["DREAM_CATCHER", "TINY_MAILBOX"]
  let room ← step (← step s .leaveRoom) (.enterPoint (point 1) .restSite)
  let offered ← step room .restHeal
  let [.independent (.potion a) _, .independent (.potion b) _, .independent (.rolledCards cards) _] := offered.rewards | throw "wrong rest offers"
  let (expected, odds, rng) ← rollStandardCombatCards lookupCardUpgrade pool.cards 0 .regularEncounter room.nav.rarityOdds rewardStream
  let (first, r) ← rollPotionCandidate pool.potions rng
  let (second, last) ← rollPotionCandidate pool.potions r
  let done ← finish offered
  return done.currentHp == 54 && cards == expected && a == first.modelId && b == second.modelId &&
    done.nav.rarityOdds == odds && odds != room.nav.rarityOdds && (done.nav.rngsFor 1).rewards == some last &&
    done.phase == .room && done.nav.runState.currentRoom == .restSite && !(step done .restHeal).isOk

private def blackStar : Except String Bool := do
  let s ← base 1 .elite
  let prepared ← choose s "DARV" ["SOZU", "BLACK_STAR", "EMPTY_CAGE"] 1
  let won ← win (← fight (← step prepared .leaveRoom) .elite)
  let plain ← win (← fight (← step (← event s []) .leaveRoom) .elite)
  let some original := (plain.nav.rngsFor 1).rewards | throw "missing rewards"
  let some (.independent (.rolledCards _) _) := won.rewards.getLast? | throw "cards should follow relics"
  return drops won == ["MANGO", "GIRYA"] && drops plain == ["MANGO"] &&
    won.nav.grabBag.rare == bag.rare.drop 2 && won.personalRelicBag == some won.nav.grabBag &&
    (won.nav.rngsFor 1).rewards == some original.nextULong.2

private def lavaRock : Except String Bool := do
  let first ← win (← fight (← step (← neow (← base 0 .boss) "LAVA_ROCK") .leaveRoom) .boss)
  let second ← win (← fight (← finish first) .boss)
  let other ← win (← fight (← step (← event (← base 1 .boss) ["LAVA_ROCK"]) .leaveRoom) .boss)
  return drops first == ["MANGO", "GIRYA"] && (drops second).isEmpty && (drops other).isEmpty &&
    second.personalRelicBag == first.personalRelicBag

private def ticket : Except String Bool := do
  let s ← base 0
  let mut current ← step (← event { s with standardRewardPools := none } ["WONGOS_MYSTERY_TICKET"]) .leaveRoom
  for i in [:6] do
    let won ← win (← fight current)
    let [ticket] := (← player won).relics | throw "missing ticket"
    unless ticket.counter == Int.ofNat (4-i) && drops won == (if i == 4 then ["MANGO", "GIRYA", "SHOVEL"] else []) do return false
    current ← finish won
  return (current.nav.rngsFor 1).rewards == some (after rewardStream 3) && current.nav.grabBag.rare == bag.rare.drop 3

private def sword : Except String Bool := do
  let s ← base 0 .elite
  let held ← event { s with standardRewardPools := none } ["THE_BOOT", "SWORD_OF_STONE", "DREAM_CATCHER"]
  let mut current ← step held .leaveRoom
  for i in [:5] do
    let won ← win (← fight current .elite)
    let [left, weapon, right] := (← player won).relics | throw "wrong replacement slot"
    unless left.modelId.entry == "THE_BOOT" && right.modelId.entry == "DREAM_CATCHER" do return false
    if i < 4 then
      unless weapon.modelId.entry == "SWORD_OF_STONE" && weapon.counter == Int.ofNat (i+1) do return false
    else unless weapon.modelId.entry == "SWORD_OF_JADE" && weapon.rarity == .event do return false
    current ← finish won
  return current.nav.rngsFor 1 == streams

def allEventRelicWave4B4Tests : List (String × Bool) :=
  [ ("alchemical_coffer_new_slots_distinct", alchemical.toOption == some true)
  , ("phial_holster_holes_and_overflow", holster.toOption == some true)
  , ("custom_grants_missing_stream_or_pool", missingStreams.toOption == some true)
  , ("delicate_frond_repeated_draws_and_full_inventory", frond.toOption == some true)
  , ("sozu_refuses_single_and_batch_procurement", sozu.toOption == some true)
  , ("lost_coffer_base_odds_and_display_order", lostCoffer.toOption == some true)
  , ("small_capsule_skip_and_take_consume_same_pick", capsule.toOption == some true)
  , ("dream_catcher_mailbox_population_order", rest.toOption == some true)
  , ("black_star_extra_elite_front_pull", blackStar.toOption == some true)
  , ("lava_rock_first_act_once", lavaRock.toOption == some true)
  , ("wongos_ticket_fifth_combat_only", ticket.toOption == some true)
  , ("sword_of_stone_fifth_elite_replacement", sword.toOption == some true) ]

end Sts2Tests.EventRelicWave4B4Tests
