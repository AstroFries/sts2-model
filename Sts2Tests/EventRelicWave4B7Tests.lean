import Sts2Model

namespace Sts2Tests.EventRelicWave4B7Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def ids := List.map ModelId.mkRelic
private def streams : PlayerRunRngs :=
  { rewards := some (Rng.ofSeed 67), nonCombatGeneration := some (Rng.ofSeed 813) }

private def base (act : Nat) (items : List String := []) : Except String Expedition := do
  let deck ← (List.range 5).mapM fun i =>
    (instantiateCard "STRIKE_IRONCLAD" 1 (i+1)).elim (.error "missing Strike") .ok
  let relics ← (ids items).mapM fun mid => do
    let b := vanillaRunRelicRegistry mid
    let some rarity := b.rarity | throw s!"missing relic {mid.entry}"
    pure ({ modelId := mid, rarity, counter := b.initialCounter } : RelicInstance)
  let p : Player := { playerId := 1, characterId := ironcladCharacterId, creatureId := 101,
                      deck, relics, potions := [none] }
  let route : ActMap :=
    { startPoint := ⟨3,0⟩, bossPoint := ⟨3,6⟩
      points := (List.range 6).map fun i => ⟨⟨3,i⟩, if i == 0 then .ancient else .monster, [⟨3,i+1⟩]⟩ }
  return { currentHp := 70, maxHp := 80, actCount := 3
           nav := { actMap := route, currentCoord := route.startPoint, playerRngs := [(1, streams)]
                    rarityOdds := { currentValue := 0.4 }
                    runState := { currentActIndex := act, players := [p], runSeed := 43,
                                  rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def seaGlass : Except String Bool := do
  let s ← base 1 ["DINGY_RUG", "BING_BONG"]
  let offers := ids ["SEA_GLASS", "DRIFTWOOD"] ++ [orobasLockedOption]
  let visit ← s.enterResolvedAncient "OROBAS" offers (some silentCharacterId)
  let grid ← step visit (.chooseAncientRelic 0)
  let .relicCardGrid cards _ := grid.phase | throw "missing card grid"
  let done ← step grid (.chooseRelicCards [14,0])
  let skipped ← step grid (.chooseRelicCards [])
  let added := ((← player done).deck.drop 5).map (·.modelId)
  let expected := [cards[14]!.modelId, cards[14]!.modelId, cards[0]!.modelId, cards[0]!.modelId]
  return cards.map (·.rarity) == List.replicate 5 .common ++ List.replicate 5 .uncommon ++ List.replicate 5 .rare &&
    (cards.map (·.modelId)).eraseDups.length == 15 &&
    cards.all (fun c => silentPoolCardIds.contains c.modelId.entry && c.upgradeLevel == 0) &&
    (grid.nav.rngsFor 1).rewards.any (·.counter == 15) && (grid.nav.rngsFor 1).nonCombatGeneration == streams.nonCombatGeneration &&
    !(step grid (.chooseRelicCards [1,1])).isOk && !(step grid (.chooseRelicCards [15])).isOk &&
    added == expected && done.phase == .ancient .settled && (← player skipped).deck.length == 5

private def seaGlassUnlock : Except String Bool := do
  let s ← base 1
  let p ← player s
  let solo := { s with nav.runState.players := [{ p with unlockedEpochIds := some [] }] }
  let offers := ids ["SEA_GLASS", "SAND_CASTLE"] ++ [orobasLockedOption]
  let visit ← solo.enterResolvedAncient "OROBAS" offers (some ironcladCharacterId)
  let grid ← step visit (.chooseAncientRelic 0)
  let .relicCardGrid cards _ := grid.phase | throw "missing fallback grid"
  let all ← step grid (.chooseRelicCards (List.range 15))
  return !(s.enterResolvedAncient "OROBAS" offers).isOk &&
    !(s.enterResolvedAncient "OROBAS" offers (some ironcladCharacterId)).isOk &&
    !(solo.enterResolvedAncient "OROBAS" offers (some silentCharacterId)).isOk &&
    (← player all).deck.length == 20 && cards.all (fun c => ironcladPoolCardIds.contains c.modelId.entry)

private def kaleidoscope : Except String Bool := do
  let s ← base 0
  let offers := ids ["KALEIDOSCOPE", "POMANDER", "CURSED_PEARL"]
  let v ← s.enterResolvedAncient "NEOW" offers
  let got ← step v (.chooseAncientRelic 0)
  let [.independent (.cards a ..) .pending, .independent (.cards b ..) .pending] := got.rewards
    | throw "missing mixed rewards"
  let others := [defectPoolCardIds, foolPoolCardIds, necrobinderPoolCardIds, regentPoolCardIds, silentPoolCardIds]
  let (first, next) := Rng.unstableShuffle others (Rng.ofSeed 813)
  let (second, final) := Rng.unstableShuffle others next
  let inOrder := fun (cards : List CardInstance) (pools : List (List String)) =>
    cards.length == 3 && (cards.zip pools).all fun (c, pool) => pool.contains c.modelId.entry
  let endState ← step (← step (← step got (.chooseCard 0 2)) (.skipReward 1)) .leaveRewards
  let missing := { v with nav.playerRngs := [(1, { streams with nonCombatGeneration := none })] }
  return inOrder a first && inOrder b second && (got.nav.rngsFor 1).nonCombatGeneration == some final &&
    (got.nav.rngsFor 1).rewards.any (·.counter == 18) && got.nav.rarityOdds.currentValue == 0.4 &&
    !(step missing (.chooseAncientRelic 0)).isOk && endState.phase == .ancient .settled &&
    (← player endState).deck.getLast?.any (·.modelId == a[2]!.modelId)

private def prism : Except String Bool := do
  let s ← base 1 ["PRISMATIC_GEM"]
  let p ← player s
  let pool : StandardCombatRewardPools := { cards := [⟨ModelId.mkCard "ANGER", .common, none⟩], potions := [] }
  let run := fun (epochs : List String) => do
    let ready := { s with standardRewardPools := some pool, nav.runState.players := [{ p with unlockedEpochIds := some epochs }] }
    let v ← ready.enterResolvedAncient "OROBAS" (ids ["GLASS_EYE", "RADIANT_PEARL"] ++ [orobasLockedOption])
    step v (.chooseAncientRelic 0)
  let got ← run ["SILENT1_EPOCH"]
  let cards := got.rewards.flatMap fun
    | .independent (.rolledCards xs) _ => xs.map (·.modelId.entry)
    | _ => []
  return !(run []).isOk && cards.length == 15 &&
    cards.all (fun c => c == "ANGER" || silentPoolCardIds.contains c) &&
    !(cards.contains "SNAKEBITE") && (got.nav.rngsFor 1).rewards.any (·.counter == 15)

private def tome : Except String Bool := do
  let s ← base 1
  let p ← player s
  let offers := ids ["BLACK_STAR", "EMPTY_CAGE", "DUSTY_TOME"]
  for (character, card) in [(ironcladCharacterId, "CORRUPTION"), (silentCharacterId, "WRAITH_FORM"),
      (defectCharacterId, "BIASED_COGNITION"), (necrobinderCharacterId, "FORBIDDEN_GRIMOIRE"),
      (regentCharacterId, "THE_SEALED_THRONE"), (foolCharacterId, "LOST_LUTE")] do
    let v ← ({ s with nav.runState.players := [{ p with characterId := character }] } : Expedition).enterResolvedAncient "DARV" offers
    let alt ← step v (.chooseAncientRelic 0)
    let got ← step v (.chooseAncientRelic 2)
    let some added := (← player got).deck.getLast? | throw "missing ancient card"
    unless added.modelId == ModelId.mkCard card && added.upgradeLevel == 1 &&
        (v.nav.rngsFor 1).rewards.any (·.counter == 1) && alt.nav.rngsFor 1 == got.nav.rngsFor 1 &&
        got.nav.rngsFor 1 == v.nav.rngsFor 1 do return false
  return true

private def cape : Except String Bool := do
  let s ← base 2 ["DARKSTONE_PERIAPT"]
  let v ← s.enterResolvedAncient "VAKUU" (ids ["FIDDLE", "DISTINGUISHED_CAPE", "JEWELED_MASK"])
  let got ← step v (.chooseAncientRelic 1)
  let extra := (← player got).deck.drop 5
  let allowed := ["CLUMSY", "DEBT", "DECAY", "DOUBT", "GUILTY", "INJURY", "NORMALITY", "REGRET", "SHAME", "WRITHE"]
  let (some first, rng) := (Rng.ofSeed 813).nextItem allowed | throw "missing first curse"
  let (some second, next) := rng.nextItem (allowed.erase first) | throw "missing second curse"
  return extra.map (·.modelId.entry) == [first, second, "APPARITION", "APPARITION", "APPARITION"] &&
    (extra.map (·.instanceId)).eraseDups.length == 5 && got.maxHp == 92 && got.currentHp == v.currentHp + 12 &&
    got.nav.rngsFor 1 == { streams with nonCombatGeneration := some next }

private def sacrifice : Except String Bool := do
  let s ← base 0
  let p ← player s
  let pick := fun (run : Expedition) => do
    let v ← run.enterResolvedAncient "NEOW" (ids ["ARCANE_SCROLL", "POMANDER", "NEOWS_SACRIFICE"])
    step v (.chooseAncientRelic 2)
  let full ← pick { s with nav.runState.players := [{ p with potions := [some ⟨ModelId.mkPotion "BLOCK_POTION"⟩] }] }
  let blocked ← pick (← base 0 ["SOZU"])
  let got ← pick s
  let guilty := fun (p : Player) => p.deck.find? (·.modelId == ModelId.mkCard "GUILTY")
  unless (← player got).potions == [some ⟨ModelId.mkPotion "AMBERGRIS"⟩] &&
      (← player full).potions == [some ⟨ModelId.mkPotion "BLOCK_POTION"⟩] && (← player blocked).potions == [none] &&
      (guilty (← player full)).isSome && (guilty (← player blocked)).isSome do return false
  let mut cur ← step got .leaveRoom
  for i in [1:6] do
    let room ← step cur (.enterPoint ⟨3,i⟩ .monster)
    let fight ← step room (.startEncounter {
      id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩
      enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 1, maxHp := 1 }] })
    let some pcs := (fight.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing hand"
    let some attack := pcs.piles.hand.find? (·.cardType == .attack) | throw "missing Strike"
    cur ← step (← step fight (.combatInput (.playCard attack.instanceId (some 2)))) .leaveRewards
    let curse := guilty (← player cur)
    if i < 5 then
      unless curse.any (fun c => c.internalData.getNatD InternalKey.guiltyCombats == i) do return false
    else if curse.isSome then return false
  return (← player cur).deck == p.deck

private def wing : Except String Bool := do
  let s ← base 1
  let v ← s.enterPael (ids ["PAELS_FLESH", "PAELS_WING", "PAELS_BLOOD"])
  let got ← step v (.chooseAncientRelic 1)
  let room ← step (← step got .leaveRoom) (.enterPoint ⟨3,1⟩ .monster)
  let some card := instantiateCard "ANGER" 1 0 | throw "missing reward card"
  let rewards : List ExpeditionReward := [.linked [.gold 20, .cards [card]], .independent (.cards [card])]
  let r ← step room (.restoreRewards rewards)
  let first ← step r (.sacrificeCardReward 0 1)
  let missing := { first with nav.playerRngs := [] }
  let second ← step first (.sacrificeCardReward 1)
  let done ← step second .leaveRewards
  let after ← player done
  return !(step r (.sacrificeCardReward 0)).isOk && !(step first (.claimGold 0)).isOk &&
    !(step first (.sacrificeCardReward 0 1)).isOk && !(step missing (.sacrificeCardReward 1)).isOk &&
    first.nav.rngsFor 1 == streams && (done.nav.rngsFor 1).rewards.any (·.counter == 1) &&
    after.relics.map (·.modelId.entry) == ["PAELS_WING", "CIRCLET"] &&
    after.relics.head?.any (·.counter == 2) && after.deck.length == 5

def allEventRelicWave4B7Tests : List (String × Bool) :=
  [ ("sea_glass_rarity_grid_and_ordered_subset", seaGlass.toOption == some true)
  , ("sea_glass_resolved_character_and_only_class_fallback", seaGlassUnlock.toOption == some true)
  , ("kaleidoscope_other_class_order_and_split_streams", kaleidoscope.toOption == some true)
  , ("prismatic_gem_unlocked_classes_and_card_epochs", prism.toOption == some true)
  , ("dusty_tome_all_classes_consume_at_display", tome.toOption == some true)
  , ("distinguished_cape_curses_then_apparitions", cape.toOption == some true)
  , ("neows_sacrifice_procurement_and_fifth_combat_expiry", sacrifice.toOption == some true)
  , ("paels_wing_linked_reward_sacrifice_and_relic", wing.toOption == some true) ]

end Sts2Tests.EventRelicWave4B7Tests
