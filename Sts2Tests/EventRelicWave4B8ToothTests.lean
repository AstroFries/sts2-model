import Sts2Model

namespace Sts2Tests.EventRelicWave4B8ToothTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def strike := "STRIKE_IRONCLAD"
private def stream := Rng.ofSeed 1

private def cards (names : List String) : Except String (List CardInstance) :=
  names.zipIdx.mapM fun (name, i) =>
    (instantiateCard name 1 (i+1)).elim (.error s!"missing {name}") .ok

private def visit (deck : List CardInstance) : Except String Expedition := do
  let p : Player := { playerId := 1, characterId := ironcladCharacterId, creatureId := 101,
                      deck, relics := [{ modelId := ModelId.mkRelic "BING_BONG", rarity := .ancient }] }
  let route : ActMap :=
    { startPoint := ⟨3,0⟩, bossPoint := ⟨3,4⟩
      points := (List.range 4).map fun i => ⟨⟨3,i⟩, if i == 0 then .ancient else .monster, [⟨3,i+1⟩]⟩ }
  let s : Expedition :=
    { currentHp := 70, maxHp := 80, actCount := 3
      nav := { actMap := route, currentCoord := route.startPoint, playerRngs := [(1, { rewards := some stream })]
               runState := { currentActIndex := 1, players := [p], runSeed := 43,
                             rngSet := RunRngSet.fromNativeSeed 43 } } }
  s.enterPael (["PAELS_FLESH", "PAELS_TOOTH", "PAELS_BLOOD"].map ModelId.mkRelic)

private def selection : Except String Bool := do
  let deck ← cards [strike, "ANGER", strike, "DEFEND_IRONCLAD", "BASH", "IRON_WAVE", strike, strike]
  let deck := (deck.modify 6 (·.addKeyword .eternal)).set 7 (← vanillaUpgradeCard deck[7]!)
  let v ← visit deck
  let pick := fun ids => step v (.chooseAncientRelic 1 (some ids))
  let got ← pick [3,5,1,4,2]
  let [p] := got.nav.runState.players | throw "missing owner"
  let some tooth := p.relics.getLast? | throw "missing tooth"
  return !(step v (.chooseAncientRelic 1)).isOk && !(pick [1,2,3,4,7]).isOk &&
    !(pick [1,2,3,4,8]).isOk && !(pick [1,2,3,4,4]).isOk && !(pick [1,2,3,4]).isOk &&
    p.deck == deck.drop 5 && tooth.counter == 5 && tooth.storedCards.map (·.instanceId) == [2,5,4,3,1] &&
    got.nav.playerRngs == v.nav.playerRngs && got.phase == .ancient .settled

private def victory : Except String Bool := do
  let deck ← cards [strike, strike, strike, strike, strike, "THE_SCYTHE", "THE_SCYTHE"]
  let starters ← (deck.take 5).mapM vanillaUpgradeCard
  let a ← Sts2Model.Hook.DeckEnchantment.applyToDeckCard .sharp 2 deck[5]!
  let b ← Sts2Model.Hook.DeckEnchantment.applyToDeckCard .sharp 2 deck[6]!
  -- Seed 1 samples the second copy. Native equality ignores saved damage, so the
  -- first save is removed and the grown copy comes back on both victories.
  let grown := { b with baseDamage := Dec.ofNat 23 }
  let v ← visit (starters ++ [a, grown])
  let got ← step v (.chooseAncientRelic 1)
  let [owner] := got.nav.runState.players | throw "missing owner"
  unless owner.deck == starters && owner.relics.getLast?.any (·.counter == 2) &&
      !(step v (.chooseAncientRelic 1 (some [6,7]))).isOk do return false
  let mut cur ← step got .leaveRoom
  for i in [1:4] do
    let room ← step cur (.enterPoint ⟨3,i⟩ .monster)
    let fight ← step room (.startEncounter {
      id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩
      enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 1, maxHp := 1 }] })
    let some pcs := (fight.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing hand"
    let some attack := pcs.piles.hand.find? (·.modelId == ModelId.mkCard strike) | throw "missing Strike"
    let play := ExpeditionAction.combatInput (.playCard attack.instanceId (some 2))
    if i == 1 && (step { fight with nav.playerRngs := [] } play).isOk then return false
    cur ← step (← step fight play) .leaveRewards
    let [p] := cur.nav.runState.players | throw "missing victor"
    let some tooth := p.relics.getLast? | throw "missing tooth"
    let returned := p.deck.drop 5
    unless tooth.counter == Int.ofNat (2 - i) && tooth.storedCards == (if i == 1 then [grown] else []) &&
        (cur.nav.rngsFor 1).rewards.any (·.counter == min i 2) && returned.length == 2 * min i 2 &&
        (returned.map (·.instanceId)).eraseDups.length == returned.length &&
        returned.all (fun c => c.instanceId > 7 && c.modelId == grown.modelId && c.upgradeLevel == 1 &&
          c.baseDamage == grown.baseDamage && c.enchantment == grown.enchantment) do return false
  return true

def allEventRelicWave4B8ToothTests : List (String × Bool) :=
  [ ("paels_tooth_filtered_removal_stable_save_order", selection.toOption == some true)
  , ("paels_tooth_saved_growth_first_equal_return_and_deck_hooks", victory.toOption == some true) ]

end Sts2Tests.EventRelicWave4B8ToothTests
