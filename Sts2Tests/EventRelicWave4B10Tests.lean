import Sts2Model
import Sts2Tests.Fixtures.MerchantSampling

namespace Sts2Tests.EventRelicWave4B10Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content
open Sts2Tests.Fixtures.MerchantSampling (pool bags)

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def owner (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing owner"
  return p
private def stock (s : Expedition) : Except String RolledMerchantStock :=
  (s.merchantStock.bind (·.native)).elim (.error "missing shop") .ok

private def shop (extra : List String := []) (slots : Nat := 3) : Except String Expedition := do
  let some strike := instantiateCard "STRIKE_SILENT" 1 1 | throw "missing strike"
  let relics ← extra.mapM fun id => do
    let mid := ModelId.mkRelic id
    let some rarity := (vanillaRunRelicRegistry mid).rarity | throw "unknown test relic"
    return ({ modelId := mid, rarity } : RelicInstance)
  let p : Player := { playerId := 1, characterId := silentCharacterId, creatureId := 101, deck := [strike],
                      relics, potions := List.replicate slots none }
  let s : Expedition :=
    { currentHp := 23, maxHp := 70, actCount := 3, personalRelicBag := some bags
      standardRewardPools := some { potions := pool.potions, cards := pool.colored.map (·.candidate) }
      nav := { actMap := linearActMap [.shop,.shop], currentCoord := ⟨3,0⟩, grabBag := bags
               playerRngs := [(1, { shops := some (Rng.ofSeed 0), rewards := some (Rng.ofSeed 67) })]
               runState := { currentActIndex := 2, players := [p], gold := 0 } } }
  let visit ← s.enterResolvedAncient "VAKUU" (["FIDDLE","PRESERVED_FOG","LORDS_PARASOL"].map ModelId.mkRelic)
  let ready ← step (← step visit (.chooseAncientRelic 2)) .leaveRoom
  step ready (.enterPoint ⟨3,1⟩ .shop)

private def openWith (s : Expedition) (name : String) : Except String Expedition := do
  let id := ModelId.mkRelic name
  let bag := { bags with shop := [id] }
  let rules := pool.relicRules ++ [⟨id,200,true,true⟩]
  step { s with personalRelicBag := some bag, nav.grabBag := bag }
    (.stockNativeMerchant { pool with relicRules := rules })

private def ordered : Except String Bool := do
  let s ← shop
  let batch ← step s (.stockNativeMerchant pool)
  let p ← owner batch
  let endStock ← stock batch
  return p.deck.map (·.modelId.entry) ==
      ["STRIKE_SILENT","DAGGER_SPRAY","DAGGER_THROW","ACROBATICS","DEADLY_POISON","AFTERIMAGE",
       "FLASH_OF_STEEL","HAND_OF_GREED"] &&
    p.relics.map (·.modelId.entry) == ["LORDS_PARASOL","ORICHALCUM","WHITE_BEAST_STATUE","WING_CHARM"] &&
    p.potions.filterMap (fun v => v.map (·.modelId.entry)) == ["POISON_POTION","VULNERABLE_POTION","BLOCK_POTION"] &&
    batch.nav.runState.gold == 0 && endStock.cards.all Option.isNone &&
    endStock.relics.all Option.isNone && endStock.potions.all Option.isNone &&
    (batch.nav.rngsFor 1).shops.any (·.counter == 42) && (batch.nav.rngsFor 1).rewards == (s.nav.rngsFor 1).rewards

private def removal : Except String Bool := do
  let s ← shop ["MAW_BANK"]
  let some card := instantiateCard "BACKFLIP" 1 0 | throw "missing backflip"
  let batch ← step s (.stockMerchant [⟨card,999⟩])
  let some last := (← owner batch).deck.getLast? | throw "no acquired card"
  let done ← step batch (.removeMerchantCard last.instanceId)
  let again ← step (← step done .leaveRoom) (.enterPoint ⟨3,2⟩ .shop)
  let repeatShop ← step again (.stockMerchant [])
  return !(step s .leaveRoom).isOk && batch.phase == .merchantRemoval && !(step batch .leaveRoom).isOk &&
    !(step batch (.removeMerchantCard 42)).isOk && !(step done (.removeMerchantCard 1)).isOk &&
    done.shopRemovals == 1 && (← owner done).deck == (← owner s).deck &&
    done.nav.runState.gold == s.nav.runState.gold && again.nav.runState.gold == done.nav.runState.gold + 12 &&
    repeatShop.phase == .merchantRemoval && (← step repeatShop (.removeMerchantCard 1)).shopRemovals == 2

private def limited : Except String Bool := do
  let one ← openWith (← shop [] 1) "THE_ABACUS"
  let forbidden ← openWith (← shop ["SOZU"]) "BRIMSTONE"
  return (← stock one).potions.map Option.isSome == [false,true,true] &&
    (← owner one).potions.any Option.isSome && (← stock forbidden).potions.all Option.isSome &&
    (← owner forbidden).potions.all Option.isNone && forbidden.phase == .merchantRemoval

private def mirror : Except String Bool := do
  let paused ← openWith (← shop) "DOLLYS_MIRROR"
  let some last := (← owner paused).deck.getLast? | throw "missing target"
  let done ← step paused (.buyMerchantRelic 2 (some [last.instanceId]))
  let p ← owner done
  return paused.phase == .merchantRelicSelection 2 && (← stock paused).potions.all Option.isSome &&
    !(step paused (.buyMerchantRelic 1 (some [1]))).isOk && !(step paused .leaveRoom).isOk &&
    !(step paused (.buyMerchantRelic 2)).isOk && p.deck.length == 9 &&
    p.deck.getLast?.any (fun c => c.modelId == last.modelId && c.instanceId != last.instanceId) &&
    done.phase == .merchantRemoval && (← stock done).potions.all Option.isNone

private def enchant : Except String Bool := do
  let pending ← openWith (← shop) "GNARLED_HAMMER"
  let done ← step pending (.buyMerchantRelic 2 (some [1,1000]))
  let deck := (← owner done).deck
  return !(step pending (.buyMerchantRelic 2 (some [1,1]))).isOk &&
    deck.filterMap (fun c => c.enchantment.map (fun e => (c.instanceId,e.amount))) == [(1,3),(1000,3)] &&
    (← step done (.removeMerchantCard 1000)).shopRemovals == 1

private def nested : Except String Bool := do
  let pending ← openWith (← shop) "CAULDRON"
  let mut settled := pending
  for i in [:5] do settled ← step settled (.skipReward i)
  let done ← step settled .leaveRewards
  return pending.phase == .rewards && !(step pending .leaveRewards).isOk &&
    (← stock pending).potions.all Option.isSome && pending.resumeMerchantSlot == some 3 &&
    (← stock done).potions.all Option.isNone && done.resumeMerchantSlot.isNone &&
    done.phase == .merchantRemoval && (done.nav.rngsFor 1).rewards.any (·.counter == 10)

private def refill : Except String Bool := do
  let done ← step (← shop ["THE_COURIER"]) (.stockNativeMerchant pool)
  let inventory ← stock done
  return inventory.cards.any Option.isSome && inventory.potions.all Option.isSome &&
    (← owner done).deck.length == 8 && (← owner done).relics.length == 5 &&
    done.nav.runState.gold == 0 && (done.nav.rngsFor 1).shops.any (·.counter > 42)

private def rejected : Except String Bool := do
  let s ← shop
  let bad := { s with nav.playerRngs := [] }
  return !(step bad (.stockNativeMerchant pool)).isOk && !(openWith s "UNKNOWN_SHOP_RELIC").isOk &&
    !(openWith s "ROYAL_STAMP" >>= fun paused => step paused (.buyMerchantRelic 2 (some [1]))).isOk &&
    (← owner s).deck.length == 1 && s.shopRemovals == 0 && (s.nav.rngsFor 1).shops.any (·.counter == 0)

def allEventRelicWave4B10Tests : List (String × Bool) :=
  [ ("parasol_native_inventory_in_order", ordered.toOption == some true)
  , ("parasol_forced_removal_maw_bank_and_second_shop", removal.toOption == some true)
  , ("parasol_limited_belt_and_sozu", limited.toOption == some true)
  , ("parasol_mirror_selects_a_new_purchase", mirror.toOption == some true)
  , ("parasol_optional_enchantment_then_removal", enchant.toOption == some true)
  , ("parasol_cauldron_resumes_before_potions", nested.toOption == some true)
  , ("parasol_courier_only_original_slots", refill.toOption == some true)
  , ("parasol_rejects_missing_streams_and_unknown_stock", rejected.toOption == some true) ]

end Sts2Tests.EventRelicWave4B10Tests
