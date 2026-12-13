import Sts2Tests.SilentHarness
import Sts2Tests.Fixtures.MerchantSampling

namespace Sts2Tests.Fixtures.NativeMerchantFixture

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Combat Sts2Model.Content
open Sts2Tests.SilentHarness (ActPlan makeCard reset resetNative step)
open Sts2Tests.Fixtures.MerchantSampling (bags)

private def pool : StandardMerchantPools :=
  let source := MerchantSampling.pool
  let attachTemplate (c : MerchantCardCandidate) :=
    let template := (makeCard c.candidate.modelId.entry).toOption.map fun card =>
      { card with isCanonical := true }
    { c with candidate.template := template }
  { source with colored := source.colored.map attachTemplate, colorless := source.colorless.map attachTemplate }

private def env := vanillaEffectEnv
private def go (s : Expedition) (a : ExpeditionAction) := s.step env a
private def point (row : Nat) : MapCoord := ⟨3, row⟩
private def runPlayer (s : Expedition) : Except String Player :=
  s.nav.runState.players.head?.elim (.error "missing merchant player") .ok
private def native (s : Expedition) : Except String RolledMerchantStock :=
  (s.merchantStock.bind (·.native)).elim (.error "missing native stock") .ok
private def rejects (r : Except String α) (reason : String) : Bool :=
  match r with | .error e => e == reason | .ok _ => false

private def shopCourse : List ActPlan :=
  let map : ActMap := { startPoint := point 0, bossPoint := point 5, mapLength := 5, points :=
    [⟨point 0, .ancient, [point 1]⟩, ⟨point 1, .shop, [point 2]⟩, ⟨point 2, .unknown, [point 3]⟩,
      ⟨point 3, .shop, [point 4]⟩, ⟨point 4, .monster, [point 5]⟩, ⟨point 5, .boss, []⟩] }
  [{ map, rooms := [(point 0, .neow ["GOLDEN_PEARL", "FISHING_ROD", "HEFTY_TABLET"])] }]

private def inFirstShop (seed : UInt64) (odds : CardRarityOddsF32) (personal : RelicGrabBag) :
    Except String Expedition := do
  let opening ← reset shopCourse seed
  let entered ← step (← step opening (.takeNeow 0)) .proceed
  go { entered.run with nav.rarityOdds := odds, nav.grabBag := bags, personalRelicBag := some personal }
    (.enterPoint (point 1) .shop)

private def secondShop (s : Expedition) : Except String Expedition := do
  let treasure ← go (← go s .leaveRoom) (.enterPoint (point 2) .treasure)
  let room ← go (← go treasure .leaveRoom) (.enterPoint (point 3) .shop)
  go room (.stockNativeMerchant pool)

private def project (s : Expedition) : Except String String := do
  let stock ← native s
  let some bag := s.personalRelicBag | throw "missing post-shop personal bag"
  let some rng := (s.nav.rngsFor 1).shops | throw "missing post-shop Shops stream"
  return MerchantSampling.project stock bag rng.counter

private def checkPurchases (room first : Expedition) : Except String Unit := do
  let original := room.nav.rngsFor 1
  let shop := first.nav.rngsFor 1
  let after := first.nav.grabBag
  unless first.nav.rarityOdds == room.nav.rarityOdds && shop.rewards == original.rewards &&
      shop.nonCombatGeneration == original.nonCombatGeneration && first.nav.runState.rngSet == room.nav.runState.rngSet &&
      after.common.map (·.entry) == ["ANCHOR", "BAG_OF_PREPARATION"] &&
      after.rare.map (·.entry) == ["MANGO", "OLD_COIN"] && after.shop.map (·.entry) == ["LAVA_LAMP"] do
    throw "stocking changed unrelated streams, pity or the wrong bag"
  unless rejects (go first (.stockNativeMerchant pool)) "merchant stock already opened" &&
      rejects (go first (.stockMerchant [])) "merchant stock already opened" &&
      rejects (go { room with nav.playerRngs := [] } (.stockNativeMerchant pool)) "missing player Shops RNG" &&
      rejects (go { room with personalRelicBag := none } (.stockNativeMerchant pool)) "missing personal merchant relic bag" &&
      rejects (go room (.stockNativeMerchant { pool with relicRules := [] })) "missing merchant relic eligibility or base price" do
    throw "stocking accepted a missing dependency or rerolled an open shop"
  let boughtBackstab ← go first (.buyMerchantCard 1)
  let some backstabPerm := (← runPlayer boughtBackstab).deck.getLast? | throw "missing purchased BACKSTAB"
  let unmodeledStock : RolledMerchantStock :=
    { cards :=
      [ none
      , some { candidate := ⟨ModelId.mkCard "BYRDONIS_EGG", .rare, none⟩, price := 10, onSale := false }
      , some { candidate := ⟨ModelId.mkCard "UNKNOWN_CARD_999", .common, none⟩, price := 10, onSale := false } ]
    , relics := [none, some ⟨ModelId.mkRelic "UNKNOWN_RELIC_999", 10⟩], potions := [] }
  let fakeShop := { first with merchantStock := some { cards := [], native := some unmodeledStock } }
  let unmodeledEnv := { env with cardEffect := fun c => if c.modelId.entry == "BYRDONIS_EGG" then none else env.cardEffect c }
  unless backstabPerm.modelId.entry == "BACKSTAB" && backstabPerm.baseDamage == Dec.ofNat 11 &&
      backstabPerm.keywords == [.exhaust, .innate] &&
      rejects (fakeShop.step unmodeledEnv (.buyMerchantCard 1)) "unmodeled merchant card behavior: BYRDONIS_EGG" &&
      rejects (go fakeShop (.buyMerchantCard 2)) "unmodeled merchant card construction: UNKNOWN_CARD_999" &&
      rejects (go first (.buyMerchantRelic 0)) "insufficient gold for merchant relic" &&
      rejects (go fakeShop (.buyMerchantRelic 1)) "unmodeled merchant relic purchase: UNKNOWN_RELIC_999" do
    throw "purchase admitted unsupported stock or ignored the quoted price"
  let some flower := (← native first).relics[1]?.join | throw "missing Happy Flower quote"
  let sold ← go first (.buyMerchantRelic 1)
  unless flower.modelId == ModelId.mkRelic "HAPPY_FLOWER" &&
      sold.nav.runState.gold + flower.price == first.nav.runState.gold &&
      (← native sold).relics[1]?.join.isNone && sold.nav.playerRngs == first.nav.playerRngs &&
      (← runPlayer sold).relics.getLast?.any (fun r => r.modelId == flower.modelId && r.counter == 0) do
    throw "combat relic purchase changed the quote, counter or RNG"
  let boughtRelic ← go { first with nav.runState.gold := 300 } (.buyMerchantRelic 0)
  unless boughtRelic.nav.runState.gold == 29 && (← native boughtRelic).relics[0]?.join.isNone &&
      (← runPlayer boughtRelic).relics.any (·.modelId.entry == "WHITE_BEAST_STATUE") &&
      boughtRelic.nav.playerRngs == first.nav.playerRngs do
    throw "White Beast Statue purchase changed the quote or ignored the obtain command"
  let stockedBelt ← go (← go (← go first (.buyMerchantPotion 0)) (.buyMerchantPotion 1)) (.buyMerchantPotion 2)
  let nextBelt ← secondShop stockedBelt
  unless rejects (go nextBelt (.buyMerchantPotion 1)) "potion inventory is full" do
    throw "second shop sold a potion into a full belt"
  let bought ← go (← go first (.buyMerchantCard 2)) (.buyMerchantPotion 0)
  let sold ← native bought
  let some permanent := (← runPlayer bought).deck.getLast? | throw "missing purchased card"
  unless bought.nav.runState.gold == 128 && bought.nav.playerRngs == first.nav.playerRngs &&
      sold.cards[2]?.join.isNone && sold.potions[0]?.join.isNone &&
      permanent.modelId.entry == "ACROBATICS" && permanent.instanceId == first.nextInstanceId &&
      rejects (go bought (.buyMerchantCard 2)) "merchant card slot is not stocked" do
    throw "purchases did not settle the original quotes, deck identity or Shops stream"
  let second ← secondShop bought
  let picked ← go second (.buyMerchantCard 0)
  let battlefield ← go (← go picked .leaveRoom) (.enterPoint (point 4) .monster)
  let opened ← battlefield.startFuzzyWurmCrawlerWeak env []
  let consumed ← go opened (.combatInput (.usePotion 0 (some 1)))
  let some cs := consumed.combat | throw "missing combat after using bought potion"
  let some live := (cs.findPlayer 1).bind (·.combatState) | throw "missing player after using bought potion"
  unless picked.nav.runState.gold == 80 && live.energy == 5 &&
      live.piles.allCards.any (·.deckVersionId == some permanent.instanceId) &&
      (cs.findPlayer 1).any (·.potions == [none, none, none]) && consumed.nav.playerRngs == second.nav.playerRngs do
    throw "native shop purchase did not reach the next battle"

def vector (mode : String) (seed : UInt64) (bits : UInt32) : Except String String := do
  unless ["once", "twice", "empty"].contains mode do throw "invalid merchant fixture mode"
  let entered ← inFirstShop seed { currentValue := Float32.ofBits bits } (if mode == "empty" then {} else bags)
  let first ← go entered (.stockNativeMerchant pool)
  let out ← project first
  if mode == "twice" then
    if seed == 43 && bits == 3175926989 then checkPurchases entered first
    let second ← secondShop first
    unless second.nav.rarityOdds == first.nav.rarityOdds do throw "second shop mutated combat rarity pity"
    return out ++ "~" ++ (← project second)
  return out

private def sourceUnlocks (relicMask colorlessMask : Nat) : Except String SilentNativeUnlocks := do
  unless relicMask < 128 && colorlessMask < 32 do throw "invalid Silent startup epoch mask"
  return {
    relics := {
      relic1 := relicMask.testBit 0, relic2 := relicMask.testBit 1, relic3 := relicMask.testBit 2
      relic4 := relicMask.testBit 3, relic5 := relicMask.testBit 4
      silent3 := relicMask.testBit 5, silent6 := relicMask.testBit 6 }
    colorless := {
      colorless1 := colorlessMask.testBit 0, colorless2 := colorlessMask.testBit 1
      colorless3 := colorlessMask.testBit 2, colorless4 := colorlessMask.testBit 3
      colorless5 := colorlessMask.testBit 4 } }

/-- The player supplies map/Neow content, but neither seeds a custom bag nor injects merchant stock. -/
def replayStartup : Except String String := do
  let u ← sourceUnlocks 127 31
  let opening ← resetNative shopCourse 43 u
  let entered ← step (← step opening (.takeNeow 0)) .proceed
  let shop ← go entered.run (.enterPoint (point 1) .shop)
  let first ← go shop .stockCharacterMerchant
  let stock ← native first
  let some personal := first.personalRelicBag | throw "missing remaining personal bag"
  let some shops := (first.nav.rngsFor 1).shops | throw "missing Shops stream"
  let some initial := shop.personalRelicBag | throw "missing starter bag"
  let six := fun (b : RelicGrabBag) => b.totalCount
  unless (← go shop .stockCharacterMerchant) == first &&
      stock.cards.countP Option.isSome == 7 && stock.potions.countP Option.isSome == 3 &&
      stock.relics.countP Option.isSome == 3 && shops.counter == 42 &&
      six personal + 3 == six initial && six first.nav.grabBag + 3 == six shop.nav.grabBag &&
      shop.nav.runState.rngSet == first.nav.runState.rngSet &&
      (shop.nav.rngsFor 1).rewards == (first.nav.rngsFor 1).rewards &&
      rejects (go first .stockCharacterMerchant) "merchant stock already opened" &&
      rejects (go shop (.stockMerchant [])) "native Silent shop requires its original candidate pools" do
    throw "native startup did not preserve deterministic independent shop state"
  let rules40 := silentMerchantRelicRules u.relics 40
  let rules41 := silentMerchantRelicRules u.relics 41
  unless (rules40.filter (!·.allowedInRun)).isEmpty && (rules41.countP (!·.allowedInRun)) == 17 &&
      rules41.countP (!·.allowedInShop) == 5 do
    throw "wrong source relic room restrictions"
  let leave ← go first .leaveRoom
  let entered ← go leave (.enterPoint (point 2) .treasure)
  let room ← go (← go entered .leaveRoom) (.enterPoint (point 3) .shop)
  let next ← go room .stockCharacterMerchant
  let some rng := (next.nav.rngsFor 1).shops | throw "missing Shops stream in the second shop"
  unless rng.counter == 84 do throw "second native shop did not continue the Shops stream"
  let names := fun (xs : List (Option MerchantItemQuote)) =>
    String.intercalate "," (xs.filterMap (·.map (·.modelId.entry)))
  return s!"seed=43 shared=118 personal=122 UpFront=10 Shops=42→84 firstRelics={names stock.relics} firstPotions={names stock.potions}"

end Sts2Tests.Fixtures.NativeMerchantFixture
