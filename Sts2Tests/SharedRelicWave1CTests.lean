/-
  Executable behavior tests covering all 18 Stage 1 Wave 1C shared relics
  (completing 118/118 shared relics) and their run/combat compositions.
-/
import Sts2Model
import Sts2Model.Run.Expedition
import Sts2Tests.Fixtures.MerchantSampling

namespace Sts2Tests.SharedRelicWave1CTests

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Run
open Sts2Model.Combat
open Sts2Model.Content
open Sts2Tests.Fixtures.MerchantSampling

private def mkCard! (entry : String) (pid : PlayerId := 1) (id : CardInstanceId) : CardInstance :=
  (instantiateCard entry pid id).getD default

private def rngCounter (r : Option Rng) : Nat :=
  r.elim 0 (·.counter)

private def mkPlayer (pid : PlayerId := 1) (cid : CreatureId := 101) (charEntry : String := "IRONCLAD")
    (energy : Nat := 3) (turnNumber : Nat := 1)
    (hand : List CardInstance := []) (draw : List CardInstance := [])
    (relics : List RelicInstance := []) (gold : Nat := 0) : Player :=
  { playerId := pid
  , creatureId := cid
  , characterId := ModelId.mkCharacter charEntry
  , baseMaxEnergy := energy
  , baseOrbSlots := if charEntry == "DEFECT" then 3 else 0
  , gold := gold
  , relics := relics
  , potions := [none, none, none]
  , combatState := some
      { energy := energy
      , baseMaxEnergy := energy
      , turnNumber := turnNumber
      , phase := .play
      , piles := { hand, draw }
      , orbQueue := { capacity := if charEntry == "DEFECT" then 3 else 0 } } }

private def mkAlly (id : CreatureId := 101) (pid : PlayerId := 1) (charEntry : String := "IRONCLAD")
    (hp : Nat := 70) (maxHp : Nat := 70) : Creature :=
  { id := id
  , modelId := ModelId.mkCharacter charEntry
  , side := .player
  , playerId := some pid
  , currentHp := hp
  , maxHp := maxHp }

private def mkEnemy (id : CreatureId := 200) (hp : Nat := 80) (maxHp : Nat := 80) : Creature :=
  { id := id
  , modelId := ModelId.mkMonster "BIG_DUMMY"
  , side := .enemy
  , currentHp := hp
  , maxHp := maxHp
  , monster := some { modelId := ModelId.mkMonster "BIG_DUMMY" } }

private def mkCombatState (players : List Player) (allies : List Creature) (enemies : List Creature)
    (seed : UInt64 := 4242) (roomType : RoomType := .monster) : CombatState :=
  { combatId := 1
  , roundNumber := 1
  , currentSide := .player
  , roomType := roomType
  , isInProgress := true
  , players := players
  , allies := allies
  , enemies := enemies
  , nextInstanceId := 600
  , rng := Rng.ofSeed seed
  , shuffleRng := some (Rng.ofSeed (seed + 1))
  , combatEnergyCostsRng := some (Rng.ofSeed (seed + 2))
  , combatCardSelectionRng := some (Rng.ofSeed (seed + 3))
  , combatOrbsRng := some (Rng.ofSeed (seed + 4))
  , combatCardGenerationRng := some (Rng.ofSeed (seed + 5))
  , combatPotionGenerationRng := some (Rng.ofSeed (seed + 6)) }

private def wave1CGrabBag : RelicGrabBag :=
  let ids := List.map ModelId.mkRelic
  { common := ids ["STRAWBERRY", "WAR_PAINT", "JUZU_BRACELET"]
  , uncommon := ids ["PEAR", "BOWLER_HAT", "LUCKY_FYSH"]
  , rare := ids ["MANGO", "WHITE_BEAST_STATUE", "SHOVEL"]
  , shop := ids ["LEES_WAFFLE", "CAULDRON", "ORRERY"] }

private def mkNav (relics : List RelicInstance := []) (gold : Nat := 100)
    (deck : List CardInstance := []) (actIndex : Nat := 0) (seed : UInt64 := 77) :
    RunNavigationState :=
  let p : Player :=
    { playerId := 1, creatureId := 101, characterId := ModelId.mkCharacter "IRONCLAD"
    , deck := deck, relics := relics, potions := [none, none, none] }
  let start : MapCoord := ⟨3, 0⟩
  let shopPt : MapCoord := ⟨3, 1⟩
  let restPt : MapCoord := ⟨3, 2⟩
  let monA : MapCoord := ⟨3, 3⟩
  let monB : MapCoord := ⟨3, 4⟩
  let monC : MapCoord := ⟨3, 5⟩
  let bossPt : MapCoord := ⟨3, 6⟩
  let map : ActMap :=
    { startPoint := start
    , bossPoint := bossPt
    , points :=
        [ ⟨start, .ancient, [shopPt, restPt, monA, bossPt]⟩
        , ⟨shopPt, .shop, [restPt, monA, bossPt]⟩
        , ⟨restPt, .restSite, [monA, bossPt]⟩
        , ⟨monA, .monster, [shopPt, monB, bossPt]⟩
        , ⟨monB, .monster, [monC, bossPt]⟩
        , ⟨monC, .monster, [bossPt]⟩
        , ⟨bossPt, .boss, []⟩ ] }
  let nav : RunNavigationState :=
    { actMap := map
    , currentCoord := start
    , grabBag := wave1CGrabBag
    , runState :=
        { runSeed := seed
        , rngSet := RunRngSet.fromNativeSeed seed
        , currentActIndex := actIndex
        , gold := gold
        , players := [p] } }
  nav.setPlayerRngs 1
    { rewards := some (Rng.ofSeed (seed + 10))
    , shops := some (Rng.ofSeed (seed + 20))
    , nonCombatGeneration := some (Rng.ofSeed (seed + 30)) }

private def wave1CRewardPools : StandardCombatRewardPools :=
  let card (id : String) (rarity : CardRarity) : RewardCardCandidate :=
    ⟨ModelId.mkCard id, rarity, (instantiateCard id 1 0).map fun c => { c with isCanonical := true }⟩
  let pot (id : String) (rarity : PotionRewardRarity) : RewardPotionCandidate :=
    ⟨ModelId.mkPotion id, rarity⟩
  { potions :=
      [ pot "FIRE_POTION" .common
      , pot "BLOCK_POTION" .common
      , pot "EXPLOSIVE_POTION" .uncommon
      , pot "LIQUID_BRONZE" .uncommon
      , pot "FAIRY_IN_A_BOTTLE" .rare ]
  , cards :=
      [ card "POMMEL_STRIKE" .common
      , card "ANGER" .common
      , card "BODY_SLAM" .common
      , card "SHRUG_IT_OFF" .common
      , card "BLOOD_WALL" .common
      , card "HEADBUTT" .common
      , card "TWIN_STRIKE" .common
      , card "BATTLE_TRANCE" .uncommon
      , card "INFLAME" .uncommon
      , card "FLAME_BARRIER" .uncommon
      , card "FEEL_NO_PAIN" .uncommon
      , card "DEMON_FORM" .rare
      , card "IMPERVIOUS" .rare
      , card "BARRICADE" .rare
      , card "FEED" .rare
      , card "FIEND_FIRE" .rare ]
  , colorlessCards :=
      [ card "FINESSE" .uncommon
      , card "FLASH_OF_STEEL" .uncommon
      , card "DARK_SHACKLES" .uncommon
      , card "MAYHEM" .rare
      , card "MASTER_OF_STRATEGY" .rare
      , card "HAND_OF_GREED" .rare ] }

private def wave1CShopPools : StandardMerchantPools :=
  let attachTemplate (c : MerchantCardCandidate) :=
    { c with candidate.template := (instantiateCard c.candidate.modelId.entry 1 0).map fun card =>
        { card with isCanonical := true } }
  let rule (id : String) (price : Nat) : MerchantRelicRule :=
    ⟨ModelId.mkRelic id, price, true, true⟩
  let rules : List MerchantRelicRule :=
    [ rule "STRAWBERRY" 150, rule "WAR_PAINT" 150, rule "JUZU_BRACELET" 150
    , rule "PEAR" 225, rule "BOWLER_HAT" 225, rule "LUCKY_FYSH" 225
    , rule "MANGO" 275, rule "WHITE_BEAST_STATUE" 275, rule "SHOVEL" 275
    , rule "LEES_WAFFLE" 200, rule "CAULDRON" 200, rule "ORRERY" 200 ]
  { pool with
    colored := pool.colored.map attachTemplate
    colorless := pool.colorless.map attachTemplate
    potions := wave1CRewardPools.potions
    relicRules := rules }

private def winBludgeonFight (sMap : Expedition) (pt : MapCoord) (room : RoomType)
    (encId : String := "EX_W1C") : Except String Expedition := do
  let enc : ExpeditionEncounter :=
    { id := ⟨"ENCOUNTER", encId⟩, enemies := [mkEnemy 200 10 10] }
  let s1 ← sMap.step vanillaEffectEnv (.enterPoint pt room)
  let s2 ← s1.step vanillaEffectEnv (.startEncounter enc)
  let some pcs := (s2.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "missing combat state"
  let some bludgeon := pcs.piles.hand.find? (·.modelId == ModelId.mkCard "BLUDGEON") | throw "missing BLUDGEON"
  s2.step vanillaEffectEnv (.combatInput (.playCard bludgeon.instanceId (some 200)))

private def settleRewardsToMap (s : Expedition) : Except String Expedition := do
  let mut cur := s
  for i in [:cur.rewards.length] do
    cur ← cur.step vanillaEffectEnv (.skipReward i)
  cur.step vanillaEffectEnv .leaveRewards

private def testAmethystAubergine : Bool :=
  let aub : RelicInstance := { modelId := ModelId.mkRelic "AMETHYST_AUBERGINE", rarity := .common }
  let deck := [mkCard! "BLUDGEON" 1 1, mkCard! "STRIKE_IRONCLAD" 1 2]
  let mkRun (actIdx : Nat) : Expedition :=
    let nav := mkNav [aub] 100 deck actIdx
    { nav := { nav with visited := [⟨3, 0⟩] }, currentHp := 70, maxHp := 70, actCount := 3
    , phase := .map, standardRewardPools := some wave1CRewardPools, personalRelicBag := some wave1CGrabBag }
  let goldOffers := fun (rs : List ExpeditionReward) => rs.filterMap fun
    | .independent (.gold g) _ => some g | _ => none
  match winBludgeonFight (mkRun 0) ⟨3, 3⟩ .monster,
        winBludgeonFight (mkRun 0) ⟨3, 6⟩ .boss,
        winBludgeonFight (mkRun 2) ⟨3, 6⟩ .boss with
  | .ok sMon, .ok sBoss0, .ok sBoss2 =>
      let gMon := goldOffers sMon.rewards
      let gBoss0 := goldOffers sBoss0.rewards
      gMon.length == 2 && gMon[1]? == some 15 &&
        gBoss0 == [100, 15] && sBoss2.rewards.isEmpty
  | _, _, _ => false

private def testBookOfFiveRings : Bool :=
  let ring : RelicInstance :=
    { modelId := ModelId.mkRelic "BOOK_OF_FIVE_RINGS", rarity := .common, counter := 0 }
  let p0 : Player := (mkNav [ring] 0 []).runState.players[0]!
  let run : Except String Bool := do
    let add := fun (s : DeckAcquisition) =>
      s.add vanillaRunRelicRegistry lookupCardUpgrade (mkCard! "STRIKE_IRONCLAD" 1 s.nextId)
    let mut fourth : DeckAcquisition := ⟨p0, 0, 30, 70, 1⟩
    for _ in [:4] do fourth ← add fourth
    let fifth ← add fourth
    let dead ← add { fourth with hp := 0 }
    let ring5 := fifth.owner.relics[0]!
    return fourth.hp == 30 && fourth.owner.relics[0]!.counter == 4 &&
      fifth.hp == 50 && ring5.counter == 0 && ring5.internalData.getNatD InternalKey.bookOfFiveRingsCardsAdded 0 == 5 &&
      dead.hp == 0 && dead.owner.relics[0]!.counter == 4
  run.toOption == some true

private def testBowlerHat : Bool :=
  let hat : RelicInstance := { modelId := ModelId.mkRelic "BOWLER_HAT", rarity := .uncommon }
  let nav := mkNav [hat] 100 []
  let sRun : Expedition :=
    { nav := { nav with visited := [⟨3, 0⟩, ⟨3, 3⟩], currentCoord := ⟨3, 3⟩, runState.currentRoom := .monster }
    , currentHp := 50, maxHp := 70, actCount := 3, phase := .rewards
    , rewards := [.independent (.gold 15)] }
  let runOk := match sRun.step vanillaEffectEnv (.claimGold 0) with
    | .ok after => after.nav.runState.gold == 118
    | .error _ => false
  let hand := [mkCard! "HAND_OF_GREED" 1 10]
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 1 hand [] [hat] 50
  let cs0 := mkCombatState [p1] [mkAlly 101] [mkEnemy 200 15 15]
  let res := execPlayCardHeadless vanillaEffectEnv cs0 1 10 (some 200)
  let combatGold := (res.combat.findPlayer 1).elim 0 (·.gold)
  runOk && res.accepted && res.error.isNone && combatGold == 75

private def testCauldron : Bool :=
  let nav := mkNav [] 500 []
  let sShop : Expedition :=
    { nav := { nav with visited := [⟨3, 0⟩, ⟨3, 1⟩], currentCoord := ⟨3, 1⟩, runState.currentRoom := .shop }
    , currentHp := 70, maxHp := 70, actCount := 3, phase := .room
    , standardRewardPools := some wave1CRewardPools
    , personalRelicBag := some wave1CGrabBag
    , merchantStock := some { removalUsed := false } }
  match sShop.step vanillaEffectEnv (.obtainRelic (ModelId.mkRelic "CAULDRON")) with
  | .error _ => false
  | .ok sRew =>
      let potCount := sRew.rewards.countP fun
        | .independent (.potion _) _ => true | _ => false
      match settleRewardsToMap sRew with
      | .ok sBack =>
          sRew.phase == .rewards && sRew.resumeParent && sRew.parentRooms == [.shop] &&
            potCount == 5 &&
            sBack.phase == .room && sBack.nav.runState.currentRoom == .shop && sBack.merchantStock.isSome
      | .error _ => false

private def testDingyRug : Bool :=
  let rug : RelicInstance := { modelId := ModelId.mkRelic "DINGY_RUG", rarity := .shop }
  let deck := [mkCard! "BLUDGEON" 1 1, mkCard! "STRIKE_IRONCLAD" 1 2]
  let colorlessSet := wave1CRewardPools.colorlessCards.map (·.modelId)
  let hasColorlessIn (s : Expedition) : Bool :=
    s.rewards.any fun
      | .independent (.rolledCards cs) _ => cs.any fun rc => colorlessSet.contains rc.modelId
      | _ => false
  let runBatch (relics : List RelicInstance) : Except String Bool := do
    let mut saw := false
    for k in [:10] do
      let nav := mkNav relics 100 deck 0 (UInt64.ofNat (50 + k))
      let s0 : Expedition :=
        { nav := { nav with visited := [⟨3, 0⟩] }, currentHp := 70, maxHp := 70, actCount := 3
        , phase := .map, standardRewardPools := some wave1CRewardPools, personalRelicBag := some wave1CGrabBag }
      let sWon ← winBludgeonFight s0 ⟨3, 3⟩ .monster
      if hasColorlessIn sWon then saw := true
    pure saw
  match runBatch [], runBatch [rug] with
  | .ok false, .ok true => true
  | _, _ => false

private def testDollysMirror : Bool :=
  let fysh : RelicInstance := { modelId := ModelId.mkRelic "LUCKY_FYSH", rarity := .uncommon }
  let strike := { (mkCard! "STRIKE_IRONCLAD" 1 1) with
    upgradeLevel := 1, enchantment := some { modelId := ModelId.mkEnchantment "SHARP", amount := 3 } }
  let quest : CardInstance :=
    { (default : CardInstance) with
      instanceId := 2, ownerId := 1, modelId := ModelId.mkCard "LANTERN_KEY"
      cardType := .quest, rarity := .quest }
  let nav := mkNav [fysh] 100 [strike, quest]
  let rejectsQuest := (obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 50 70 10
    1 (ModelId.mkRelic "DOLLYS_MIRROR") (some [2])).isOk == false
  let rejectsMissing := (obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 50 70 10
    1 (ModelId.mkRelic "DOLLYS_MIRROR") none).isOk == false
  match obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 50 70 10
      1 (ModelId.mkRelic "DOLLYS_MIRROR") (some [1]) with
  | .error _ => false
  | .ok (nav1, _, _, nextId) =>
      let p1 := nav1.runState.players[0]!
      let cloned := p1.deck[2]!
      rejectsQuest && rejectsMissing && p1.deck.length == 3 &&
        cloned.modelId == strike.modelId && cloned.upgradeLevel == 1 &&
        cloned.enchantment == strike.enchantment &&
        cloned.instanceId == 10 && nextId == 11 &&
        cloned.deckVersionId.isNone && !cloned.isCanonical &&
        nav1.runState.gold == 115

private def testDragonFruit : Bool :=
  let fruit : RelicInstance := { modelId := ModelId.mkRelic "DRAGON_FRUIT", rarity := .shop }
  let nav := mkNav [fruit] 100 []
  let sRew : Expedition :=
    { nav := { nav with visited := [⟨3, 0⟩, ⟨3, 3⟩], currentCoord := ⟨3, 3⟩, runState.currentRoom := .monster }
    , currentHp := 50, maxHp := 70, actCount := 3, phase := .rewards
    , rewards := [.independent (.gold 15)] }
  let runOk := match sRew.step vanillaEffectEnv (.claimGold 0) with
    | .ok after => after.maxHp == 71 && after.currentHp == 51 && after.nav.runState.gold == 115
    | .error _ => false
  let zeroOk := applyRunGoldGain vanillaRunRelicRegistry (nav.runState.players[0]!) 0 50 70 == (0, 50, 70)
  let deadOk := applyRunGoldGain vanillaRunRelicRegistry (nav.runState.players[0]!) 15 0 70 == (15, 0, 71)
  let hand := [mkCard! "HAND_OF_GREED" 1 10]
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 1 hand [] [fruit] 0
  let cs0 := mkCombatState [p1] [mkAlly 101 1 "IRONCLAD" 50 70] [mkEnemy 200 15 15]
  let res := execPlayCardHeadless vanillaEffectEnv cs0 1 10 (some 200)
  let hero := (res.combat.findCreature 101).getD default
  runOk && zeroOk && deadOk && hero.maxHp == 71 && hero.currentHp == 51

private def testGirya : Bool :=
  let girya : RelicInstance := { modelId := ModelId.mkRelic "GIRYA", rarity := .rare, counter := 0 }
  let nav := mkNav [girya] 100 []
  let sRest : Expedition :=
    { nav := { nav with visited := [⟨3, 0⟩, ⟨3, 2⟩], currentCoord := ⟨3, 2⟩, runState.currentRoom := .restSite }
    , currentHp := 70, maxHp := 70, actCount := 3, phase := .room }
  let liftOnce (s : Expedition) :=
    s.step vanillaEffectEnv .restLift >>= fun s' =>
      pure { s' with usedRestSite := false, usedRestOptions := [] }
  match liftOnce sRest >>= liftOnce >>= fun s2 => s2.step vanillaEffectEnv .restLift with
  | .error _ => false
  | .ok s3 =>
      let rejects4th := (({ s3 with usedRestSite := false, usedRestOptions := [] } : Expedition).step
        vanillaEffectEnv .restLift).isOk == false
      let pRest := s3.nav.runState.players[0]!
      let r3 := pRest.relics[0]!
      let pCombat : Player := { pRest with combatState := some { energy := 3, baseMaxEnergy := 3, turnNumber := 1 } }
      let cs0 := mkCombatState [pCombat] [mkAlly 101] [mkEnemy 200]
      let cs1 := runCombatOpeningHooks cs0 { players := [pCombat] } vanillaEffectEnv.behaviorReg
      let str := ((cs1.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
      rejects4th && r3.counter == 3 &&
        r3.internalData.getNatD InternalKey.giryaLifts 0 == 3 && str == 3

private def testJuzuBracelet : Bool :=
  let juzu : RelicInstance := { modelId := ModelId.mkRelic "JUZU_BRACELET", rarity := .common }
  let pJuzu := (mkNav [juzu]).runState.players[0]!
  let pPlain := (mkNav []).runState.players[0]!
  let odds : UnknownMapPointOdds := { monsterOdds := Dec.ofScaled 99 2, eliteOdds := Dec.ofScaled 99 2 }
  let (rPlain, _) := rollUnknownMapPointWithRelics vanillaRunRelicRegistry [pPlain] odds [] (Dec.ofScaled 50 2)
  let (rJuzu, oddsAfter) := rollUnknownMapPointWithRelics vanillaRunRelicRegistry [pJuzu] odds [] (Dec.ofScaled 50 2)
  rPlain == .monster && rJuzu == .event && oddsAfter.monsterOdds == odds.monsterOdds

private def testLastingCandy : Bool :=
  let candy : RelicInstance := { modelId := ModelId.mkRelic "LASTING_CANDY", rarity := .uncommon, counter := 0 }
  let deck := [mkCard! "BLUDGEON" 1 1, mkCard! "STRIKE_IRONCLAD" 1 2]
  let cardCountOf := fun (rs : List ExpeditionReward) => rs.findSome? fun
    | .independent (.rolledCards cs) _ => some cs
    | _ => none
  let candyState (s : Expedition) : Int × Nat :=
    match (s.nav.runState.players[0]!).relics.find? (·.modelId == ModelId.mkRelic "LASTING_CANDY") with
    | some r => (r.counter, r.internalData.getNatD InternalKey.lastingCandyRewardsSeen 0)
    | none => (-1, 0)
  let nav := mkNav [candy] 500 deck
  let sStart : Expedition :=
    { nav := { nav with visited := [⟨3, 0⟩] }, currentHp := 70, maxHp := 70, actCount := 3
    , phase := .map, standardRewardPools := some wave1CRewardPools, personalRelicBag := some wave1CGrabBag }
  match winBludgeonFight sStart ⟨3, 3⟩ .monster with
  | .error _ => false
  | .ok sW1 =>
      let c1 := (cardCountOf sW1.rewards).elim 0 List.length
      let st1 := candyState sW1
      -- Obtaining ORRERY between Combat 1 and Combat 2 must not trigger/increment LastingCandy
      let orreryCheck := match settleRewardsToMap sW1 >>=
          (·.step vanillaEffectEnv (.enterPoint ⟨3, 1⟩ .shop)) >>=
          (·.step vanillaEffectEnv (.obtainRelic (ModelId.mkRelic "ORRERY"))) with
        | .ok sOrr => candyState sOrr == (1, 1)
        | .error _ => false
      match settleRewardsToMap sW1 >>= fun m1 => winBludgeonFight m1 ⟨3, 4⟩ .monster with
      | .error _ => false
      | .ok sW2 =>
          let cards2 := (cardCountOf sW2.rewards).getD []
          let lastIsPower := (cards2.getLast?).any fun rc =>
            (instantiateCard rc.modelId.entry 1 0).any (·.cardType == .power)
          let st2 := candyState sW2
          match settleRewardsToMap sW2 >>= fun m2 => winBludgeonFight m2 ⟨3, 5⟩ .monster with
          | .error _ => false
          | .ok sW3 =>
              let c3 := (cardCountOf sW3.rewards).elim 0 List.length
              let st3 := candyState sW3
              c1 == 3 && st1 == (1, 1) && orreryCheck &&
                cards2.length == 4 && lastIsPower && st2 == (0, 2) &&
                c3 == 3 && st3 == (1, 3)

private def testLuckyFysh : Bool :=
  let fysh : RelicInstance := { modelId := ModelId.mkRelic "LUCKY_FYSH", rarity := .uncommon }
  let hat : RelicInstance := { modelId := ModelId.mkRelic "BOWLER_HAT", rarity := .uncommon }
  let fruit : RelicInstance := { modelId := ModelId.mkRelic "DRAGON_FRUIT", rarity := .shop }
  let offer := [mkCard! "STRIKE_IRONCLAD" 1 0, mkCard! "DEFEND_IRONCLAD" 1 0]
  let navRew := mkNav [fysh, hat, fruit] 100 [mkCard! "BASH" 1 1]
  let sRew : Expedition :=
    { nav := { navRew with visited := [⟨3, 0⟩, ⟨3, 3⟩], currentCoord := ⟨3, 3⟩, runState.currentRoom := .monster }
    , currentHp := 50, maxHp := 70, actCount := 3, phase := .rewards
    , rewards := [.independent (.cards offer true true)] }
  let rewOk := match sRew.step vanillaEffectEnv (.chooseCard 0 0) with
    | .ok s1 => s1.nav.runState.gold == 118 && s1.maxHp == 71 && s1.currentHp == 51
    | .error _ => false
  let navShop := mkNav [fysh] 200 []
  let sShop : Expedition :=
    { nav := { navShop with visited := [⟨3, 0⟩, ⟨3, 1⟩], currentCoord := ⟨3, 1⟩, runState.currentRoom := .shop }
    , currentHp := 60, maxHp := 70, actCount := 3, phase := .room
    , merchantStock := some { cards := [some ⟨mkCard! "SLICE" 1 0, 50⟩] } }
  let shopOk := match sShop.step vanillaEffectEnv (.buyMerchantCard 0) with
    | .ok s2 => s2.nav.runState.gold == 165
    | .error _ => false
  rewOk && shopOk

private def testMiniatureTent : Bool :=
  let tent : RelicInstance := { modelId := ModelId.mkRelic "MINIATURE_TENT", rarity := .shop }
  let girya : RelicInstance := { modelId := ModelId.mkRelic "GIRYA", rarity := .rare, counter := 0 }
  let shovel : RelicInstance := { modelId := ModelId.mkRelic "SHOVEL", rarity := .rare }
  let nav := mkNav [tent, girya, shovel] 100 [mkCard! "STRIKE_IRONCLAD" 1 1]
  let sRest : Expedition :=
    { nav := { nav with visited := [⟨3, 0⟩, ⟨3, 2⟩], currentCoord := ⟨3, 2⟩, runState.currentRoom := .restSite }
    , currentHp := 30, maxHp := 70, actCount := 3, phase := .room, personalRelicBag := some wave1CGrabBag }
  match sRest.step vanillaEffectEnv .restHeal >>=
        (·.step vanillaEffectEnv (.restSmith 1)) >>=
        (·.step vanillaEffectEnv .restLift) >>=
        (·.step vanillaEffectEnv (.restDig none)) with
  | .error _ => false
  | .ok sAll =>
      let dupRejected := (sAll.step vanillaEffectEnv .restHeal).isOk == false
      let smithed := (sAll.nav.runState.players[0]!).deck.any (fun c => c.instanceId == 1 && c.upgradeLevel == 1)
      let lifted := (sAll.nav.runState.players[0]!).relics.any (fun r => r.modelId == ModelId.mkRelic "GIRYA" && r.counter == 1)
      let dug := (sAll.nav.runState.players[0]!).relics.length == 4
      let resetOk := match sAll.step vanillaEffectEnv .leaveRoom with
        | .ok sMap => sMap.phase == .map && sMap.usedRestOptions.isEmpty && !sMap.usedRestSite
        | .error _ => false
      !sAll.usedRestSite && dupRejected && smithed && lifted && dug && resetOk

private def testOrrery : Bool :=
  let rug : RelicInstance := { modelId := ModelId.mkRelic "DINGY_RUG", rarity := .shop }
  let egg : RelicInstance := { modelId := ModelId.mkRelic "TOXIC_EGG", rarity := .rare }
  let nav := mkNav [rug, egg] 500 []
  let sShop : Expedition :=
    { nav := { nav with visited := [⟨3, 0⟩, ⟨3, 1⟩], currentCoord := ⟨3, 1⟩, runState.currentRoom := .shop }
    , currentHp := 70, maxHp := 70, actCount := 3, phase := .room
    , standardRewardPools := some wave1CRewardPools
    , personalRelicBag := some wave1CGrabBag
    , merchantStock := some { removalUsed := false } }
  match sShop.step vanillaEffectEnv (.obtainRelic (ModelId.mkRelic "ORRERY")) with
  | .error _ => false
  | .ok sOrr =>
      let offerCount := sOrr.rewards.countP fun
        | .independent (.cards cs ..) _ => cs.length == 3 && cs.all fun c => c.cardType != .skill || c.upgradeLevel == 1
        | _ => false
      match sOrr.step vanillaEffectEnv (.chooseCard 0 0) >>= fun sChosen =>
          ([1, 2, 3, 4].foldlM (fun acc i => acc.step vanillaEffectEnv (.skipReward i)) sChosen) >>=
          (·.step vanillaEffectEnv .leaveRewards) with
      | .ok sBack =>
          offerCount == 5 && sOrr.resumeParent && sOrr.parentRooms == [.shop] &&
            (sBack.nav.runState.players[0]!).deck.length == 1 &&
            sBack.phase == .room && sBack.nav.runState.currentRoom == .shop && sBack.merchantStock.isSome
      | .error _ => false

private def testRoyalStamp : Bool :=
  let atk := mkCard! "STRIKE_IRONCLAD" 1 1
  let skl := mkCard! "DEFEND_IRONCLAD" 1 2
  let pow := mkCard! "INFLAME" 1 3
  let curse : CardInstance :=
    { (default : CardInstance) with
      instanceId := 4, ownerId := 1, modelId := ModelId.mkCard "REGRET"
      cardType := .curse, rarity := .curse }
  let nav := mkNav [] 100 [atk, skl, pow, curse]
  let rngBefore := rngCounter (nav.rngsFor 1).nonCombatGeneration
  let rejectsNone := (obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 70 70 10
    1 (ModelId.mkRelic "ROYAL_STAMP") none).isOk == false
  let rejectsPower := (obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 70 70 10
    1 (ModelId.mkRelic "ROYAL_STAMP") (some [3])).isOk == false
  let rejectsCurse := (obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 70 70 10
    1 (ModelId.mkRelic "ROYAL_STAMP") (some [4])).isOk == false
  match obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 70 70 10
      1 (ModelId.mkRelic "ROYAL_STAMP") (some [1]) with
  | .error _ => false
  | .ok (nav1, _, _, _) =>
      let stamped := (nav1.runState.players[0]!).deck[0]!
      let rngAfter := rngCounter (nav1.rngsFor 1).nonCombatGeneration
      rejectsNone && rejectsPower && rejectsCurse &&
        stamped.enchantment == some { modelId := ModelId.mkEnchantment "ROYALLY_APPROVED", amount := 1 } &&
        stamped.hasKeyword .innate && stamped.hasKeyword .retain &&
        rngAfter > rngBefore

private def testShovel : Bool :=
  let navNo := mkNav [] 100 []
  let sNo : Expedition :=
    { nav := { navNo with visited := [⟨3, 0⟩, ⟨3, 2⟩], currentCoord := ⟨3, 2⟩, runState.currentRoom := .restSite }
    , currentHp := 50, maxHp := 70, actCount := 3, phase := .room, personalRelicBag := some wave1CGrabBag }
  let noShovelRejected := (sNo.step vanillaEffectEnv (.restDig none)).isOk == false
  let shovel : RelicInstance := { modelId := ModelId.mkRelic "SHOVEL", rarity := .rare }
  let bag : RelicGrabBag :=
    { common := [ModelId.mkRelic "STRAWBERRY"]
    , uncommon := [ModelId.mkRelic "STRAWBERRY"]
    , rare := [ModelId.mkRelic "STRAWBERRY"]
    , shop := [ModelId.mkRelic "STRAWBERRY"] }
  let navYes := mkNav [shovel] 100 []
  let sYes : Expedition :=
    { nav := { navYes with visited := [⟨3, 0⟩, ⟨3, 2⟩], currentCoord := ⟨3, 2⟩, grabBag := bag, runState.currentRoom := .restSite }
    , currentHp := 50, maxHp := 70, actCount := 3, phase := .room, personalRelicBag := some bag }
  match sYes.step vanillaEffectEnv (.restDig none) with
  | .error _ => false
  | .ok sDug =>
      let p1 := sDug.nav.runState.players[0]!
      let r1 := rngCounter (sYes.nav.rngsFor 1).rewards
      let r2 := rngCounter (sDug.nav.rngsFor 1).rewards
      noShovelRejected && sDug.usedRestSite && r2 == r1 + 1 &&
        p1.relics.any (·.modelId == ModelId.mkRelic "STRAWBERRY") &&
        sDug.maxHp == 77 && sDug.currentHp == 57

private def testTinyMailbox : Bool :=
  let mailbox : RelicInstance := { modelId := ModelId.mkRelic "TINY_MAILBOX", rarity := .uncommon }
  let tent : RelicInstance := { modelId := ModelId.mkRelic "MINIATURE_TENT", rarity := .shop }
  let nav := mkNav [mailbox, tent] 100 [mkCard! "STRIKE_IRONCLAD" 1 1]
  let sRest : Expedition :=
    { nav := { nav with visited := [⟨3, 0⟩, ⟨3, 2⟩], currentCoord := ⟨3, 2⟩, runState.currentRoom := .restSite }
    , currentHp := 20, maxHp := 70, actCount := 3, phase := .room
    , standardRewardPools := some wave1CRewardPools }
  match sRest.step vanillaEffectEnv .restHeal with
  | .error _ => false
  | .ok sRew =>
      let potCount := sRew.rewards.countP fun
        | .independent (.potion _) _ => true | _ => false
      match settleRewardsToMap sRew >>= fun sBack => sBack.step vanillaEffectEnv (.restSmith 1) with
      | .ok sAfterSmith =>
          let smithed := (sAfterSmith.nav.runState.players[0]!).deck.any fun c => c.instanceId == 1 && c.upgradeLevel == 1
          sRew.phase == .rewards && sRew.resumeParent && sRew.parentRooms == [.restSite] &&
            sRew.currentHp == 41 && potCount == 2 &&
            sAfterSmith.phase == .room && sAfterSmith.nav.runState.currentRoom == .restSite && smithed
      | .error _ => false

private def testWarPaint : Bool :=
  let deck :=
    [ mkCard! "DEFEND_IRONCLAD" 1 1
    , mkCard! "STRIKE_IRONCLAD" 1 2
    , mkCard! "SHRUG_IT_OFF" 1 3
    , mkCard! "BATTLE_TRANCE" 1 4 ]
  let nav := mkNav [] 100 deck
  let rngBefore := rngCounter (nav.rngsFor 1).nonCombatGeneration
  match obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 70 70 10
      1 (ModelId.mkRelic "WAR_PAINT") none with
  | .error _ => false
  | .ok (nav1, _, _, _) =>
      let deck1 := (nav1.runState.players[0]!).deck
      let rngAfter := rngCounter (nav1.rngsFor 1).nonCombatGeneration
      let skillUpgrades := deck1.countP fun c => c.cardType == .skill && c.upgradeLevel == 1
      let attackUntouched := deck1.all fun c => c.cardType != .attack || c.upgradeLevel == 0
      deck1.map (·.instanceId) == [1, 2, 3, 4] &&
        skillUpgrades == 2 && attackUntouched && rngAfter > rngBefore

private def testWhetstone : Bool :=
  let deck :=
    [ mkCard! "STRIKE_IRONCLAD" 1 1
    , mkCard! "DEFEND_IRONCLAD" 1 2
    , mkCard! "BASH" 1 3
    , mkCard! "BODY_SLAM" 1 4 ]
  let nav := mkNav [] 100 deck
  let rngBefore := rngCounter (nav.rngsFor 1).nonCombatGeneration
  match obtainRunRelicWithState vanillaRunRelicRegistry lookupCardUpgrade nav 70 70 10
      1 (ModelId.mkRelic "WHETSTONE") none with
  | .error _ => false
  | .ok (nav1, _, _, _) =>
      let deck1 := (nav1.runState.players[0]!).deck
      let rngAfter := rngCounter (nav1.rngsFor 1).nonCombatGeneration
      let attackUpgrades := deck1.countP fun c => c.cardType == .attack && c.upgradeLevel == 1
      let skillUntouched := deck1.all fun c => c.cardType != .skill || c.upgradeLevel == 0
      deck1.map (·.instanceId) == [1, 2, 3, 4] &&
        attackUpgrades == 2 && skillUntouched && rngAfter > rngBefore

def allWave1CTests : List (String × Bool) :=
  [ ("shared_relic_amethyst_aubergine", testAmethystAubergine)
  , ("shared_relic_book_of_five_rings", testBookOfFiveRings)
  , ("shared_relic_bowler_hat", testBowlerHat)
  , ("shared_relic_cauldron", testCauldron)
  , ("shared_relic_dingy_rug", testDingyRug)
  , ("shared_relic_dollys_mirror", testDollysMirror)
  , ("shared_relic_dragon_fruit", testDragonFruit)
  , ("shared_relic_girya", testGirya)
  , ("shared_relic_juzu_bracelet", testJuzuBracelet)
  , ("shared_relic_lasting_candy", testLastingCandy)
  , ("shared_relic_lucky_fysh", testLuckyFysh)
  , ("shared_relic_miniature_tent", testMiniatureTent)
  , ("shared_relic_orrery", testOrrery)
  , ("shared_relic_royal_stamp", testRoyalStamp)
  , ("shared_relic_shovel", testShovel)
  , ("shared_relic_tiny_mailbox", testTinyMailbox)
  , ("shared_relic_war_paint", testWarPaint)
  , ("shared_relic_whetstone", testWhetstone)
  ]

end Sts2Tests.SharedRelicWave1CTests
