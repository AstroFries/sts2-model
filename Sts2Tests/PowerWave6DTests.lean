/-
  Executable unit tests covering all 13 Wave 6D pool-generation, transform,
  interactive choice, and card-generation Powers + 304/304 completeness check.
-/
import Sts2Model
import Sts2Model.Catalog.Powers

namespace Sts2Tests.PowerWave6DTests

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Combat
open Sts2Model.Content

private def mkCard! (entry : String) (pid : PlayerId := 1) (id : CardInstanceId) : CardInstance :=
  (instantiateCard entry pid id).getD default

private def mkPow (iid : PowerInstanceId) (entry : String) (oid : CreatureId) (amt : Int)
    (pType : PowerType := .buff) (sType : PowerStackType := .counter)
    (applier : Option CreatureId := none) (amtTurnStart : Int := amt) : PowerInstance :=
  { instanceId := iid, modelId := ModelId.mkPower entry, ownerId := oid
  , applierId := applier, powerType := pType, stackType := sType
  , amount := amt, amountOnTurnStart := amtTurnStart }

private def mkPlayer (pid : PlayerId := 1) (cid : CreatureId := 101) (charEntry : String := "IRONCLAD")
    (energy : Nat := 10) (hand : List CardInstance := []) (draw : List CardInstance := [])
    (discard : List CardInstance := []) : Player :=
  { playerId := pid, creatureId := cid, characterId := ModelId.mkCharacter charEntry
  , baseMaxEnergy := energy, baseOrbSlots := if charEntry == "DEFECT" then 3 else 0
  , potions := [none, none, none]
  , combatState := some
      { energy := energy, baseMaxEnergy := energy, turnNumber := 1, phase := .play
      , piles := { hand, draw, discard }
      , orbQueue := { capacity := 3 } } }

private def mkAlly (id : CreatureId := 101) (pid : PlayerId := 1) (charEntry : String := "IRONCLAD")
    (hp : Nat := 70) (maxHp : Nat := 70) (blk : Nat := 0)
    (powers : List PowerInstance := []) : Creature :=
  { id := id, modelId := ModelId.mkCharacter charEntry, side := .player, playerId := some pid
  , currentHp := hp, maxHp := maxHp, block := blk, powers := powers }

private def mkEnemy (id : CreatureId := 200) (hp : Nat := 80) (maxHp : Nat := 80) (blk : Nat := 0)
    (powers : List PowerInstance := []) : Creature :=
  { id := id, modelId := ModelId.mkMonster "BIG_DUMMY", side := .enemy
  , currentHp := hp, maxHp := maxHp, block := blk
  , monster := some { modelId := ModelId.mkMonster "BIG_DUMMY" }, powers := powers }

private def mkState (players : List Player) (allies : List Creature) (enemies : List Creature)
    (seed : UInt64 := 6064) : CombatState :=
  { combatId := 1, roundNumber := 1, currentSide := .player, isInProgress := true
  , players := players, allies := allies, enemies := enemies, nextInstanceId := 500
  , rng := Rng.ofSeed seed
  , shuffleRng := some (Rng.ofSeed (seed + 1))
  , combatEnergyCostsRng := some (Rng.ofSeed (seed + 2))
  , combatCardSelectionRng := some (Rng.ofSeed (seed + 3))
  , combatOrbsRng := some (Rng.ofSeed (seed + 4))
  , combatCardGenerationRng := some (Rng.ofSeed (seed + 5))
  , combatPotionGenerationRng := some (Rng.ofSeed (seed + 6)) }

private def findC (cs : CombatState) (cid : CreatureId) : Creature :=
  (cs.findCreature cid).getD default

private def pilesOf (cs : CombatState) (pid : PlayerId) : PlayerPiles :=
  ((cs.findPlayer pid).bind (·.combatState)).elim {} (·.piles)

-- 1. Aggression pulls up to Amount random Attacks from discard to hand and upgrades them
private def testAggression : Bool :=
  let a1 := mkCard! "STRIKE_IRONCLAD" 1 20
  let a2 := mkCard! "BASH" 1 21
  let sk := mkCard! "DEFEND_IRONCLAD" 1 22
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 (discard := [a1, a2, sk])
  let ally := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers := [mkPow 10 "AGGRESSION_POWER" 101 2])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  let cs1 := prepareSideTurn cs0 (vanillaBehaviorRegistry cs0) .player
  let hand := (pilesOf cs1 1).hand
  let disc := (pilesOf cs1 1).discard
  hand.length == 2 &&
    hand.all (fun c => c.cardType == .attack && c.upgradeLevel == 1) &&
    disc.map (·.instanceId) == [22] &&
    cs1.combatCardSelectionRng != cs0.combatCardSelectionRng

-- 2. Calamity generates Amount character Attack cards to hand on Attack play (and ignores Skill plays)
private def testCalamity : Bool :=
  let strike := mkCard! "STRIKE_IRONCLAD" 1 20
  let defend := mkCard! "DEFEND_IRONCLAD" 1 21
  let p1 := mkPlayer 1 101 "IRONCLAD" 5 (hand := [strike, defend])
  let ally := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers := [mkPow 10 "CALAMITY_POWER" 101 2])
  let cs0 := mkState [p1] [ally] [mkEnemy 200 100 100]
  -- Play Defend (Skill): Calamity generates 0 cards
  let rSkill := execPlayCardHeadless vanillaEffectEnv cs0 1 21 none
  -- Play Strike (Attack): Calamity generates 2 Ironclad Attack cards in hand
  let rAtk := execPlayCardHeadless vanillaEffectEnv rSkill.combat 1 20 (some 200)
  let handAtk := (pilesOf rAtk.combat 1).hand
  (pilesOf rSkill.combat 1).hand.map (·.instanceId) == [20] &&
    handAtk.length == 2 &&
    handAtk.all (·.cardType == .attack)

-- 3. CallOfTheVoid generates Amount Ethereal non-Basic/non-Ancient character cards before hand draw
private def testCallOfTheVoid : Bool :=
  let p1 := mkPlayer 1 101 "NECROBINDER" 3
  let ally := mkAlly 101 1 "NECROBINDER" 70 70 0 (powers := [mkPow 10 "CALL_OF_THE_VOID_POWER" 101 2])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  match setupPlayerTurn cs0 (vanillaBehaviorRegistry cs0) 1 0 with
  | .error _ => false
  | .ok cs1 =>
      let hand := (pilesOf cs1 1).hand
      hand.length == 2 &&
        hand.all (fun c => c.hasKeyword .ethereal && c.rarity != .basic && c.rarity != .ancient)

-- 4. CreativeAi generates Amount character Power cards before hand draw
private def testCreativeAi : Bool :=
  let p1 := mkPlayer 1 101 "DEFECT" 3
  let ally := mkAlly 101 1 "DEFECT" 70 70 0 (powers := [mkPow 10 "CREATIVE_AI_POWER" 101 2])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  match setupPlayerTurn cs0 (vanillaBehaviorRegistry cs0) 1 0 with
  | .error _ => false
  | .ok cs1 =>
      let hand := (pilesOf cs1 1).hand
      hand.length == 2 && hand.all (·.cardType == .power)

-- 5. Ecstasy transforms up to Amount Sadness cards in hand into Joy at AfterPlayerTurnStart
private def testEcstasy : Bool :=
  let sad1 := mkCard! "SADNESS" 1 20
  let sad2 := mkCard! "SADNESS" 1 21
  let strike := mkCard! "STRIKE_IRONCLAD" 1 22
  let p1 := mkPlayer 1 101 "FOOL" 3 (hand := [sad1, sad2, strike])
  let ally := mkAlly 101 1 "FOOL" 70 70 0 (powers := [mkPow 10 "ECSTASY_POWER" 101 1])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  match setupPlayerTurn cs0 (vanillaBehaviorRegistry cs0) 1 0 with
  | .error _ => false
  | .ok cs1 =>
      let hand := (pilesOf cs1 1).hand
      hand.countP (·.modelId.entry == "JOY") == 1 &&
        hand.countP (·.modelId.entry == "SADNESS") == 1 &&
        hand.countP (·.modelId.entry == "STRIKE_IRONCLAD") == 1

-- 6. Entropy suspends at turn start for Amount hand choices and transforms chosen card randomly
private def testEntropy : Bool :=
  let strike := mkCard! "STRIKE_IRONCLAD" 1 20
  let defend := mkCard! "DEFEND_IRONCLAD" 1 21
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 (draw := [strike, defend])
  let ally := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers := [mkPow 10 "ENTROPY_POWER" 101 1])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  match setupPlayerTurnResumable vanillaEffectEnv cs0 1 2 with
  | .error _ => false
  | .ok rWait =>
      match rWait.pending with
      | none => false
      | some p =>
          match resumeCardPlay vanillaEffectEnv rWait.combat p 0 [(1, p.choiceId, .cards [20])] rWait.sync with
          | .error _ => false
          | .ok rDone =>
              let hand := (pilesOf rDone.combat 1).hand
              rDone.pending.isNone &&
                hand.length == 2 &&
                hand.any (·.instanceId == 21) &&
                !hand.any (·.instanceId == 20)

-- 7. ForegoneConclusion lets player choose Amount cards from draw into hand before hand draw & removes self
private def testForegoneConclusion : Bool :=
  let d1 := mkCard! "STRIKE_IRONCLAD" 1 20
  let d2 := mkCard! "BASH" 1 21
  let d3 := mkCard! "DEFEND_IRONCLAD" 1 22
  let p1 := mkPlayer 1 101 "REGENT" 3 (draw := [d1, d2, d3])
  let ally := mkAlly 101 1 "REGENT" 70 70 0 (powers := [mkPow 10 "FOREGONE_CONCLUSION_POWER" 101 1])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  match setupPlayerTurnResumable vanillaEffectEnv cs0 1 1 with
  | .error _ => false
  | .ok rWait =>
      match rWait.pending with
      | none => false
      | some p =>
          -- Pick BASH (21) via ForegoneConclusion, then normal draw of 1 draws top of remaining draw (20)
          match resumeCardPlay vanillaEffectEnv rWait.combat p 0 [(1, p.choiceId, .cards [21])] rWait.sync with
          | .error _ => false
          | .ok rDone =>
              let handIds := (pilesOf rDone.combat 1).hand.map (·.instanceId)
              rDone.pending.isNone &&
                handIds == [21, 20] &&
                !(findC rDone.combat 101).hasPower (ModelId.mkPower "FOREGONE_CONCLUSION_POWER")

-- 8. HelloWorld uses amountOnTurnStart to generate distinct Common character cards before hand draw
private def testHelloWorld : Bool :=
  let p1 := mkPlayer 1 101 "DEFECT" 3
  let ally := mkAlly 101 1 "DEFECT" 70 70 0
    (powers := [mkPow 10 "HELLO_WORLD_POWER" 101 1 .buff .counter none 2])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  match setupPlayerTurn cs0 (vanillaBehaviorRegistry cs0) 1 0 with
  | .error _ => false
  | .ok cs1 =>
      let hand := (pilesOf cs1 1).hand
      let ids := hand.map (·.modelId.entry)
      hand.length == 2 &&
        ids.eraseDups.length == 2 &&
        hand.all (·.rarity == .common)

-- 9. Soulbound adds Amount Souls to owner's draw pile when applier generates a Soul without infinite recursion
private def testSoulbound : Bool :=
  let p1 := mkPlayer 1 101 "NECROBINDER" 3
  let p2 := mkPlayer 2 102 "IRONCLAD" 3 (draw := [mkCard! "STRIKE_IRONCLAD" 2 25])
  let a1 := mkAlly 101 1 "NECROBINDER" 70 70 0
  let a2 := mkAlly 102 2 "IRONCLAD" 70 70 0
    (powers := [mkPow 10 "SOULBOUND_POWER" 102 2 .buff .counter (some 101)])
  let cs0 := mkState [p1, p2] [a1, a2] [mkEnemy 200]
  let soul := mkCard! "SOUL" 1 30
  let cs1 := finishGeneratedCard vanillaBehaviorRegistry cs0 soul (some 1) .hand .bottom
  let p2Draw := (pilesOf cs1 2).draw
  (pilesOf cs1 1).hand.map (·.instanceId) == [30] &&
    p2Draw.countP (·.modelId.entry == "SOUL") == 2 &&
    p2Draw.length == 3

-- 10. SpectrumShift generates Amount distinct Colorless cards to hand before hand draw
private def testSpectrumShift : Bool :=
  let p1 := mkPlayer 1 101 "REGENT" 3
  let ally := mkAlly 101 1 "REGENT" 70 70 0 (powers := [mkPow 10 "SPECTRUM_SHIFT_POWER" 101 2])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  match setupPlayerTurn cs0 (vanillaBehaviorRegistry cs0) 1 0 with
  | .error _ => false
  | .ok cs1 =>
      let hand := (pilesOf cs1 1).hand
      let ids := hand.map (·.modelId.entry)
      hand.length == 2 &&
        ids.eraseDups.length == 2 &&
        hand.all fun c => (vanillaBehaviorRegistry cs1 c.modelId).isColorlessCard

-- 11. Stratagem suspends when shuffle happens during draw to let player choose Amount draw cards into hand
private def testStratagem : Bool :=
  let c1 := mkCard! "STRIKE_IRONCLAD" 1 20
  let c2 := mkCard! "BASH" 1 21
  let c3 := mkCard! "DEFEND_IRONCLAD" 1 22
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 (draw := []) (discard := [c1, c2, c3])
  let ally := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers := [mkPow 10 "STRATAGEM_POWER" 101 1])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  -- Drawing 1 card triggers discard->draw shuffle -> Stratagem pauses to pick 1 card (pick BASH=21), then draws 1 more
  match setupPlayerTurnResumable vanillaEffectEnv cs0 1 1 with
  | .error _ => false
  | .ok rWait =>
      match rWait.pending with
      | none => false
      | some p =>
          match resumeCardPlay vanillaEffectEnv rWait.combat p 0 [(1, p.choiceId, .cards [21])] rWait.sync with
          | .error _ => false
          | .ok rDone =>
              let handIds := (pilesOf rDone.combat 1).hand.map (·.instanceId)
              rDone.pending.isNone && handIds.length == 2 && handIds.contains 21

-- 12. TrashToTreasure channels random orbs on owner-created Status cards only (ignores Aeonglass null-creator Wither!)
private def testTrashToTreasure : Bool :=
  let p1 := mkPlayer 1 101 "DEFECT" 3
  let ally := mkAlly 101 1 "DEFECT" 70 70 0 (powers :=
    [mkPow 10 "TRASH_TO_TREASURE_POWER" 101 2, mkPow 11 "AEONGLASS_DOMINION_POWER" 101 1 .debuff])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  -- AeonglassDominion generates Wither with creator = null -> TrashToTreasure MUST NOT channel orbs!
  let okNullCreator := match setupPlayerTurn cs0 (vanillaBehaviorRegistry cs0) 1 0 with
    | .error _ => false
    | .ok csAeo =>
        (((csAeo.findPlayer 1).bind (·.combatState)).elim [] (·.orbQueue.orbs)).isEmpty
  -- Player-created Burn (Status) -> channels 2 random orbs!
  let burn := mkCard! "BURN" 1 30
  let csBurn := finishGeneratedCard vanillaBehaviorRegistry cs0 burn (some 1) .discard .bottom
  let orbsAfterBurn := ((csBurn.findPlayer 1).bind (·.combatState)).elim [] (·.orbQueue.orbs)
  -- Player-created Strike (non-Status) -> channels 0 orbs!
  let strike := mkCard! "STRIKE_IRONCLAD" 1 31
  let csStrike := finishGeneratedCard vanillaBehaviorRegistry cs0 strike (some 1) .hand .bottom
  let orbsAfterStrike := ((csStrike.findPlayer 1).bind (·.combatState)).elim [] (·.orbQueue.orbs)
  okNullCreator && orbsAfterBurn.length == 2 && orbsAfterStrike.isEmpty

-- 13. Tyranny adds +Amount hand draw, suspends to exhaust Amount hand cards, and 304/304 Powers are modeled
private def testTyrannyAndAll304Powers : Bool :=
  let c1 := mkCard! "STRIKE_IRONCLAD" 1 20
  let c2 := mkCard! "BASH" 1 21
  let c3 := mkCard! "DEFEND_IRONCLAD" 1 22
  let p1 := mkPlayer 1 101 "REGENT" 3 (draw := [c1, c2, c3])
  let ally := mkAlly 101 1 "REGENT" 70 70 0 (powers := [mkPow 10 "TYRANNY_POWER" 101 1])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  -- Base draw 2 + Tyranny(+1) = 3 drawn, then pauses to exhaust 1 card (exhaust 20)
  let okTyranny := match setupPlayerTurnResumable vanillaEffectEnv cs0 1 2 with
    | .error _ => false
    | .ok rWait =>
        match rWait.pending with
        | none => false
        | some p =>
            match resumeCardPlay vanillaEffectEnv rWait.combat p 0 [(1, p.choiceId, .cards [20])] rWait.sync with
            | .error _ => false
            | .ok rDone =>
                rDone.pending.isNone &&
                  (pilesOf rDone.combat 1).hand.map (·.instanceId) == [21, 22] &&
                  (pilesOf rDone.combat 1).exhaust.map (·.instanceId) == [20]
  let all304 := Sts2Model.Catalog.allPowers.length == 304 &&
    powerEntries.length == 282 &&
    Sts2Model.Catalog.allPowers.all fun e =>
      (lookupPowerBehavior e.id).isSome || (lookupTemporaryPower e.id).isSome
  okTyranny && all304

def allPowerWave6DTests : List (String × Bool) :=
  [ ("wave6d_aggression_pulls_and_upgrades_discard_attacks", testAggression)
  , ("wave6d_calamity_generates_attacks_on_attack_play", testCalamity)
  , ("wave6d_call_of_the_void_generates_ethereal_cards", testCallOfTheVoid)
  , ("wave6d_creative_ai_generates_power_cards", testCreativeAi)
  , ("wave6d_ecstasy_transforms_sadness_to_joy", testEcstasy)
  , ("wave6d_entropy_interactive_hand_transform", testEntropy)
  , ("wave6d_foregone_conclusion_interactive_draw_choice_and_remove", testForegoneConclusion)
  , ("wave6d_hello_world_amount_on_turn_start_distinct_commons", testHelloWorld)
  , ("wave6d_soulbound_adds_random_draw_souls_without_loop", testSoulbound)
  , ("wave6d_spectrum_shift_generates_distinct_colorless", testSpectrumShift)
  , ("wave6d_stratagem_interactive_shuffle_choose_draw", testStratagem)
  , ("wave6d_trash_to_treasure_owner_status_and_aeonglass_null_creator", testTrashToTreasure)
  , ("wave6d_tyranny_extra_draw_exhaust_and_all_304_powers_complete", testTyrannyAndAll304Powers)
  ]

end Sts2Tests.PowerWave6DTests
