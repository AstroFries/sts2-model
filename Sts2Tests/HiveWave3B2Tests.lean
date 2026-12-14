/-
  Executable behavior tests covering Stage 3B Wave 3B-2 (Act 2 `Hive` completion):
  - Remaining 9 Hive monsters -> 26/26 Act 2 / 69 total modeled
  - 14 new Hive powers + complete `REATTACH_POWER` revive/hit-block semantics
  - Multi-player scaling, Knowledge Demon choices, and Thieving Hopper steal/escape lifecycle
-/
import Sts2Model

namespace Sts2Tests.HiveWave3B2Tests

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Combat
open Sts2Model.Content

private def mkCard! (entry : String) (pid : PlayerId := 1) (id : CardInstanceId)
    (deckVer : Option CardInstanceId := none) : CardInstance :=
  match instantiateCard entry pid id with
  | some card => { card with deckVersionId := deckVer }
  | none => panic! s!"unknown Hive test card: {entry}"

private def mkPlayer (pid : PlayerId := 1) (cid : CreatureId := 101) (charEntry : String := "IRONCLAD")
    (energy : Nat := 3) (turnNumber : Nat := 1)
    (hand : List CardInstance := []) (draw : List CardInstance := []) (discard : List CardInstance := [])
    (deck : List CardInstance := []) (potions : List (Option PotionInstance) := []) : Player :=
  { playerId := pid
  , creatureId := cid
  , characterId := ModelId.mkCharacter charEntry
  , deck := deck
  , potions := potions
  , baseMaxEnergy := energy
  , combatState := some
      { energy := energy
      , baseMaxEnergy := energy
      , turnNumber := turnNumber
      , phase := .play
      , piles := { hand, draw, discard } } }

private def mkAlly (id : CreatureId := 101) (pid : PlayerId := 1) (hp : Nat := 120) (maxHp : Nat := 120)
    (block : Nat := 0) (powers : List PowerInstance := []) (charEntry : String := "IRONCLAD") : Creature :=
  { id := id
  , modelId := ModelId.mkCharacter charEntry
  , side := .player
  , playerId := some pid
  , currentHp := hp
  , maxHp := maxHp
  , block := block
  , powers := powers }

private def mkEnemy (id : CreatureId := 200) (entry : String := "BIG_DUMMY") (hp : Nat := 80)
    (maxHp : Nat := 80) (initMove : String := "") (slotName : String := "")
    (powers : List PowerInstance := []) : Creature :=
  let bp? := lookupVanillaMonster (ModelId.mkMonster entry)
  let startMove := if !initMove.isEmpty then initMove else bp?.elim "" (·.stateMachine.initialStateId)
  let doom := bp?.elim true (·.shouldDisappearFromDoom)
  { id := id
  , modelId := ModelId.mkMonster entry
  , side := .enemy
  , currentHp := hp
  , maxHp := maxHp
  , powers := powers
  , monster := some
      { modelId := ModelId.mkMonster entry
      , currentMoveId := startMove
      , slotName := slotName
      , shouldDisappearFromDoom := doom } }

private def mkPow (instId : PowerInstanceId) (ownerId : CreatureId) (entry : String) (amt : Int)
    (pType : PowerType := .buff) (sType : PowerStackType := .counter)
    (data : InternalData := {}) : PowerInstance :=
  { instanceId := instId
  , modelId := ModelId.mkPower entry
  , ownerId := ownerId
  , powerType := pType
  , stackType := sType
  , allowNegative := entry == "STRENGTH_POWER" || entry == "DEXTERITY_POWER"
  , amount := amt
  , internalData := data }

private def mkState (players : List Player) (allies : List Creature) (enemies : List Creature)
    (asc : Nat := 0) (isDread : Bool := false) (seed : UInt64 := 777) : CombatState :=
  { combatId := 1
  , roundNumber := 1
  , currentSide := .player
  , isInProgress := true
  , players := players
  , allies := allies
  , enemies := enemies
  , nextInstanceId := 700
  , ascensionLevel := asc
  , isDread := isDread
  , rng := Rng.ofSeed seed
  , shuffleRng := some (Rng.ofSeed (seed + 1))
  , monsterAiRng := some (Rng.ofSeed (seed + 2))
  , combatEnergyCostsRng := some (Rng.ofSeed (seed + 3))
  , combatCardSelectionRng := some (Rng.ofSeed (seed + 4))
  , combatOrbsRng := some (Rng.ofSeed (seed + 5))
  , combatCardGenerationRng := some (Rng.ofSeed (seed + 6))
  , nicheRng := some (Rng.ofSeed (seed + 7)) }

private def enemyTurn! (cs : CombatState) (stream : Sts2Model.Multiplayer.ChoiceStream := []) : CombatState :=
  match execEnemyTurnHeadless vanillaEffectEnv cs 0 stream with
  | .ok (next, _, _, _, _) => next
  | .error msg => panic! msg

private def stepTurns (n : Nat) (cs : CombatState) : CombatState :=
  n.fold (fun _ _ s => enemyTurn! s) cs

private def playerHp (cs : CombatState) (cid : CreatureId := 101) : Nat :=
  ((cs.findCreature cid).getD default).currentHp

private def creatureMove (cs : CombatState) (cid : CreatureId) : String :=
  (((cs.findCreature cid).bind (·.monster)).getD default).currentMoveId

private def mkDrawFiller (n : Nat) (pid : PlayerId := 1) (baseId : CardInstanceId := 400) : List CardInstance :=
  (List.range n).map fun i => mkCard! "DEFEND_IRONCLAD" pid (baseId + i)

-- 1. Crusher & Rocket cycles, Dread Plating (14) & Rocket Claw (+5), CrabRage (+6 Str, +99 Block)
private def kaiserCrabCycleAndDreadTest : Bool :=
  let cs0 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer] [mkAlly 101 1 200 200] [mkEnemy 200 "CRUSHER" 209 209, mkEnemy 201 "ROCKET" 199 199])
  -- Surrounded initially faces Right: Crusher (Left) gets 1.5x back-attack multiplier
  let t1 := enemyTurn! cs0
  let t2 := enemyTurn! t1
  let t3 := enemyTurn! t2
  let t4 := enemyTurn! t3
  let t5 := enemyTurn! t4
  let t6 := enemyTurn! t5
  let crusher5 := (t5.findCreature 200).getD default
  let rocket4 := (t4.findCreature 201).getD default
  -- Normal HP path: T1 18+3=21 (179), T2 6+18=24 (155), T3 9*2=18 (137), T4 33*1=33 (104), T5 14*1.5=21 (83)
  let hpPathOk :=
    playerHp t1 == 179 && playerHp t2 == 155 && playerHp t3 == 137 &&
    playerHp t4 == 104 && playerHp t5 == 83 &&
    crusher5.block == 18 && rocket4.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 2 &&
    creatureMove t6 200 == "THRASH_MOVE" && creatureMove t6 201 == "CALCULATING_MOVE"
  -- Dread A9 setup: both gain PLATING_POWER 14, Rocket Claw deals 40 base
  let csDread := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer] [mkAlly 101 1 200 200]
      [mkEnemy 200 "CRUSHER" 219 219, mkEnemy 201 "ROCKET" 209 209 "CHARGE_UP_MOVE"] 9 true)
  let platingOk :=
    ((csDread.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "PLATING_POWER") == 14 &&
    ((csDread.findCreature 201).getD default).getPowerAmount (ModelId.mkPower "PLATING_POWER") == 14
  let tD2 := enemyTurn! (enemyTurn! csDread) -- T1 ChargeUp (+3 Str), T2 Rocket Claw (40 + 3 = 43) + Crusher T1 (21) + T2 (6)
  let dreadDmgOk :=
    ((tD2.findCreature 201).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 3 &&
    playerHp tD2 == 130
  -- Kill Crusher -> Rocket triggers CrabRage (+6 Str, +99 Block, removes CrabRagePower)
  let csKill := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 3 1 [mkCard! "STRIKE_IRONCLAD" 1 10]]
      [mkAlly] [mkEnemy 200 "CRUSHER" 6 209, mkEnemy 201 "ROCKET" 199 199])
  let rKill := execPlayCardHeadless vanillaEffectEnv csKill 1 10 (some 200)
  let rocketAfter := (rKill.combat.findCreature 201).getD default
  let rageOk := rKill.accepted && rocketAfter.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 6 &&
    rocketAfter.block == 99 && !rocketAfter.hasPower (ModelId.mkPower "CRAB_RAGE_POWER")
  hpPathOk && platingOk && dreadDmgOk && rageOk

-- 2. Surrounded facing flip via Card play, Potion use (BeforePotionUsed), and auto-turn on death
private def surroundedFacingFlipAndAutoTurnTest : Bool :=
  let potWeak : PotionInstance := { modelId := ModelId.mkPotion "WEAK_POTION" }
  let cs0 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 3 1 [mkCard! "STRIKE_IRONCLAD" 1 10] (mkDrawFiller 10) [] [] [some potWeak]]
      [mkAlly 101 1 100 100]
      [mkEnemy 200 "CRUSHER" 209 209 "ENLARGING_STRIKE_MOVE", mkEnemy 201 "ROCKET" 199 199 "CALCULATING_MOVE"])
  -- Hit Crusher -> Surrounded flips facing Left (Rocket now gets 1.5x: 4*1 + 3*1.5 = 8 total)
  let rCard := execPlayCardHeadless vanillaEffectEnv cs0 1 10 (some 200)
  let facingLeft1 := (((rCard.combat.findCreature 101).getD default).getPower (ModelId.mkPower "SURROUNDED_POWER")).any
    (·.internalData.getBoolD InternalKey.surroundedFacingLeft false)
  let tLeft := enemyTurn! rCard.combat
  -- Use potion on Rocket -> flips facing back Right (surroundedFacingLeft = false)
  let rPot := execUsePotionResumable vanillaEffectEnv tLeft 1 0 (some 201)
  let facingLeft2 := (((rPot.combat.findCreature 101).getD default).getPower (ModelId.mkPower "SURROUNDED_POWER")).any
    (·.internalData.getBoolD InternalKey.surroundedFacingLeft false)
  -- Force facingLeft = true, then kill Left enemy (200) -> afterDeath auto-turns to Right enemy (201)
  let csPreDeath := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 3 1 [mkCard! "STRIKE_IRONCLAD" 1 10, mkCard! "STRIKE_IRONCLAD" 1 11]]
      [mkAlly] [mkEnemy 200 "CRUSHER" 12 209, mkEnemy 201 "ROCKET" 199 199])
  let rFlip := execPlayCardHeadless vanillaEffectEnv csPreDeath 1 10 (some 200)
  let rDeath := execPlayCardHeadless vanillaEffectEnv rFlip.combat 1 11 (some 200)
  let autoTurned := rFlip.accepted && rDeath.accepted &&
    (rFlip.combat.findCreature 200).any (·.currentHp == 6) &&
    !(rDeath.combat.hittableEnemies.any (·.id == 200)) &&
    ((rDeath.combat.findCreature 101).bind (·.getPower (ModelId.mkPower "SURROUNDED_POWER"))).any
      (!·.internalData.getBoolD InternalKey.surroundedFacingLeft false)
  facingLeft1 && playerHp tLeft == 92 && rPot.accepted && !facingLeft2 && autoTurned

-- 3. Decimillipede even-HP dedup, Reattach = 25 un-clamped, staggered move cycles & A9
private def decimillipedeDedupAndCycleTest : Bool :=
  let segs :=
    [ mkEnemy 200 "DECIMILLIPEDE_SEGMENT_FRONT" 46 46 "WRITHE_MOVE" "segment1"
    , mkEnemy 201 "DECIMILLIPEDE_SEGMENT_MIDDLE" 46 46 "BULK_MOVE" "segment2"
    , mkEnemy 202 "DECIMILLIPEDE_SEGMENT_BACK" 45 45 "CONSTRICT_MOVE" "segment3" ]
  let cs0 := runMonsterRoomEntry vanillaEffectEnv (mkState [mkPlayer] [mkAlly 101 1 120 120] segs)
  let hp200 := ((cs0.findCreature 200).getD default).maxHp
  let hp201 := ((cs0.findCreature 201).getD default).maxHp
  let hp202 := ((cs0.findCreature 202).getD default).maxHp
  let reattachAmt := ((cs0.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "REATTACH_POWER")
  -- Turn 1: Front WRITHE (5*2=10), Middle BULK (6 + Str 2), Back CONSTRICT (8 + Weak 1) => 24 dmg -> HP 96
  let t1 := enemyTurn! cs0
  let midStr := ((t1.findCreature 201).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  let pWeak := ((t1.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "WEAK_POWER")
  -- A9 check: Front WRITHE (6*2=12), Middle BULK (7), Back CONSTRICT (9) => 28 dmg -> HP 92
  let csA9 := runMonsterRoomEntry vanillaEffectEnv (mkState [mkPlayer] [mkAlly 101 1 120 120] segs 9)
  let tA9 := enemyTurn! csA9
  -- The first segment already sees the second's 46, so it wraps to 40. The last rounds 45 up, then skips both.
  let t2 := enemyTurn! t1
  hp200 == 40 && hp201 == 46 && hp202 == 42 &&
    reattachAmt == 25 && playerHp t1 == 96 && midStr == 2 && pWeak == 1 && playerHp tA9 == 92 &&
    creatureMove t2 200 == "CONSTRICT_MOVE" && creatureMove t2 201 == "WRITHE_MOVE" &&
    creatureMove t2 202 == "BULK_MOVE"

-- 4. Decimillipede death -> DEAD_MOVE + reviving hit-block + non-fatal -> REATTACH_MOVE -> last segment fatal
private def decimillipedeDeathReviveAndLastKillTest : Bool :=
  let hand := [mkCard! "THE_HUNT" 1 10, mkCard! "THE_HUNT" 1 11]
  let entered := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "SILENT" 3 1 hand (mkDrawFiller 12)]
      [mkAlly (charEntry := "SILENT")]
      [mkEnemy 200 "DECIMILLIPEDE_SEGMENT_FRONT" 42 42 "WRITHE_MOVE" "segment1",
       mkEnemy 201 "DECIMILLIPEDE_SEGMENT_BACK" 44 44 "CONSTRICT_MOVE" "segment2"])
  -- Room entry sets both max and current HP. Damage the segments only after that reset.
  let cs0 := { entered with enemies := entered.enemies.map fun c => { c with currentHp := 10 } }
  let rKill1 := execPlayCardHeadless vanillaEffectEnv cs0 1 10 (some 200)
  let seg200Dead := (rKill1.combat.findCreature 200).getD default
  let nonFatal1 := rKill1.accepted && rKill1.combat.isInProgress && rKill1.combat.extraCardRewards.isEmpty &&
    seg200Dead.isDead && seg200Dead.monster.any (·.nextMoveId == "DEAD_MOVE")
  -- While reviving, applyPower is blocked by ShouldAllowHitting = false
  let (_, blockedPow) := applyPower rKill1.combat (vanillaBehaviorRegistry rKill1.combat)
    (mkPow 0 200 "WEAK_POWER" 2 .debuff .counter) 200 (Dec.ofNat 2) (some 101)
  -- Enemy Turn 1: performs DEAD_MOVE (stays HP 0); Turn 2: performs REATTACH_MOVE (heals to 25 HP)
  let tDead := enemyTurn! rKill1.combat
  let tRevive := enemyTurn! tDead
  let seg200Revived := (tRevive.findCreature 200).getD default
  let revivedOk := creatureMove tDead 200 == "DEAD_MOVE" && playerHp tDead == 120 - 8 &&
    creatureMove tRevive 200 == "REATTACH_MOVE" && seg200Revived.currentHp == 25 &&
    !(seg200Revived.getPower (ModelId.mkPower "REATTACH_POWER")).any
      (·.internalData.getBoolD InternalKey.reattachReviving false)
  -- Branch before the revive: only the last living segment grants Fatal.
  let rFinal := execPlayCardHeadless vanillaEffectEnv rKill1.combat 1 11 (some 201)
  nonFatal1 && blockedPow.isNone && revivedOk && rFinal.accepted && rFinal.outcome == .victory &&
    rFinal.combat.extraCardRewards == [1]

-- 5. Entomancer cycle, PersonalHive cap at 3 + Str, powered & Osty attacks add Dazed, unpowered skips
private def entomancerPersonalHiveTest : Bool :=
  let potFire : PotionInstance := { modelId := ModelId.mkPotion "FIRE_POTION" }
  let csCycle := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 3 1 []
      (mkDrawFiller 10 ++ [mkCard! "STRIKE_IRONCLAD" 1 10] ++ mkDrawFiller 5 1 410) [] [] [some potFire]]
      [mkAlly 101 1 200 200] [mkEnemy 200 "ENTOMANCER" 145 145])
  -- T1 BEES (3*7=21 -> 179), T2 SPEAR (18 -> 161), T3 SPIT (Hive 2, Str 1)
  let t1 := enemyTurn! csCycle
  let t2 := enemyTurn! t1
  let t3 := enemyTurn! t2
  let t6 := stepTurns 3 t3 -- next SPIT: Hive 3, Str 2
  let t9 := stepTurns 3 t6 -- capped SPIT: Hive still 3, Str 2+2 = 4!
  let ent9 := (t9.findCreature 200).getD default
  let cycleOk :=
    playerHp t1 == 179 && playerHp t2 == 161 &&
    ent9.getPowerAmount (ModelId.mkPower "PERSONAL_HIVE_POWER") == 3 &&
    ent9.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 4
  -- Unpowered Fire Potion adds 0 Dazed; powered Strike against Hive 2 adds 2 Dazed to draw
  let rPot := execUsePotionResumable vanillaEffectEnv t3 1 0 (some 200)
  let drawAfterPot := (((rPot.combat.findPlayer 1).bind (·.combatState)).getD default).piles.draw.countP
    (·.modelId == ModelId.mkCard "DAZED")
  let rStrike := execPlayCardHeadless vanillaEffectEnv rPot.combat 1 10 (some 200)
  let drawAfterStrike := (((rStrike.combat.findPlayer 1).bind (·.combatState)).getD default).piles.draw.countP
    (·.modelId == ModelId.mkCard "DAZED")
  -- Osty attack ("POKE") attributes Dazed to petOwner's draw pile
  let osty : Creature :=
    { id := 190, modelId := ostyMonsterModelId, side := .player, petOwnerId := some 1, currentHp := 20, maxHp := 20 }
  let csOsty := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "NECROBINDER" 3 1 [mkCard! "POKE" 1 10] (mkDrawFiller 5)]
      [mkAlly 101 1 80 80 0 [] "NECROBINDER", osty] [mkEnemy 200 "ENTOMANCER" 145 145])
  let rOsty := execPlayCardHeadless vanillaEffectEnv csOsty 1 10 (some 200)
  let ostyDazed := (((rOsty.combat.findPlayer 1).bind (·.combatState)).getD default).piles.draw.countP
    (·.modelId == ModelId.mkCard "DAZED")
  cycleOk && rPot.accepted && drawAfterPot == 0 && rStrike.accepted && drawAfterStrike == 2 &&
    rStrike.combat.shuffleRng != rPot.combat.shuffleRng && rOsty.accepted && ostyDazed == 1

-- 6. Infested Prism VitalSpark: BeforeCombatStart afflicts Skills only, transform entry afflicts,
--    playing Tainted Skill applies growing TaintedPower, boosts powered hit, expires at enemy turn end, clears on death
private def infestedPrismVitalSparkAndTaintedTest : Bool :=
  let def1 := mkCard! "DEFEND_IRONCLAD" 1 10
  let strk1 := mkCard! "STRIKE_IRONCLAD" 1 11
  let strk2 := mkCard! "STRIKE_IRONCLAD" 1 12
  let csRaw := mkState [mkPlayer 1 101 "IRONCLAD" 5 1 [def1, strk1, strk2] (mkDrawFiller 6)]
    [mkAlly] [mkEnemy 200 "INFESTED_PRISM" 161 161]
  let rs : RunState := { currentRoom := .monster, players := csRaw.players }
  match beginCombatResumable vanillaEffectEnv csRaw rs (runMonsterRoomEntry vanillaEffectEnv) with
  | .error _ => false
  | .ok beginRes =>
      let hand0 := (((beginRes.combat.findPlayer 1).bind (·.combatState)).getD default).piles.hand
      let hasTainted (c : CardInstance) : Bool := c.affliction.any (·.modelId == ModelId.mkAffliction "TAINTED")
      let initAfflictOk := hand0.any (fun c => c.cardType == .skill && hasTainted c) &&
        hand0.all (fun c => c.cardType != .skill || hasTainted c) &&
        hand0.all (fun c => c.cardType != .attack || !hasTainted c)
      -- Transform an attack into a Skill -> VitalSpark afterCardEnteredCombat afflicts the new Skill
      match hand0.find? (·.cardType == .attack) with
      | none => false
      | some atk =>
          match transformCombatCard (vanillaBehaviorRegistry ·) beginRes.combat 1 atk.instanceId "DEFEND_IRONCLAD" .none with
          | .error _ | .ok (_, none) => false
          | .ok (csTr, some newCid) =>
              let newCardTainted := ((((csTr.findPlayer 1).bind (·.combatState)).getD default).piles.hand.find?
                (·.instanceId == newCid)).any hasTainted
              -- Play Tainted Skill -> gains TAINTED_POWER = 2; Prism JAB deals 15 + 2 = 17
              let rPlay := execPlayCardHeadless vanillaEffectEnv csTr 1 newCid none
              let taintedBefore := ((rPlay.combat.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "TAINTED_POWER")
              -- Clear player block first via custom update so we observe exact 17 unblocked dmg -> 120 - 17 = 103
              let csNoBlk := rPlay.combat.updateCreature 101 fun c => { c with block := 0 }
              let t1 := enemyTurn! csNoBlk
              let taintedExpired := !((t1.findCreature 101).getD default).hasPower (ModelId.mkPower "TAINTED_POWER")
              -- Advance to PULSATE_MOVE (T4): VitalSpark increases from 2 to 4
              let t4 := stepTurns 3 t1
              let sparkAmt4 := ((t4.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "VITAL_SPARK_POWER")
              -- Kill Prism by damage -> clears TAINTED affliction from remaining player Skills
              let csWeakPrism := t4.updateCreature 200 fun c => { c with currentHp := 5 }
              let strikeInHand := ((((csWeakPrism.findPlayer 1).bind (·.combatState)).getD default).piles.hand.find?
                (·.cardType == .attack)).map (·.instanceId)
              let killCleared := match strikeInHand with
                | none => false
                | some scid =>
                    let rKill := execPlayCardHeadless vanillaEffectEnv csWeakPrism 1 scid (some 200)
                    let skills := (((rKill.combat.findPlayer 1).bind (·.combatState)).getD default).piles.allCards.filter
                      (·.cardType == .skill)
                    rKill.outcome == .victory && skills.all (!hasTainted ·)
              initAfflictOk && newCardTainted && taintedBefore == 2 &&
                playerHp t1 == 103 && taintedExpired && sparkAmt4 == 4 && killCleared

-- 7. Knowledge Demon 3 curse cycles, Dread Disintegration 8/9/10, Ponder heal 30*players, skips Curse after 3, fail-fast choice
private def knowledgeDemonChoicesAndCycleTest : Bool :=
  let cs0 := mkState [mkPlayer 1 101 "IRONCLAD" 3 1 [] (mkDrawFiller 20)]
    [mkAlly 101 1 400 400] [mkEnemy 200 "KNOWLEDGE_DEMON" 379 379]
  let rejects := fun stream =>
    match execEnemyTurnHeadless vanillaEffectEnv cs0 0 stream with
    | .error msg => msg == "missing or invalid player choice for player 1"
    | .ok _ => false
  -- Cycle 1: choose Disintegration (0) -> 6; Ponder heals 30 & +2 Str
  let t1 := enemyTurn! cs0 [(1, 0, .index 0)]
  let d1 := ((t1.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "DISINTEGRATION_POWER")
  let t4 := stepTurns 3 (t1.updateCreature 200 fun c => { c with currentHp := 300 })
  let demonAfterPonder := (t4.findCreature 200).getD default
  -- Cycle 2: choose Sloth (1) -> SLOTH_POWER 3
  let t5Disint := enemyTurn! t4 [(1, 0, .index 0)]
  let d2 := ((t5Disint.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "DISINTEGRATION_POWER")
  let t5 := enemyTurn! t4 [(1, 0, .index 1)]
  let sloth2 := ((t5.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "SLOTH_POWER")
  -- Cycle 3: choose Disintegration (0) -> +8 (total 14), then T12 wraps to SLAP_MOVE (skipping CURSE)
  let t8 := stepTurns 3 t5
  let t9 := enemyTurn! t8 [(1, 0, .index 0)]
  let d3 := ((t9.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "DISINTEGRATION_POWER")
  let t13 := stepTurns 4 t9
  let t9Waste := enemyTurn! t8 [(1, 0, .index 1)]
  let waste := ((t9Waste.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "WASTE_AWAY_POWER")
  -- Dread Disintegration 8/9/10
  let csDread := mkState [mkPlayer 1 101 "IRONCLAD" 3 1 [] (mkDrawFiller 20)]
    [mkAlly 101 1 400 400] [mkEnemy 200 "KNOWLEDGE_DEMON" 399 399] 9 true
  let td1 := enemyTurn! csDread [(1, 0, .index 0)]
  let td5 := enemyTurn! (stepTurns 3 td1) [(1, 0, .index 0)]
  let td9 := enemyTurn! (stepTurns 3 td5) [(1, 0, .index 0)]
  let dreadDisint := [td1, td5, td9].map fun s =>
    ((s.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "DISINTEGRATION_POWER")
  rejects [] && rejects [(1, 0, .index 2)] && rejects [(1, 0, .skipped)] &&
    d1 == 6 && d2 == 13 && demonAfterPonder.currentHp == 330 &&
    demonAfterPonder.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 2 &&
    sloth2 == 3 && d3 == 14 && waste == 1 && creatureMove t13 200 == "SLAP_MOVE" &&
    dreadDisint == [8, 17, 27]

-- 8. Knowledge Demon curse powers: Disintegration late turn-end dmg, MindRot draw, Sloth 3-play cap & reset, WasteAway max energy
private def knowledgeDemonCursePowersTest : Bool :=
  let hand := (List.range 4).map fun i => mkCard! "DEFEND_IRONCLAD" 1 (10 + i)
  let cs0 := mkState
    [mkPlayer 1 101 "IRONCLAD" 5 1 hand (mkDrawFiller 10)]
    [mkAlly 101 1 80 80 4
      [ mkPow 50 101 "DISINTEGRATION_POWER" 6 .debuff .counter
      , mkPow 51 101 "MIND_ROT_POWER" 2 .debuff .counter
      , mkPow 52 101 "SLOTH_POWER" 3 .debuff .counter
      , mkPow 53 101 "WASTE_AWAY_POWER" 1 .debuff .counter ]]
    [mkEnemy 200 "BIG_DUMMY" 80 80]
  -- Play 3 Defends (+15 Block -> 4+15=19 Block); 4th Defend is blocked by SlothPower
  let r1 := execPlayCardHeadless vanillaEffectEnv cs0 1 10 none
  let r2 := execPlayCardHeadless vanillaEffectEnv r1.combat 1 11 none
  let r3 := execPlayCardHeadless vanillaEffectEnv r2.combat 1 12 none
  let r4Blocked := execPlayCardHeadless vanillaEffectEnv r3.combat 1 13 none
  -- End turn -> Disintegration fires AfterSideTurnEndLate against remaining 19 Block (absorbs 6 -> 13 Block);
  -- next turn setup: WasteAway max energy 5-1=4, MindRot draw 5-2=3, Sloth resets counter
  let afterDisint := match runSideTurnEndLifecycle r3.combat (vanillaBehaviorRegistry r3.combat) .player with
    | .ok (s, _) => s
    | .error msg => panic! msg
  let blkAfterDisint := ((afterDisint.findCreature 101).getD default).block
  let tNext := enemyTurn! r3.combat
  let pcsNext := ((tNext.findPlayer 1).bind (·.combatState)).getD default
  let nextFirstCard := pcsNext.piles.hand.head?.map (·.instanceId) |>.getD 0
  let rNextPlay := execPlayCardHeadless vanillaEffectEnv tNext 1 nextFirstCard none
  r1.accepted && r2.accepted && r3.accepted && !r4Blocked.accepted &&
    blkAfterDisint == 13 && playerHp tNext == 80 &&
    pcsNext.energy == 4 && pcsNext.piles.hand.length == 3 && rNextPlay.accepted

-- 9. Thieving Hopper 4-tier steal priority + Quest/non-deck skip + fail-fast RNG + EscapeArtist countdown + SwipePower return
private def thievingHopperPriorityStealAndReturnTest : Bool :=
  let quest := mkCard! "BYRDONIS_EGG" 1 1
  let basic := mkCard! "STRIKE_IRONCLAD" 1 2
  let uncommon := mkCard! "INFLAME" 1 3
  let rare := mkCard! "BARRICADE" 1 4
  let imbued := { mkCard! "INFLAME" 1 5 with enchantment := some { modelId := ModelId.mkEnchantment "IMBUED" } }
  let setup (eligible : List CardInstance) :=
    let deck := quest :: eligible
    let copies := deck.map fun c => { c with instanceId := c.instanceId + 20, deckVersionId := some c.instanceId }
    let draw := [mkCard! "BLUDGEON" 1 10, mkCard! "INFLAME" 1 11] ++ copies
    let p := mkPlayer 1 101 "IRONCLAD" 3 1 [] draw (mkDrawFiller 10) deck
    runMonsterRoomEntry vanillaEffectEnv (mkState [p] [mkAlly] [mkEnemy 200 "THIEVING_HOPPER" 32 79])
  let cs0 := setup [imbued, basic, rare, uncommon]
  let noRng := { cs0 with combatCardSelectionRng := none }
  let failMissingRng := match execEnemyTurnHeadless vanillaEffectEnv noRng with
    | .error msg => msg == "missing combat card selection RNG"
    | .ok _ => false
  let stole (s : CombatState) (expected : CardInstance) :=
    (s.findCreature 200).any (fun c => c.powers.any fun p =>
      p.modelId == ModelId.mkPower "SWIPE_POWER" && p.storedCard == some expected) &&
    (s.findPlayer 1).any fun p => !p.deck.contains expected &&
      p.combatState.any fun pcs => !pcs.piles.allCards.any (·.deckVersionId == some expected.instanceId)
  let t1 := enemyTurn! cs0
  let prioritiesOk := stole t1 uncommon && stole (enemyTurn! (setup [imbued, basic, rare])) rare &&
    stole (enemyTurn! (setup [imbued, basic])) basic && stole (enemyTurn! (setup [imbued])) imbued
  let skipped := setup []
  let afterSkip := enemyTurn! skipped
  let skippedOk := afterSkip.combatCardSelectionRng == skipped.combatCardSelectionRng &&
    (afterSkip.findPlayer 1).any (·.deck == [quest]) && playerHp afterSkip == 103
  let rKill := execPlayCardHeadless vanillaEffectEnv t1 1 10 (some 200)
  let returnedOk := rKill.accepted && rKill.outcome == .victory &&
    (rKill.combat.findPlayer 1).any (·.deck == [quest, imbued, basic, rare, uncommon])
  -- EscapeArtist decrements 5 -> 4 -> 3 -> 2 -> 1 and stays 1 on BigDummy
  let csEsc := mkState [mkPlayer] [mkAlly]
    [mkEnemy 200 "BIG_DUMMY" 80 80 "" "" [mkPow 10 200 "ESCAPE_ARTIST_POWER" 5]]
  let e1 := enemyTurn! csEsc
  let e4 := stepTurns 3 e1
  let e5 := enemyTurn! e4
  let escOk := ((e1.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "ESCAPE_ARTIST_POWER") == 4 &&
    ((e4.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "ESCAPE_ARTIST_POWER") == 1 &&
    ((e5.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "ESCAPE_ARTIST_POWER") == 1
  failMissingRng && prioritiesOk && skippedOk && returnedOk && escOk

-- 10. Thieving Hopper Flutter 0.5x powered dmg, stun at 0 preserving HAT_TRICK_MOVE, NAB_MOVE, & ESCAPE_MOVE
private def thievingHopperFlutterStunAndEscapeTest : Bool :=
  let uncDeck := mkCard! "INFLAME" 1 3
  let uncCombat := { uncDeck with instanceId := 24, deckVersionId := some 3 }
  let strikes := (List.range 5).map fun i => mkCard! "STRIKE_IRONCLAD" 1 (10 + i)
  let potFire : PotionInstance := { modelId := ModelId.mkPotion "FIRE_POTION" }
  let cs0 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 6 1 [] ([uncCombat] ++ mkDrawFiller 5 ++ strikes) [] [uncDeck] [some potFire]]
      [mkAlly 101 1 200 200] [mkEnemy 200 "THIEVING_HOPPER" 79 79])
  -- T1 THIEVERY_MOVE (steals Inflame, 17 dmg), T2 FLUTTER_MOVE (FLUTTER_POWER = 5)
  let t2 := stepTurns 2 cs0
  -- Unpowered Fire Potion deals full 20 dmg (79 -> 59) without decrementing FlutterPower
  let rPot := execUsePotionResumable vanillaEffectEnv t2 1 0 (some 200)
  let flutterAfterPot := ((rPot.combat.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "FLUTTER_POWER")
  -- Play 5 powered Strikes (6 * 0.5 = 3 each = 15 dmg -> 59 - 15 = 44); 5th stuns Hopper!
  let after5Strikes := (List.range 5).foldl (fun s i =>
    (execPlayCardHeadless vanillaEffectEnv s 1 (10 + i) (some 200)).combat) rPot.combat
  let hStun := (after5Strikes.findCreature 200).getD default
  let stunnedOk := (t2.findPlayer 1).any (·.deck.isEmpty) &&
    rPot.accepted && hStun.currentHp == 44 && flutterAfterPot == 5 &&
    !hStun.hasPower (ModelId.mkPower "FLUTTER_POWER") && hStun.isStunned &&
    hStun.monster.any (·.stunFollowUp == some "HAT_TRICK_MOVE")
  -- T3 STUNNED -> T4 HAT_TRICK_MOVE (21) -> T5 NAB_MOVE (14) -> T6 ESCAPE_MOVE (escaped, card NOT returned)
  let t3 := enemyTurn! after5Strikes
  let t4 := enemyTurn! t3
  let t5 := enemyTurn! t4
  let t6 := enemyTurn! t5
  let escapedDeck := ((t6.findPlayer 1).getD default).deck
  stunnedOk && creatureMove t3 200 == "STUNNED" && creatureMove t4 200 == "HAT_TRICK_MOVE" &&
    creatureMove t5 200 == "NAB_MOVE" &&
    t6.enemies.isEmpty && t6.escapedCreatures.length == 1 &&
    !escapedDeck.contains uncDeck

-- 11. 2-player multiplayer scaling: Reattach 60, Flutter 12, KnowledgeDemon Ponder heal 60 & independent Curse choices
private def hiveWave3B2MultiplayerScalingTest : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 1 [] (mkDrawFiller 10 1 400)
  let p2 := mkPlayer 2 102 "SILENT" 3 1 [] (mkDrawFiller 10 2 450)
  let csMp := runMonsterRoomEntry vanillaEffectEnv
    { (mkState [p1, p2] [mkAlly 101 1 120 120, mkAlly 102 2 120 120 0 [] "SILENT"]
      [ mkEnemy 200 "DECIMILLIPEDE_SEGMENT_FRONT" 46 46
      , mkEnemy 201 "THIEVING_HOPPER" 79 79 "FLUTTER_MOVE"
      , mkEnemy 202 "KNOWLEDGE_DEMON" 379 379 "CURSE_OF_KNOWLEDGE_MOVE" ]) with actIndex := 1 }
  let reattachMp := ((csMp.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "REATTACH_POWER")
  -- Enemy turn with independent player choices: p1 picks Disintegration (0), p2 picks MindRot (1)
  let t1 := enemyTurn! csMp [(2, 0, .index 1), (1, 0, .index 0)]
  let flutterMp := ((t1.findCreature 201).getD default).getPowerAmount (ModelId.mkPower "FLUTTER_POWER")
  let p1Disint := ((t1.findCreature 101).getD default).getPowerAmount (ModelId.mkPower "DISINTEGRATION_POWER")
  let p2MindRot := ((t1.findCreature 102).getD default).getPowerAmount (ModelId.mkPower "MIND_ROT_POWER")
  -- Advance KnowledgeDemon to PONDER_MOVE (T4): heals 30 * 2 = 60 HP
  let t3 := stepTurns 2 t1
  let t3Damaged := t3.updateCreature 202 fun c => { c with currentHp := 200 }
  let t4 := enemyTurn! t3Damaged
  let demonHpAfter := ((t4.findCreature 202).getD default).currentHp
  reattachMp == 60 && flutterMp == 12 && p1Disint == 6 && p2MindRot == 1 && demonHpAfter == 260

def allHiveWave3B2Tests : List (String × Bool) :=
  [ ("hive3b2_kaiser_crab_cycle_dread_rage", kaiserCrabCycleAndDreadTest)
  , ("hive3b2_surrounded_flip_potion_autodeath", surroundedFacingFlipAndAutoTurnTest)
  , ("hive3b2_decimillipede_dedup_cycle", decimillipedeDedupAndCycleTest)
  , ("hive3b2_decimillipede_death_revive_fatal", decimillipedeDeathReviveAndLastKillTest)
  , ("hive3b2_entomancer_personal_hive", entomancerPersonalHiveTest)
  , ("hive3b2_infested_prism_vital_spark_tainted", infestedPrismVitalSparkAndTaintedTest)
  , ("hive3b2_knowledge_demon_choices_cycle", knowledgeDemonChoicesAndCycleTest)
  , ("hive3b2_knowledge_demon_curse_powers", knowledgeDemonCursePowersTest)
  , ("hive3b2_thieving_hopper_steal_return", thievingHopperPriorityStealAndReturnTest)
  , ("hive3b2_thieving_hopper_flutter_stun_escape", thievingHopperFlutterStunAndEscapeTest)
  , ("hive3b2_multiplayer_scaling", hiveWave3B2MultiplayerScalingTest)
  ]

end Sts2Tests.HiveWave3B2Tests
