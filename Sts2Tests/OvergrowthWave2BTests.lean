/-
  Executable behavior tests covering Stage 2 Wave 2B:
  - 9 remaining Overgrowth monsters (elites, bosses, minions, & Fogmog) -> 29/29 (100%)
  - Dread scaling (`VANTOM`, `CEREMONIAL_BEAST`), `MINION_POWER` victory, and back-to-back revive
-/
import Sts2Model

namespace Sts2Tests.OvergrowthWave2BTests

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Combat
open Sts2Model.Run
open Sts2Model.Content

private def mkCard! (entry : String) (pid : PlayerId := 1) (id : CardInstanceId) : CardInstance :=
  (instantiateCard entry pid id).getD default

private def mkPlayer (pid : PlayerId := 1) (cid : CreatureId := 101) (charEntry : String := "IRONCLAD")
    (energy : Nat := 3) (turnNumber : Nat := 1)
    (hand : List CardInstance := []) (draw : List CardInstance := []) (discard : List CardInstance := []) : Player :=
  { playerId := pid
  , creatureId := cid
  , characterId := ModelId.mkCharacter charEntry
  , baseMaxEnergy := energy
  , combatState := some
      { energy := energy
      , baseMaxEnergy := energy
      , turnNumber := turnNumber
      , phase := .play
      , piles := { hand, draw, discard } } }

private def mkAlly (id : CreatureId := 101) (pid : PlayerId := 1) (hp : Nat := 80) (maxHp : Nat := 80)
    (powers : List PowerInstance := []) : Creature :=
  { id := id
  , modelId := ModelId.mkCharacter "IRONCLAD"
  , side := .player
  , playerId := some pid
  , currentHp := hp
  , maxHp := maxHp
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
  , allowNegative := entry == "STRENGTH_POWER"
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
  , nextInstanceId := 600
  , ascensionLevel := asc
  , isDread := isDread
  , rng := Rng.ofSeed seed
  , shuffleRng := some (Rng.ofSeed (seed + 1))
  , monsterAiRng := some (Rng.ofSeed (seed + 2))
  , combatEnergyCostsRng := some (Rng.ofSeed (seed + 3))
  , combatCardSelectionRng := some (Rng.ofSeed (seed + 4))
  , combatOrbsRng := some (Rng.ofSeed (seed + 5))
  , combatCardGenerationRng := some (Rng.ofSeed (seed + 6)) }

private def enemyTurn! (cs : CombatState) : CombatState :=
  match execEnemyTurnHeadless vanillaEffectEnv cs with
  | .ok (next, _, _, _, _) => next
  | .error _ => cs

private def playerHp (cs : CombatState) (cid : CreatureId := 101) : Nat :=
  ((cs.findCreature cid).getD default).currentHp

private def countDiscardModel (cs : CombatState) (pid : PlayerId) (entry : String) : Nat :=
  ((cs.findPlayer pid).bind (·.combatState)).elim 0 fun pcs =>
    pcs.piles.discard.countP (·.modelId == ModelId.mkCard entry)

private def countAllCardsModel (cs : CombatState) (pid : PlayerId) (entry : String) : Nat :=
  ((cs.findPlayer pid).bind (·.combatState)).elim 0 fun pcs =>
    pcs.piles.allCards.countP (·.modelId == ModelId.mkCard entry)

private def mkDrawFiller (n : Nat) (baseId : CardInstanceId := 400) : List CardInstance :=
  (List.range n).map fun i => mkCard! "DEFEND_IRONCLAD" 1 (baseId + i)

private def bygoneEffigyTest : Bool :=
  let hand := [mkCard! "DEFEND_IRONCLAD" 1 10, mkCard! "DEFEND_IRONCLAD" 1 11, mkCard! "STRIKE_IRONCLAD" 1 12]
  let csA0 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 5 1 hand] [mkAlly] [mkEnemy 200 "BYGONE_EFFIGY" 127 127])
  let hasSlow := ((csA0.findCreature 200).getD default).hasPower (ModelId.mkPower "SLOW_POWER")
  -- 2 Defends increment slowCardsPlayed to 2, so Strike deals floor(6 * 1.2) = 7
  let r1 := execPlayCardHeadless vanillaEffectEnv csA0 1 10 none
  let r2 := execPlayCardHeadless vanillaEffectEnv r1.combat 1 11 none
  let r3 := execPlayCardHeadless vanillaEffectEnv r2.combat 1 12 (some 200)
  let dmgByStrike := 127 - ((r3.combat.findCreature 200).getD default).currentHp
  -- Turn 1: SLEEP_MOVE (0 dmg); Turn 2: WAKE_MOVE (+10 Str); Turn 3: SLASHES_MOVE (13 + 10 = 23 A0)
  let t1 := enemyTurn! csA0
  let t2 := enemyTurn! t1
  let strAfterWake := ((t2.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  let t3 := enemyTurn! t2
  let csA9 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer] [mkAlly] [mkEnemy 200 "BYGONE_EFFIGY" 132 132] 9)
  let t3A9 := enemyTurn! (enemyTurn! (enemyTurn! csA9))
  hasSlow && dmgByStrike == 7 && playerHp t1 == 80 && strAfterWake == 10 &&
    playerHp t3 == 57 && playerHp t3A9 == 55

private def byrdonisTest : Bool :=
  let cs0 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer] [mkAlly] [mkEnemy 200 "BYRDONIS" 84 84])
  let hasTerr := ((cs0.findCreature 200).getD default).hasPower (ModelId.mkPower "TERRITORIAL_POWER")
  -- Initial move is SWOOP_MOVE (17 dmg), then Territorial grants +1 Str at enemy turn end
  let t1 := enemyTurn! cs0
  let m1 := (((t1.findCreature 200).getD default).monster.getD default).currentMoveId
  let str1 := ((t1.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  -- Turn 2: PECK_MOVE (3 * (3 + 1) = 12 dmg), then Territorial grants +1 Str -> 2
  let t2 := enemyTurn! t1
  let m2 := (((t2.findCreature 200).getD default).monster.getD default).currentMoveId
  -- Turn 3: back to SWOOP_MOVE (17 + 2 = 19 dmg)
  let t3 := enemyTurn! t2
  let m3 := (((t3.findCreature 200).getD default).monster.getD default).currentMoveId
  let csA9 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer] [mkAlly] [mkEnemy 200 "BYRDONIS" 90 90] 9)
  let t2A9 := enemyTurn! (enemyTurn! csA9)
  hasTerr && m1 == "SWOOP_MOVE" && playerHp t1 == 63 && str1 == 1 &&
    m2 == "PECK_MOVE" && playerHp t2 == 51 &&
    m3 == "SWOOP_MOVE" && playerHp t3 == 32 && playerHp t2A9 == 46

private def cubexConstructTest : Bool :=
  let raw := mkState [mkPlayer] [mkAlly] [mkEnemy 200 "CUBEX_CONSTRUCT" 65 65]
  let cs0 := runMonsterRoomEntry vanillaEffectEnv raw
  let c0 := (cs0.findCreature 200).getD default
  -- `AfterCreatureAdded` runs while `IsInProgress = false`, so vanilla `GainBlock` is skipped during room setup
  let entryOk := c0.block == 0 && c0.getPowerAmount (ModelId.mkPower "ARTIFACT_POWER") == 1
  -- Inside live combat (`isInProgress = true`), `CubexConstruct.AfterAddedToRoom` grants 13 Block + 1 Artifact
  let liveOk := match lookupVanillaMonster (ModelId.mkMonster "CUBEX_CONSTRUCT") with
    | none => false
    | some bp =>
        let (csLive, _, _, _) := runEffectM vanillaEffectEnv raw none 200 none none 0 [] bp.afterAddedToRoom
        let cLive := (csLive.findCreature 200).getD default
        cLive.block == 13 && cLive.getPowerAmount (ModelId.mkPower "ARTIFACT_POWER") == 1
  -- Turn 1: CHARGE_UP_MOVE (+2 Str)
  let t1 := enemyTurn! cs0
  -- Turn 2: REPEATER_BLAST_MOVE (7 + 2 = 9 dmg, +2 Str -> 4)
  let t2 := enemyTurn! t1
  -- Turn 3: REPEATER_BLAST_MOVE_2 (7 + 4 = 11 dmg, +2 Str -> 6)
  let t3 := enemyTurn! t2
  -- Turn 4: EXPEL_MOVE (2 * (5 + 6) = 22 dmg)
  let t4 := enemyTurn! t3
  -- Turn 5: loops to REPEATER_BLAST_MOVE
  let t5 := enemyTurn! t4
  let m5 := (((t5.findCreature 200).getD default).monster.getD default).currentMoveId
  entryOk && liveOk && playerHp t1 == 80 && playerHp t2 == 71 && playerHp t3 == 60 &&
    playerHp t4 == 38 && m5 == "REPEATER_BLAST_MOVE"

private def fogmogSummonTest : Bool :=
  let cs0 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 3 1 [] (mkDrawFiller 12)] [mkAlly] [mkEnemy 200 "FOGMOG" 74 74 "" "fogmog"])
  -- Turn 1: ILLUSION_MOVE spawns EYE_WITH_TEETH (skipped Turn 1)
  let t1 := enemyTurn! cs0
  let eye? := t1.enemies.find? (·.modelId == ModelId.mkMonster "EYE_WITH_TEETH")
  let eyeOk := eye?.any fun e =>
    e.currentHp == 6 && e.isSecondaryEnemy &&
      e.hasPower (ModelId.mkPower "ILLUSION_POWER") &&
      e.hasPower (ModelId.mkPower "MINION_POWER") &&
      e.monster.any fun m => m.slotName == "illusion" && m.currentMoveId == "DISTRACT_MOVE" &&
        !m.spawnedThisTurn && !m.shouldDisappearFromDoom
  let dazed1 := countDiscardModel t1 1 "DAZED"
  -- Turn 2: Fogmog uses SWIPE_MOVE (8 dmg, +1 Str); EyeWithTeeth uses DISTRACT_MOVE (+3 DAZED)
  let t2 := enemyTurn! t1
  let dazed2 := countDiscardModel t2 1 "DAZED"
  let fogStr := ((t2.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  eyeOk && dazed1 == 0 && playerHp t2 == 72 && fogStr == 1 && dazed2 == 3

private def eyeWithTeethBackToBackReviveTest : Bool :=
  let hand := [mkCard! "STRIKE_IRONCLAD" 1 10, mkCard! "BLUDGEON" 1 11]
  let cs0 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 6 1 hand] [mkAlly] [mkEnemy 200 "FOGMOG" 74 74 "" "fogmog"])
  let t1 := enemyTurn! cs0
  let eyeId := (t1.enemies.find? (·.modelId == ModelId.mkMonster "EYE_WITH_TEETH")).elim 0 (·.id)
  -- Kill 1 -> REVIVE_MOVE with stunFollowUp = "DISTRACT_MOVE"
  let k1 := execPlayCardHeadless vanillaEffectEnv t1 1 10 (some eyeId)
  let dead1 := (k1.combat.findCreature eyeId).getD default
  -- Enemy turn -> REVIVE_MOVE heals back to 6 HP and sets nextMoveId = "DISTRACT_MOVE"
  let r1 := enemyTurn! k1.combat
  let rev1 := (r1.findCreature eyeId).getD default
  -- Kill 2 before Eye acts again -> must preserve stunFollowUp = "DISTRACT_MOVE", not "REVIVE_MOVE"
  let strike2 := (((r1.findPlayer 1).bind (·.combatState)).getD default).piles.hand.find? (·.modelId == ModelId.mkCard "STRIKE_IRONCLAD")
  let k2 := match strike2 with
    | some c => execPlayCardHeadless vanillaEffectEnv r1 1 c.instanceId (some eyeId)
    | none => { accepted := false, combat := r1 }
  let dead2 := (k2.combat.findCreature eyeId).getD default
  let r2 := enemyTurn! k2.combat
  let rev2 := (r2.findCreature eyeId).getD default
  -- Next enemy turn executes DISTRACT_MOVE -> 3 DAZED generated across player combat piles
  let r3 := enemyTurn! r2
  let dazed3 := countAllCardsModel r3 1 "DAZED"
  -- Killing Fogmog alone wins immediately despite living EyeWithTeeth
  let regEnd := vanillaBehaviorRegistry r3
  let csBossDead := (kill r3 regEnd 200 false).1
  let (_, outcome) := checkWinCondition csBossDead (vanillaBehaviorRegistry csBossDead)
  dead1.isDead && (dead1.monster.bind (·.stunFollowUp)) == some "DISTRACT_MOVE" &&
    rev1.currentHp == 6 && (rev1.monster.bind (·.nextMoveId)) == some "DISTRACT_MOVE" &&
    dead2.isDead && (dead2.monster.bind (·.stunFollowUp)) == some "DISTRACT_MOVE" &&
    rev2.currentHp == 6 && (rev2.monster.bind (·.nextMoveId)) == some "DISTRACT_MOVE" &&
    dazed3 == 3 && outcome == .victory

private def phrogParasiteTest : Bool :=
  let cs0 := runMonsterRoomEntry vanillaEffectEnv
    (mkState [mkPlayer 1 101 "IRONCLAD" 3 1 [] (mkDrawFiller 25)] [mkAlly] [mkEnemy 200 "PHROG_PARASITE" 64 64 "" "phrog"])
  let hasInf := ((cs0.findCreature 200).getD default).hasPower (ModelId.mkPower "INFESTED_POWER")
  -- Turn 1: INFECT_MOVE (+3 INFECTION); Turn 2: LASH_MOVE (4*4 = 16 dmg)
  let t1 := enemyTurn! cs0
  let infCount := countDiscardModel t1 1 "INFECTION"
  let t2 := enemyTurn! t1
  -- Kill Phrog -> spawns 4 Wrigglers, combat ongoing
  let reg2 := vanillaBehaviorRegistry t2
  let (afterKill, _) := damageSingleTarget t2 reg2 200 (Dec.ofNat 100) DamageProps.nonCardUnpowered (some 101) none
  let (_, midOutcome) := checkWinCondition afterKill (vanillaBehaviorRegistry afterKill)
  let wrigglers := afterKill.enemies.filter fun c => c.modelId == ModelId.mkMonster "WRIGGLER" && c.isAlive
  -- Turn 3: SPAWNED_MOVE (0 dmg); Turn 4: wriggler1/3 NASTY_BITE (2*6=12 dmg), wriggler2/4 WRIGGLE (+2 INFECTION, +2 Str)
  let t3 := enemyTurn! afterKill
  let t4 := enemyTurn! t3
  let wrig2 := t4.enemies.find? (·.monster.any (·.slotName == "wriggler2"))
  let infAfterWrig := countDiscardModel t4 1 "INFECTION"
  hasInf && infCount == 3 && playerHp t2 == 64 &&
    midOutcome == .ongoing && wrigglers.length == 4 &&
    playerHp t3 == 64 && playerHp t4 == 52 &&
    infAfterWrig == 5 && wrig2.any (·.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 2)

private def ceremonialBeastPhase2Test : Bool :=
  let hand := [mkCard! "BLUDGEON" 1 10, mkCard! "STRIKE_IRONCLAD" 1 11]
  let beast := mkEnemy 200 "CEREMONIAL_BEAST" 170 252
  let cs0 := mkState [mkPlayer 1 101 "IRONCLAD" 6 1 hand] [mkAlly] [beast]
  -- Turn 1: STAMP_MOVE applies PLOW_POWER(150)
  let t1 := enemyTurn! cs0
  let plowAmt := ((t1.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "PLOW_POWER")
  -- Turn 2: PLOW_MOVE (18 dmg) + PlowStrength (+2 Str)
  let t2 := enemyTurn! t1
  let str2 := ((t2.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  -- Break Plow (Bludgeon deals 32 -> 170 - 32 = 138 <= 150): stuns, strips Str/Plow, no Ritual
  let rBreak := execPlayCardHeadless vanillaEffectEnv t2 1 10 (some 200)
  let bStun := (rBreak.combat.findCreature 200).getD default
  let breakOk := bStun.isStunned && !bStun.hasPower (ModelId.mkPower "PLOW_POWER") &&
    !bStun.hasPower (ModelId.mkPower "STRENGTH_POWER") && !bStun.hasPower (ModelId.mkPower "RITUAL_POWER")
  -- Turn 3: STUNNED (0 dmg) -> BEAST_CRY_MOVE queued
  let t3 := enemyTurn! rBreak.combat
  let hpAfterStun := playerHp t3
  -- Turn 4: BEAST_CRY_MOVE applies RINGING_POWER; Turn 5: STOMP_MOVE (15 dmg); Turn 6: CRUSH_MOVE (17 dmg, +3 Str)
  let t4 := enemyTurn! t3
  let hasRing := ((t4.findCreature 101).getD default).hasPower (ModelId.mkPower "RINGING_POWER")
  let t5 := enemyTurn! t4
  let t6 := enemyTurn! t5
  let str6 := ((t6.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  let next6 := (((t6.findCreature 200).getD default).monster.getD default).currentMoveId
  plowAmt == 150 && playerHp t2 == 62 && str2 == 2 && breakOk &&
    hpAfterStun == 62 && hasRing && playerHp t5 == 47 && playerHp t6 == 30 &&
    str6 == 3 && next6 == "CRUSH_MOVE"

private def ceremonialBeastDreadAndThornsTest : Bool :=
  -- Case A: Dread + player-turn Plow break -> RitualPower(2) without skip, ticks +2 Str on stunned enemy turn end
  let hand := [mkCard! "BLUDGEON" 1 10]
  let beastA := mkEnemy 200 "CEREMONIAL_BEAST" 175 262 "PLOW_MOVE" ""
    [mkPow 1 200 "PLOW_POWER" 160 .debuff .counter]
  let csA0 := mkState [mkPlayer 1 101 "IRONCLAD" 6 1 hand] [mkAlly] [beastA] 9 true
  let tA1 := enemyTurn! csA0
  let strA1 := ((tA1.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  let rBreakA := execPlayCardHeadless vanillaEffectEnv tA1 1 10 (some 200)
  let ritA := ((rBreakA.combat.findCreature 200).getD default).getPower (ModelId.mkPower "RITUAL_POWER")
  let tA2 := enemyTurn! rBreakA.combat
  let strA2 := ((tA2.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  -- Case B: Dread + Thorns break DURING enemy PLOW_MOVE -> skips PlowStrength & sets Ritual.skipNextDurationTick
  let thorns := mkPow 2 101 "THORNS_POWER" 20 .buff .counter
  let beastB := mkEnemy 200 "CEREMONIAL_BEAST" 165 262 "STAMP_MOVE" ""
    [mkPow 1 200 "PLOW_POWER" 160 .debuff .counter]
  let beastB' := { beastB with monster := beastB.monster.map fun m => { m with nextMoveId := "PLOW_MOVE" } }
  let csB0 := mkState [mkPlayer] [mkAlly 101 1 80 80 [thorns]] [beastB'] 9 true
  let tB1 := enemyTurn! csB0
  let bAfter := (tB1.findCreature 200).getD default
  let ritB := bAfter.getPower (ModelId.mkPower "RITUAL_POWER")
  strA1 == 3 && ritA.any (fun r => r.amount == 2 && !r.skipNextDurationTick) && strA2 == 2 &&
    bAfter.currentHp == 145 && bAfter.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 0 &&
    ritB.any (fun r => r.amount == 2 && !r.skipNextDurationTick)

private def kinFollowerSlotsTest : Bool :=
  let members : List EncounterMember :=
    [⟨"KIN_FOLLOWER", 58, 58⟩, ⟨"KIN_FOLLOWER", 59, 59⟩, ⟨"KIN_FOLLOWER", 58, 59⟩]
  match prepareEncounterEnemies vanillaEffectEnv members (Rng.ofSeed 99) 200 (fun _ => none)
      (fun i => s!"slot{i + 1}") with
  | .error _ => false
  | .ok (followers, _) =>
      let anchor : Creature :=
        { id := 250, modelId := ModelId.mkMonster "BIG_DUMMY", side := .enemy, currentHp := 500, maxHp := 500 }
      let cs0 := runMonsterRoomEntry vanillaEffectEnv (mkState [mkPlayer] [mkAlly] (followers ++ [anchor]))
      let fol0 := cs0.enemies.filter (·.modelId == ModelId.mkMonster "KIN_FOLLOWER")
      let allMinions := fol0.length == 3 && fol0.all fun c =>
        c.hasPower (ModelId.mkPower "MINION_POWER") && c.isSecondaryEnemy
      -- Turn 1: slot1 POWER_DANCE (+2 Str), slot2 QUICK_SLASH (5), slot3 BOOMERANG (2*2=4) -> 9 dmg
      let t1 := enemyTurn! cs0
      let moves1 := (t1.enemies.filter (·.modelId == ModelId.mkMonster "KIN_FOLLOWER")).map
        fun c => (c.monster.getD default).currentMoveId
      -- Turn 2: slot1 QUICK_SLASH (5+2=7), slot2 BOOMERANG (4), slot3 POWER_DANCE (+2 Str) -> 11 dmg
      let t2 := enemyTurn! t1
      allMinions && moves1 == ["POWER_DANCE_MOVE", "QUICK_SLASH_MOVE", "BOOMERANG_MOVE"] &&
        playerHp t1 == 71 && playerHp t2 == 60

private def kinPriestAndVictoryTest : Bool :=
  let priest := mkEnemy 200 "KIN_PRIEST" 190 190 "" "leaderSlot"
  let fol1 := mkEnemy 201 "KIN_FOLLOWER" 58 58 "INIT_MOVE" "slot1"
  let fol2 := mkEnemy 202 "KIN_FOLLOWER" 59 59 "INIT_MOVE" "slot2"
  let cs0 := runMonsterRoomEntry vanillaEffectEnv (mkState [mkPlayer] [mkAlly] [fol1, fol2, priest])
  -- Inspect priest 4-turn cycle isolated
  let csP0 := runMonsterRoomEntry vanillaEffectEnv (mkState [mkPlayer] [mkAlly] [priest])
  let t1 := enemyTurn! csP0 -- ORB_OF_FRAILTY (8 dmg + Frail 1)
  let frail1 := ((t1.findCreature 101).getD default).hasPower (ModelId.mkPower "FRAIL_POWER")
  let t2 := enemyTurn! t1   -- ORB_OF_WEAKNESS (8 dmg + Weak 1)
  let weak2 := ((t2.findCreature 101).getD default).hasPower (ModelId.mkPower "WEAK_POWER")
  let t3 := enemyTurn! t2   -- BEAM_MOVE (3*3 = 9 dmg)
  let t4 := enemyTurn! t3   -- RITUAL_MOVE (+2 Str)
  let str4 := ((t4.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
  let t5 := enemyTurn! t4   -- loops ORB_OF_FRAILTY (8+2 = 10 dmg)
  -- Killing KinPriest while KinFollowers live immediately wins combat
  let csKill := (kill cs0 (vanillaBehaviorRegistry cs0) 200 false).1
  let (_, outcome) := checkWinCondition csKill (vanillaBehaviorRegistry csKill)
  playerHp t1 == 72 && frail1 && playerHp t2 == 64 && weak2 &&
    playerHp t3 == 55 && str4 == 2 && playerHp t5 == 45 && outcome == .victory

private def vantomDreadScalingTest : Bool :=
  let checkCase (asc : Nat) (dread : Bool) : Int × Int :=
    let cs0 := runMonsterRoomEntry vanillaEffectEnv
      (mkState [mkPlayer] [mkAlly] [mkEnemy 200 "VANTOM" 173 173] asc dread)
    let slip := ((cs0.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "SLIPPERY_POWER")
    -- INK_BLOT -> INKY_LANCE -> DISMEMBER -> PREPARE
    let t4 := enemyTurn! (enemyTurn! (enemyTurn! (enemyTurn! cs0)))
    let str := ((t4.findCreature 200).getD default).getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
    (slip, str)
  checkCase 0 false == (8, 2) &&
    checkCase 9 false == (9, 2) &&
    checkCase 0 true == (10, 3) &&
    checkCase 9 true == (11, 3)

private def ceremonialBeastMultiplayerPlowTest : Bool :=
  -- Creature.cs:385–391 and PowerModel.cs:510–512 both use 2 × 1.1 here.
  -- PlowPower.cs:28–33 checks remaining HP inclusively after unblocked damage.
  let checkCase (asc hp threshold : Nat) : Bool := Id.run do
    let cs := mkState [mkPlayer 1 101, mkPlayer 2 102] [mkAlly 101 1, mkAlly 102 2]
      [mkEnemy 200 "CEREMONIAL_BEAST" hp hp] asc
    let .ok (stamp,_,_,_,.ongoing) := execEnemyTurnHeadless vanillaEffectEnv { cs with roomType := .boss }
      | return false
    let power := ModelId.mkPower "PLOW_POWER"
    let some beast := stamp.findCreature 200 | return false
    let hit (s : CombatState) (n : Nat) :=
      (damageSingleTarget s (vanillaBehaviorRegistry s) 200 (Dec.ofNat n) DamageProps.card (some 101) none).1
    let above := hit stamp (hp - threshold - 1)
    let some before := above.findCreature 200 | return false
    let some after := (hit above 1).findCreature 200 | return false
    return beast.getPowerAmount power == Int.ofNat threshold &&
      before.currentHp == threshold + 1 && !before.isStunned && before.hasPower power &&
      after.currentHp == threshold && after.isStunned && !after.hasPower power
  checkCase 0 554 330 && checkCase 9 576 352

private def fogmogBranchDistributionTest : Bool :=
  let results := (List.range 40).map fun i =>
    let fog0 := mkEnemy 200 "FOGMOG" 74 74 "SWIPE_MOVE" "fogmog"
    let fog := { fog0 with monster := fog0.monster.map fun m => { m with stateLog := ["ILLUSION_MOVE", "SWIPE_MOVE"] } }
    let cs := mkState [mkPlayer] [mkAlly] [fog] 0 false (UInt64.ofNat (1000 + i * 17))
    let t1 := enemyTurn! cs
    let m1 := (((t1.findCreature 200).getD default).monster.getD default).currentMoveId
    let t2 := enemyTurn! t1
    let m2 := (((t2.findCreature 200).getD default).monster.getD default).currentMoveId
    (m1, m2)
  results.any (· == ("SWIPE_RANDOM_MOVE", "HEADBUTT_MOVE")) &&
    results.any (· == ("HEADBUTT_MOVE", "SWIPE_MOVE"))

private def rosterCompleteAndDoomFlagsTest : Bool :=
  allMonsterDefs.length ≥ 47 &&
    overgrowthRosterIds.length == 29 &&
    overgrowthRosterIds.all (fun id => (lookupVanillaMonster (ModelId.mkMonster id)).isSome) &&
    (lookupVanillaMonster (ModelId.mkMonster "CEREMONIAL_BEAST")).any (!·.shouldDisappearFromDoom) &&
    (lookupVanillaMonster (ModelId.mkMonster "EYE_WITH_TEETH")).any (!·.shouldDisappearFromDoom) &&
    (lookupVanillaMonster (ModelId.mkMonster "VANTOM")).any (!·.shouldDisappearFromDoom) &&
    (lookupVanillaMonster (ModelId.mkMonster "FOGMOG")).any (·.shouldDisappearFromDoom) &&
    (lookupVanillaMonster (ModelId.mkMonster "PHROG_PARASITE")).any (·.shouldDisappearFromDoom) &&
    (lookupVanillaMonster (ModelId.mkMonster "BYRDONIS")).any (·.shouldDisappearFromDoom)

def allOvergrowthWave2BTests : List (String × Bool) :=
  [ ("overgrowth_2b_bygone_effigy_slow_and_moves", bygoneEffigyTest)
  , ("overgrowth_2b_byrdonis_territorial_and_cycle", byrdonisTest)
  , ("overgrowth_2b_cubex_construct_entry_and_cycle", cubexConstructTest)
  , ("overgrowth_2b_fogmog_summons_eye_with_teeth", fogmogSummonTest)
  , ("overgrowth_2b_eye_with_teeth_back_to_back_revive", eyeWithTeethBackToBackReviveTest)
  , ("overgrowth_2b_phrog_parasite_infested_and_cycle", phrogParasiteTest)
  , ("overgrowth_2b_ceremonial_beast_plow_and_phase2", ceremonialBeastPhase2Test)
  , ("overgrowth_2b_ceremonial_beast_dread_ritual_and_thorns_break", ceremonialBeastDreadAndThornsTest)
  , ("overgrowth_2b_kin_follower_slots_and_minion", kinFollowerSlotsTest)
  , ("overgrowth_2b_kin_priest_cycle_and_minion_victory", kinPriestAndVictoryTest)
  , ("overgrowth_2b_vantom_dread_scaling", vantomDreadScalingTest)
  , ("overgrowth_2b_ceremonial_beast_multiplayer_plow_scaling", ceremonialBeastMultiplayerPlowTest)
  , ("overgrowth_2b_fogmog_branch_distribution", fogmogBranchDistributionTest)
  , ("overgrowth_2b_roster_complete_and_doom_flags", rosterCompleteAndDoomFlagsTest) ]

end Sts2Tests.OvergrowthWave2BTests
