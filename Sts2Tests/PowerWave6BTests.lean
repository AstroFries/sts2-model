/-
  Executable unit tests covering all 23 Wave 6B combat-reaction, multiplayer tank/cover,
  block-trigger, damage-trigger, power-reaction, and combat-end-reward Powers.
-/
import Sts2Model
import Sts2Model.Run.Expedition

namespace Sts2Tests.PowerWave6BTests

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Combat
open Sts2Model.Content
open Sts2Model.Run

private def mkCard! (entry : String) (pid : PlayerId := 1) (id : CardInstanceId) : CardInstance :=
  (instantiateCard entry pid id).getD default

private def mkPow (iid : PowerInstanceId) (entry : String) (oid : CreatureId) (amt : Int)
    (pType : PowerType := .buff) (sType : PowerStackType := .counter)
    (applier : Option CreatureId := none) : PowerInstance :=
  { instanceId := iid, modelId := ModelId.mkPower entry, ownerId := oid
  , applierId := applier, powerType := pType, stackType := sType, amount := amt }

private def mkPlayer (pid : PlayerId := 1) (cid : CreatureId := 101) (charEntry : String := "IRONCLAD")
    (energy : Nat := 3) (hand : List CardInstance := []) (draw : List CardInstance := [])
    (orbs : List OrbInstance := []) (deck : List CardInstance := []) : Player :=
  { playerId := pid, creatureId := cid, characterId := ModelId.mkCharacter charEntry
  , baseMaxEnergy := energy, baseOrbSlots := if charEntry == "DEFECT" then 3 else 0
  , deck := deck, potions := [none, none, none]
  , combatState := some
      { energy := energy, baseMaxEnergy := energy, turnNumber := 1, phase := .play
      , piles := { hand, draw }
      , orbQueue := { capacity := max 3 orbs.length, orbs := orbs } } }

private def mkAlly (id : CreatureId := 101) (pid : PlayerId := 1) (charEntry : String := "IRONCLAD")
    (hp : Nat := 70) (maxHp : Nat := 70) (blk : Nat := 0)
    (powers : List PowerInstance := []) : Creature :=
  { id := id, modelId := ModelId.mkCharacter charEntry, side := .player, playerId := some pid
  , currentHp := hp, maxHp := maxHp, block := blk, powers := powers }

private def mkOsty (id : CreatureId := 150) (ownerPid : PlayerId := 1) (hp : Nat := 20) : Creature :=
  { id := id, modelId := ModelId.mkMonster "OSTY", side := .player, petOwnerId := some ownerPid
  , currentHp := hp, maxHp := hp, monster := some { modelId := ModelId.mkMonster "OSTY" } }

private def mkEnemy (id : CreatureId := 200) (hp : Nat := 80) (maxHp : Nat := 80) (blk : Nat := 0)
    (powers : List PowerInstance := []) : Creature :=
  { id := id, modelId := ModelId.mkMonster "BIG_DUMMY", side := .enemy
  , currentHp := hp, maxHp := maxHp, block := blk
  , monster := some { modelId := ModelId.mkMonster "BIG_DUMMY" }, powers := powers }

private def mkState (players : List Player) (allies : List Creature) (enemies : List Creature)
    (seed : UInt64 := 6062) : CombatState :=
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

private def endSide (cs : CombatState) (side : CombatSide) : CombatState :=
  match runSideTurnEndLifecycle cs (vanillaBehaviorRegistry cs) side with
  | .ok (s, _) => s
  | .error _ => default

-- 1. BeaconOfHope shares 50% block with living player teammates and does NOT infinitely bounce between two Beacons
private def testBeaconOfHope : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let p2 := mkPlayer 2 102 "SILENT"
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers := [mkPow 10 "BEACON_OF_HOPE_POWER" 101 1 .buff .single])
  let a2 := mkAlly 102 2 "SILENT" 70 70 0 (powers := [mkPow 11 "BEACON_OF_HOPE_POWER" 102 1 .buff .single])
  let cs0 := mkState [p1, p2] [a1, a2] [mkEnemy 200]
  -- P1 gains 10 block -> gives P2 5 unpowered block -> P2's Beacon gives P1 2 (5 * 0.5 = 2.5 -> 2) -> P1 flag blocks loop!
  let (cs1, _) := gainBlock cs0 (vanillaBehaviorRegistry cs0) 101 (Dec.ofNat 10) BlockProps.card none
  -- Also test < 2 block (50% < 1m) gives nothing
  let csSmall0 := mkState [p1, p2] [a1, a2] [mkEnemy 200]
  let (csSmall1, _) := gainBlock csSmall0 (vanillaBehaviorRegistry csSmall0) 101 (Dec.ofNat 1) BlockProps.card none
  (findC cs1 101).block == 12 && (findC cs1 102).block == 5 &&
    (findC csSmall1 101).block == 1 && (findC csSmall1 102).block == 0

-- 2. Juggernaut deals unpowered damage to random hittable enemy on positive block gain
private def testJuggernaut : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers := [mkPow 10 "JUGGERNAUT_POWER" 101 7])
  let cs0 := mkState [p1] [a1] [mkEnemy 200 50 50, mkEnemy 201 50 50]
  let (cs1, _) := gainBlock cs0 (vanillaBehaviorRegistry cs0) 101 (Dec.ofNat 5) BlockProps.card none
  let totalLost := (50 - (findC cs1 200).currentHp) + (50 - (findC cs1 201).currentHp)
  let (csZero, _) := gainBlock cs0 (vanillaBehaviorRegistry cs0) 101 Dec.zero BlockProps.card none
  let zeroLost := (50 - (findC csZero 200).currentHp) + (50 - (findC csZero 201).currentHp)
  totalLost == 7 && zeroLost == 0

-- 3. Compost grants energy to all living player teammates on enemy death (not ally death)
private def testCompost : Bool :=
  let p1 := mkPlayer 1 101 "SILENT" 2
  let p2 := mkPlayer 2 102 "IRONCLAD" 1
  let a1 := mkAlly 101 1 "SILENT" 70 70 0 (powers := [mkPow 10 "COMPOST_POWER" 101 2])
  let a2 := mkAlly 102 2 "IRONCLAD" 70 70 0
  let cs0 := mkState [p1, p2] [a1, a2] [mkEnemy 200 10 10, mkEnemy 201 50 50]
  let (cs1, _) := kill cs0 (vanillaBehaviorRegistry cs0) 200 true
  let e1 := ((cs1.findPlayer 1).bind (·.combatState)).map (·.energy)
  let e2 := ((cs1.findPlayer 2).bind (·.combatState)).map (·.energy)
  e1 == some 4 && e2 == some 3

-- 4. Covered & Intercept auto-install, damage 0x / (covered+1)x multipliers, pruning, and enemy turn expiry
private def testCoveredAndIntercept : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let p2 := mkPlayer 2 102 "SILENT"
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 0
  let a2 := mkAlly 102 2 "SILENT" 70 70 0
  let cs0 := mkState [p1, p2] [a1, a2] [mkEnemy 200 50 50]
  let covTmpl : PowerInstance :=
    { instanceId := 0, modelId := ModelId.mkPower "COVERED_POWER", ownerId := 102
    , powerType := .buff, stackType := .single, instanceType := .instanced }
  -- P1 (101) applies Covered to P2 (102) -> auto-creates Intercept on P1 covering [102]
  let (cs1, covOpt) := applyPower cs0 (vanillaBehaviorRegistry cs0) covTmpl 102 Dec.one (some 101)
  let reg1 := vanillaBehaviorRegistry cs1
  let hasInt := (findC cs1 101).hasPower (ModelId.mkPower "INTERCEPT_POWER")
  -- Powered attack on Covered P2 deals 0; powered attack on Intercept P1 deals 2x (1 covered + 1)
  let (_, rCov) := damageSingleTarget cs1 reg1 102 (Dec.ofNat 10) DamageProps.monsterMove (some 200) none
  let (_, rInt) := damageSingleTarget cs1 reg1 101 (Dec.ofNat 10) DamageProps.monsterMove (some 200) none
  -- Removing Covered prunes Intercept automatically
  let csRem := match covOpt with
    | some cov => removePowerWithHooks cs1 reg1 102 cov.instanceId
    | none => cs1
  -- Enemy turn end removes both Covered & Intercept
  let csEnd := endSide cs1 .enemy
  hasInt &&
    rCov.map (·.unblockedDamage) == [0] &&
    rInt.map (·.unblockedDamage) == [20] &&
    !(findC csRem 101).hasPower (ModelId.mkPower "INTERCEPT_POWER") &&
    !(findC csEnd 101).hasPower (ModelId.mkPower "INTERCEPT_POWER") &&
    !(findC csEnd 102).hasPower (ModelId.mkPower "COVERED_POWER")

-- 5. Tank applies Guarded to living teammates (1.5x / 0.5x) and removing Tank strips Guarded
private def testTankAndGuarded : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let p2 := mkPlayer 2 102 "SILENT"
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 0
  let a2 := mkAlly 102 2 "SILENT" 70 70 0
  let cs0 := mkState [p1, p2] [a1, a2] [mkEnemy 200 50 50]
  let tankTmpl : PowerInstance :=
    { instanceId := 0, modelId := ModelId.mkPower "TANK_POWER", ownerId := 101
    , powerType := .buff, stackType := .single }
  let (cs1, tankOpt) := applyPower cs0 (vanillaBehaviorRegistry cs0) tankTmpl 101 Dec.one (some 101)
  let reg1 := vanillaBehaviorRegistry cs1
  let (_, rTank) := damageSingleTarget cs1 reg1 101 (Dec.ofNat 10) DamageProps.monsterMove (some 200) none
  let (_, rGuard) := damageSingleTarget cs1 reg1 102 (Dec.ofNat 10) DamageProps.monsterMove (some 200) none
  let csRem := match tankOpt with
    | some t => removePowerWithHooks cs1 reg1 101 t.instanceId
    | none => cs1
  (findC cs1 102).hasPower (ModelId.mkPower "GUARDED_POWER") &&
    rTank.map (·.unblockedDamage) == [15] &&
    rGuard.map (·.unblockedDamage) == [5] &&
    !(findC csRem 102).hasPower (ModelId.mkPower "GUARDED_POWER")

-- 6. FlameBarrier & Reflect reactive damage and turn-based removal/decrement
private def testFlameBarrierAndReflect : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 10 (powers :=
    [mkPow 10 "FLAME_BARRIER_POWER" 101 4, mkPow 11 "REFLECT_POWER" 101 2])
  let e1 := mkEnemy 200 50 50
  let cs0 := mkState [p1] [a1] [e1]
  -- Enemy hits P1 for 8 powered -> all 8 blocked -> FlameBarrier deals 4 + Reflect deals 8 = 12 to e1 (50 -> 38)
  let (csHit, _) := damageSingleTarget cs0 (vanillaBehaviorRegistry cs0) 101 (Dec.ofNat 8)
    DamageProps.monsterMove (some 200) none
  -- Enemy turn end removes FlameBarrier; player turn start decrements Reflect 2 -> 1
  let csEndEnemy := endSide csHit .enemy
  let (csStartPlayer, _) := runSideTurnStartLifecycle csEndEnemy (vanillaBehaviorRegistry csEndEnemy) .player
  (findC csHit 200).currentHp == 38 &&
    !(findC csEndEnemy 101).hasPower (ModelId.mkPower "FLAME_BARRIER_POWER") &&
    (findC csStartPlayer 101).getPowerAmount (ModelId.mkPower "REFLECT_POWER") == 1

-- 7. Royalties & ForbiddenGrimoire add extra gold and cardRemoval rewards in Expedition
private def testRoyaltiesAndForbiddenGrimoire : Bool :=
  let strike := mkCard! "STRIKE_IRONCLAD" 1 1
  let defend := mkCard! "DEFEND_IRONCLAD" 1 2
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 (hand := [strike]) (deck := [strike, defend])
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers :=
    [mkPow 10 "ROYALTIES_POWER" 101 25, mkPow 11 "FORBIDDEN_GRIMOIRE_POWER" 101 1])
  let e1 := mkEnemy 200 6 6
  let cs0 := mkState [p1] [a1] [e1]
  let actMap : ActMap :=
    { points := [{ coord := ⟨0, 0⟩, pointType := .monster, children := [] }]
    , startPoint := ⟨0, 0⟩, bossPoint := ⟨0, 0⟩ }
  let exp0 : Expedition :=
    { currentHp := 70, maxHp := 70, actCount := 1, phase := .combat, combat := some cs0
    , encounter := some ⟨"ENCOUNTER", "TEST"⟩
    , nav := { actMap := actMap, currentCoord := ⟨0, 0⟩, runState := { players := [p1] } } }
  match exp0.step vanillaEffectEnv (.combatInput (.playCard 1 (some 200))) with
  | .error _ => false
  | .ok expWon =>
      let hasOffer (p : ExpeditionOffer → Bool) : ExpeditionReward → Bool
        | .independent o _ | .rerollable o .. => p o
        | .linked os _ => os.any p
      let goldIdx := expWon.rewards.findIdx? (hasOffer fun | .gold n => n == 25 | _ => false)
      let remIdx := expWon.rewards.findIdx? (hasOffer (· == .cardRemoval))
      match goldIdx, remIdx with
      | some gi, some ri =>
          match expWon.step vanillaEffectEnv (.claimGold gi) with
          | .error _ => false
          | .ok expGold =>
              match expGold.step vanillaEffectEnv (.claimCardRemoval ri 2) with
              | .error _ => false
              | .ok expRem =>
                  let pFinal := expRem.nav.runState.players[0]!
                  expRem.nav.runState.gold == 25 && pFinal.deck.map (·.instanceId) == [1]
      | _, _ => false

-- 8. Hailstorm damages all enemies at beforeSideTurnEnd iff player has ≥ 1 Frost orb
private def testHailstorm : Bool :=
  let frost : OrbInstance :=
    { instanceId := 1, kind := .frost, modelId := ModelId.mkOrb "FROST_ORB"
    , basePassive := Dec.ofNat 2, baseEvoke := Dec.ofNat 5 }
  let plasma : OrbInstance :=
    { instanceId := 2, kind := .plasma, modelId := ModelId.mkOrb "PLASMA_ORB"
    , basePassive := Dec.ofNat 1, baseEvoke := Dec.ofNat 2 }
  let pFrost := mkPlayer 1 101 "DEFECT" 3 (orbs := [frost])
  let pPlasma := mkPlayer 1 101 "DEFECT" 3 (orbs := [plasma])
  let a1 := mkAlly 101 1 "DEFECT" 70 70 0 (powers := [mkPow 10 "HAILSTORM_POWER" 101 9])
  let csF := endSide (mkState [pFrost] [a1] [mkEnemy 200 50 50, mkEnemy 201 50 50]) .player
  let csP := endSide (mkState [pPlasma] [a1] [mkEnemy 200 50 50, mkEnemy 201 50 50]) .player
  (findC csF 200).currentHp == 41 && (findC csF 201).currentHp == 41 &&
    (findC csP 200).currentHp == 50 && (findC csP 201).currentHp == 50

-- 9. Knockdown multiplies powered attacks from non-appliers by Amount and removes at owner's turn end
private def testKnockdown : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let p2 := mkPlayer 2 102 "SILENT"
  let e1 := mkEnemy 200 80 80 0 (powers := [mkPow 10 "KNOCKDOWN_POWER" 200 2 .debuff .counter (some 101)])
  let cs0 := mkState [p1, p2] [mkAlly 101 1 "IRONCLAD", mkAlly 102 2 "SILENT"] [e1]
  let reg := vanillaBehaviorRegistry cs0
  let (_, rApp) := damageSingleTarget cs0 reg 200 (Dec.ofNat 10) DamageProps.card (some 101) none
  let (_, rOther) := damageSingleTarget cs0 reg 200 (Dec.ofNat 10) DamageProps.card (some 102) none
  let csEnd := endSide cs0 .enemy
  rApp.map (·.unblockedDamage) == [10] &&
    rOther.map (·.unblockedDamage) == [20] &&
    !(findC csEnd 200).hasPower (ModelId.mkPower "KNOCKDOWN_POWER")

-- 10. Lethality boosts first attack play of the turn by 1 + Amount/100, skipping replays & 2nd attack
private def testLethality : Bool :=
  let s1 := mkCard! "STRIKE_IRONCLAD" 1 20
  let s2 := mkCard! "STRIKE_IRONCLAD" 1 21
  let p1 := mkPlayer 1 101 "NECROBINDER" 5 (hand := [s1, s2])
  let a1 := mkAlly 101 1 "NECROBINDER" 70 70 0 (powers := [mkPow 10 "LETHALITY_POWER" 101 50])
  let cs0 := mkState [p1] [a1] [mkEnemy 200 80 80]
  -- First Strike (base 6): 6 * 1.5 = 9 (80 -> 71)
  let r1 := execPlayCardHeadless vanillaEffectEnv cs0 1 20 (some 200)
  -- Second Strike (base 6): no Lethality boost -> 6 (71 -> 65)
  let r2 := execPlayCardHeadless vanillaEffectEnv r1.combat 1 21 (some 200)
  (findC r1.combat 200).currentHp == 71 && (findC r2.combat 200).currentHp == 65

-- 11. MonarchsGaze, ReaperForm (owner + Osty), and Underworld (teammate only + enemy turn expiry)
private def testOnHitDebuffPowers : Bool :=
  let p1 := mkPlayer 1 101 "NECROBINDER"
  let p2 := mkPlayer 2 102 "IRONCLAD"
  let a1 := mkAlly 101 1 "NECROBINDER" 70 70 0 (powers :=
    [ mkPow 10 "MONARCHS_GAZE_POWER" 101 2
    , mkPow 11 "REAPER_FORM_POWER" 101 2
    , mkPow 12 "UNDERWORLD_POWER" 101 3 ])
  let a2 := mkAlly 102 2 "IRONCLAD" 70 70 0
  let osty := mkOsty 150 1 20
  let e1 := mkEnemy 200 80 80 4
  let cs0 := mkState [p1, p2] [a1, a2, osty] [e1]
  -- P1 hits e1 for 10 (4 blocked + 6 unblocked = 10 total): MonarchsGaze(-2 Str) + ReaperForm(20 Doom), NOT Underworld
  let (cs1, _) := damageSingleTarget cs0 (vanillaBehaviorRegistry cs0) 200 (Dec.ofNat 10) DamageProps.card (some 101) none
  -- Osty hits e1 for 5: ReaperForm(+10 Doom => 30), NOT Underworld (pet of owner)
  let (cs2, _) := damageSingleTarget cs1 (vanillaBehaviorRegistry cs1) 200 (Dec.ofNat 5) DamageProps.card (some 150) none
  -- Teammate P2 hits e1 for 4: Underworld(+12 Doom => 42), NOT ReaperForm
  let (cs3, _) := damageSingleTarget cs2 (vanillaBehaviorRegistry cs2) 200 (Dec.ofNat 4) DamageProps.card (some 102) none
  let csEnd := endSide cs3 .enemy
  let doomId := ModelId.mkPower "DOOM_POWER"
  (findC cs1 200).getPowerAmount (ModelId.mkPower "MONARCHS_GAZE_STRENGTH_DOWN_POWER") == 2 &&
    (findC cs1 200).getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == (-2) &&
    (findC cs1 200).getPowerAmount doomId == 20 &&
    (findC cs2 200).getPowerAmount doomId == 30 &&
    (findC cs3 200).getPowerAmount doomId == 42 &&
    !(findC csEnd 101).hasPower (ModelId.mkPower "UNDERWORLD_POWER")

-- 12. Rupture defers card self-damage until AfterCardPlayed, immediate on non-card own turn, ignores enemy turn
private def testRupture : Bool :=
  let hemo := mkCard! "HEMOKINESIS" 1 20
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 (hand := [hemo])
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers := [mkPow 10 "RUPTURE_POWER" 101 2])
  let cs0 := mkState [p1] [a1] [mkEnemy 200 80 80]
  -- Hemokinesis deals 2 self HP loss then 15 attack to e1: Rupture must defer +2 Str until AFTER the 15 damage!
  let rCard := execPlayCardHeadless vanillaEffectEnv cs0 1 20 (some 200)
  let okCard := (findC rCard.combat 200).currentHp == 65 &&
    (findC rCard.combat 101).getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 2
  -- Non-card self damage on player turn grants +2 Str immediately (2 -> 4)
  let (csNonCard, _) := damageSingleTarget rCard.combat (vanillaBehaviorRegistry rCard.combat)
    101 (Dec.ofNat 1) DamageProps.nonCardHpLoss none none
  -- Damage on enemy turn grants nothing (stays 4)
  let csEnemySide := { csNonCard with currentSide := .enemy }
  let (csEnemyHit, _) := damageSingleTarget csEnemySide (vanillaBehaviorRegistry csEnemySide)
    101 (Dec.ofNat 5) DamageProps.monsterMove (some 200) none
  okCard &&
    (findC csNonCard 101).getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 4 &&
    (findC csEnemyHit 101).getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 4

-- 13. Shroud (Doom -> block), SleightOfFlesh (non-temp enemy debuff -> damage), Vicious (Vuln -> draw)
private def testPowerAmountReactions : Bool :=
  let d1 := mkCard! "STRIKE_IRONCLAD" 1 30
  let d2 := mkCard! "DEFEND_IRONCLAD" 1 31
  let bash := mkCard! "BASH" 1 20
  let p1 := mkPlayer 1 101 "IRONCLAD" 5 (hand := [bash]) (draw := [d1, d2])
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers :=
    [ mkPow 10 "SHROUD_POWER" 101 4
    , mkPow 11 "SLEIGHT_OF_FLESH_POWER" 101 6
    , mkPow 12 "VICIOUS_POWER" 101 1 ])
  let cs0 := mkState [p1] [a1] [mkEnemy 200 80 80]
  -- Play Bash (8 dmg + 2 Vuln): Vicious draws 1 card; SleightOfFlesh deals 6 unpowered dmg (80 - 8 - 6 = 66)
  let rBash := execPlayCardHeadless vanillaEffectEnv cs0 1 20 (some 200)
  -- Apply Doom via applyPower + drainPowerReactions: Shroud gives +4 block AND SleightOfFlesh deals +6 dmg (66 -> 60)
  let doomTmpl : PowerInstance :=
    { instanceId := 0, modelId := ModelId.mkPower "DOOM_POWER", ownerId := 200, powerType := .debuff }
  let (csDoomRaw, _) := applyPower rBash.combat (vanillaBehaviorRegistry rBash.combat) doomTmpl 200 (Dec.ofNat 5) (some 101)
  let csDoom := drainPowerReactions csDoomRaw (vanillaBehaviorRegistry csDoomRaw)
  -- Apply temporary debuff (MONARCHS_GAZE_STRENGTH_DOWN_POWER): SleightOfFlesh ignores the ITemporaryPower itself,
  -- firing ONCE on its linked -2 Strength debuff (60 -> 54, NOT 12 damage -> 48!)
  let tempTmpl : PowerInstance :=
    { instanceId := 0, modelId := ModelId.mkPower "MONARCHS_GAZE_STRENGTH_DOWN_POWER", ownerId := 200, powerType := .debuff }
  let (csTempRaw, _) := applyPower csDoom (vanillaBehaviorRegistry csDoom) tempTmpl 200 (Dec.ofNat 2) (some 101)
  let csTemp := drainPowerReactions csTempRaw (vanillaBehaviorRegistry csTempRaw)
  let handAfterBash := ((rBash.combat.findPlayer 1).bind (·.combatState)).elim [] (·.piles.hand)
  handAfterBash.length == 1 &&
    (findC rBash.combat 200).currentHp == 66 &&
    (findC csDoom 101).block == 4 &&
    (findC csDoom 200).currentHp == 60 &&
    (findC csTemp 200).currentHp == 54

-- 14. TheGambit kills on unblocked powered hit; Unmovable doubles first Amount block plays; all 23 IDs resolve
private def testTheGambitUnmovableAndRegistry : Bool :=
  let def1 := mkCard! "DEFEND_IRONCLAD" 1 20
  let def2 := mkCard! "DEFEND_IRONCLAD" 1 21
  let p1 := mkPlayer 1 101 "IRONCLAD" 5 (hand := [def1, def2])
  let a1 := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers :=
    [mkPow 10 "THE_GAMBIT_POWER" 101 1 .debuff .single, mkPow 11 "UNMOVABLE_POWER" 101 1])
  let cs0 := mkState [p1] [a1] [mkEnemy 200 50 50]
  -- 1st Defend: Unmovable doubles 5 -> 10 block; 2nd Defend: not doubled (+5 -> 15 block)
  let r1 := execPlayCardHeadless vanillaEffectEnv cs0 1 20 none
  let r2 := execPlayCardHeadless vanillaEffectEnv r1.combat 1 21 none
  -- Fully blocked powered hit (10 dmg vs 15 blk) does NOT trigger TheGambit
  let (csBlk, _) := damageSingleTarget r2.combat (vanillaBehaviorRegistry r2.combat) 101 (Dec.ofNat 10)
    DamageProps.monsterMove (some 200) none
  -- Unpowered HP loss (2 dmg) does NOT trigger TheGambit
  let (csUnpow, _) := damageSingleTarget csBlk (vanillaBehaviorRegistry csBlk) 101 (Dec.ofNat 2)
    DamageProps.nonCardHpLoss (some 200) none
  -- Unblocked powered hit (10 dmg vs 5 blk -> 5 unblocked) triggers TheGambit -> removes power & kills owner!
  let (csKill, _) := damageSingleTarget csUnpow (vanillaBehaviorRegistry csUnpow) 101 (Dec.ofNat 10)
    DamageProps.monsterMove (some 200) none
  let allResolved := wave6CombatPowerEntries.length == 23 &&
    wave6CombatPowerEntries.all (fun (id, _) => (lookupPowerBehavior id).isSome)
  (findC r1.combat 101).block == 10 &&
    (findC r2.combat 101).block == 15 &&
    (findC csBlk 101).isAlive &&
    (findC csUnpow 101).isAlive &&
    (findC csKill 101).isDead &&
    !(findC csKill 101).hasPower (ModelId.mkPower "THE_GAMBIT_POWER") &&
    allResolved

def allPowerWave6BTests : List (String × Bool) :=
  [ ("wave6b_beacon_of_hope_shares_half_block_without_loop", testBeaconOfHope)
  , ("wave6b_juggernaut_damages_random_enemy_on_block_gain", testJuggernaut)
  , ("wave6b_compost_grants_energy_to_living_teammates_on_enemy_death", testCompost)
  , ("wave6b_covered_and_intercept_lifecycle_and_multipliers", testCoveredAndIntercept)
  , ("wave6b_tank_and_guarded_multiplayer_lifecycle", testTankAndGuarded)
  , ("wave6b_flame_barrier_and_reflect_reactive_damage_and_expiry", testFlameBarrierAndReflect)
  , ("wave6b_royalties_and_forbidden_grimoire_expedition_rewards", testRoyaltiesAndForbiddenGrimoire)
  , ("wave6b_hailstorm_frost_orb_gate_at_turn_end", testHailstorm)
  , ("wave6b_knockdown_multiplier_excludes_applier_and_expires", testKnockdown)
  , ("wave6b_lethality_first_attack_only_and_second_skipped", testLethality)
  , ("wave6b_monarchs_gaze_reaper_form_and_underworld_on_hit_debuffs", testOnHitDebuffPowers)
  , ("wave6b_rupture_defers_card_self_damage_and_own_turn_gate", testRupture)
  , ("wave6b_shroud_sleight_of_flesh_and_vicious_power_reactions", testPowerAmountReactions)
  , ("wave6b_the_gambit_unmovable_and_23_power_registry", testTheGambitUnmovableAndRegistry)
  ]

end Sts2Tests.PowerWave6BTests
