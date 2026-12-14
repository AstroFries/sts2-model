/-
  Executable unit tests covering Wave 6A core, stat, turn-trigger, dominion,
  and inline-backed Powers (38 powers + Cruelty/Debilitate Vulnerable/Weak scaling).
-/
import Sts2Model

namespace Sts2Tests.PowerWave6ATests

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
    (applier : Option CreatureId := none) : PowerInstance :=
  { instanceId := iid, modelId := ModelId.mkPower entry, ownerId := oid
  , applierId := applier, powerType := pType, stackType := sType, amount := amt }

private def mkPlayer (pid : PlayerId := 1) (cid : CreatureId := 101) (charEntry : String := "IRONCLAD")
    (energy : Nat := 3) (turnNumber : Nat := 1)
    (hand : List CardInstance := []) (draw : List CardInstance := [])
    (orbs : List OrbInstance := []) (relics : List RelicInstance := []) : Player :=
  { playerId := pid, creatureId := cid, characterId := ModelId.mkCharacter charEntry
  , baseMaxEnergy := energy, baseOrbSlots := if charEntry == "DEFECT" then 3 else 0
  , relics := relics, potions := [none, none, none]
  , combatState := some
      { energy := energy, baseMaxEnergy := energy, turnNumber := turnNumber, phase := .play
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
    (seed : UInt64 := 6061) : CombatState :=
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

-- 1. Cruelty + Paper Phrog + Debilitate on Vulnerable, pet Osty Cruelty inheritance, and Weak + Krane + Debilitate
private def testCrueltyAndDebilitate : Bool :=
  let p1 := mkPlayer 1 101 "NECROBINDER" (relics := [{ modelId := ModelId.mkRelic "PAPER_PHROG" }])
  let ally := mkAlly 101 1 "NECROBINDER" (powers := [mkPow 10 "CRUELTY_POWER" 101 25])
  let osty := mkOsty 150 1 20
  let enemy := mkEnemy 200 100 100 (powers :=
    [mkPow 11 "VULNERABLE_POWER" 200 2 .debuff, mkPow 12 "DEBILITATE_POWER" 200 2 .debuff,
     mkPow 13 "WEAK_POWER" 200 2 .debuff])
  let cs := mkState [p1] [ally, osty] [enemy]
  let reg := vanillaBehaviorRegistry cs
  -- Vulnerable: 1.5 -> PaperPhrog 1.75 -> Cruelty(+0.25) 2.00 -> Debilitate 2.00 + (2.00 - 1) = 3.00 => 10*3 = 30
  let (_, rHero) := damageSingleTarget cs reg 200 (Dec.ofNat 10) DamageProps.card (some 101) none
  -- Osty pet inherits owner's Cruelty (no PaperPhrog): 1.5 + 0.25 = 1.75 -> Debilitate 2.50 => 10*2.5 = 25
  let (_, rPet) := damageSingleTarget cs reg 200 (Dec.ofNat 10) DamageProps.card (some 150) none
  -- Unpowered attack bypasses Vulnerable/Cruelty/Debilitate => 10
  let (_, rUnpow) := damageSingleTarget cs reg 200 (Dec.ofNat 10) DamageProps.nonCardUnpowered (some 101) none
  -- Weak + Debilitate (no Krane): 0.75 - (1 - 0.75) = 0.50 => 20*0.5 = 10; ticks down Debilitate on enemy turn end
  let (_, rWeak) := damageSingleTarget cs reg 101 (Dec.ofNat 20) DamageProps.monsterMove (some 200) none
  let csEnd := endSide cs .enemy
  rHero.map (·.unblockedDamage) == [30] &&
    rPet.map (·.unblockedDamage) == [25] &&
    rUnpow.map (·.unblockedDamage) == [10] &&
    rWeak.map (·.unblockedDamage) == [10] &&
    (findC csEnd 200).getPowerAmount (ModelId.mkPower "DEBILITATE_POWER") == 1

-- 2. AeonglassDominion adds Wither to top of draw pile before hand draw (and player draws it)
private def testAeonglassDominion : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD" (draw := [mkCard! "STRIKE_IRONCLAD" 1 20, mkCard! "DEFEND_IRONCLAD" 1 21])
  let ally := mkAlly 101 1 "IRONCLAD" (powers := [mkPow 10 "AEONGLASS_DOMINION_POWER" 101 1 .debuff])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  match setupPlayerTurn cs0 (vanillaBehaviorRegistry cs0) 1 1 with
  | .error _ => false
  | .ok cs1 =>
      let hand := ((cs1.findPlayer 1).bind (·.combatState)).elim [] (·.piles.hand)
      hand.map (·.modelId.entry) == ["WITHER"]

-- 3. BorrowedTime increases card cost in combat and removes itself at owner's turn end
private def testBorrowedTime : Bool :=
  let strike := mkCard! "STRIKE_IRONCLAD" 1 20
  let p1 := mkPlayer 1 101 "IRONCLAD" (hand := [strike])
  let ally := mkAlly 101 1 "IRONCLAD" (powers := [mkPow 10 "BORROWED_TIME_POWER" 101 2 .debuff])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  let cost := modifyEnergyCostInCombat cs0 (vanillaBehaviorRegistry cs0) strike (Dec.ofNat 1)
  let csEnd := endSide cs0 .player
  cost == Dec.ofNat 3 &&
    !(findC csEnd 101).hasPower (ModelId.mkPower "BORROWED_TIME_POWER")

-- 4. Calcify boosts Osty powered attacks only; Leadership boosts ally powered attacks excluding self
private def testCalcifyAndLeadership : Bool :=
  let p1 := mkPlayer 1 101 "NECROBINDER"
  let p2 := mkPlayer 2 102 "IRONCLAD"
  let ally1 := mkAlly 101 1 "NECROBINDER" (powers :=
    [mkPow 10 "CALCIFY_POWER" 101 4, mkPow 11 "LEADERSHIP_POWER" 101 3])
  let ally2 := mkAlly 102 2 "IRONCLAD"
  let osty := mkOsty 150 1 20
  let enemy := mkEnemy 200 100 100
  let cs := mkState [p1, p2] [ally1, ally2, osty] [enemy]
  let reg := vanillaBehaviorRegistry cs
  -- Osty gets BOTH Calcify (+4) and Leadership (+3, same side, not owner 101) => 10 + 7 = 17
  let (_, rOsty) := damageSingleTarget cs reg 200 (Dec.ofNat 10) DamageProps.card (some 150) none
  -- Ally2 gets Leadership (+3) only => 10 + 3 = 13
  let (_, rAlly2) := damageSingleTarget cs reg 200 (Dec.ofNat 10) DamageProps.card (some 102) none
  -- Ally1 gets neither (+0) => 10
  let (_, rSelf) := damageSingleTarget cs reg 200 (Dec.ofNat 10) DamageProps.card (some 101) none
  -- Enemy gets neither => 10
  let (_, rEnemy) := damageSingleTarget cs reg 102 (Dec.ofNat 10) DamageProps.monsterMove (some 200) none
  rOsty.map (·.unblockedDamage) == [17] &&
    rAlly2.map (·.unblockedDamage) == [13] &&
    rSelf.map (·.unblockedDamage) == [10] &&
    rEnemy.map (·.unblockedDamage) == [10]

-- 5. Colossus halves powered attacks from Vulnerable attackers and decrements on enemy turn end
private def testColossus : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let ally := mkAlly 101 1 "IRONCLAD" (powers := [mkPow 10 "COLOSSUS_POWER" 101 2])
  let eVuln := mkEnemy 200 50 50 (powers := [mkPow 11 "VULNERABLE_POWER" 200 2 .debuff])
  let ePlain := mkEnemy 201 50 50
  let cs := mkState [p1] [ally] [eVuln, ePlain]
  let reg := vanillaBehaviorRegistry cs
  let (_, rHalf) := damageSingleTarget cs reg 101 (Dec.ofNat 10) DamageProps.monsterMove (some 200) none
  let (_, rFull) := damageSingleTarget cs reg 101 (Dec.ofNat 10) DamageProps.monsterMove (some 201) none
  let csEnd := endSide cs .enemy
  rHalf.map (·.unblockedDamage) == [5] &&
    rFull.map (·.unblockedDamage) == [10] &&
    (findC csEnd 101).getPowerAmount (ModelId.mkPower "COLOSSUS_POWER") == 1

-- 6. Constrict & MagicBomb damage at turn end and remove themselves when applier dies
private def testConstrictAndMagicBomb : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let ally := mkAlly 101 1 "IRONCLAD" 70 70 0
    (powers := [mkPow 10 "CONSTRICT_POWER" 101 6 .debuff .counter (some 200)])
  let e1 := mkEnemy 200 50 50 0
    (powers := [mkPow 11 "MAGIC_BOMB_POWER" 200 12 .debuff .counter (some 101)])
  let cs0 := mkState [p1] [ally] [e1]
  let csAfterPlayer := endSide cs0 .player
  let csAfterEnemy := endSide csAfterPlayer .enemy
  -- Constrict dealt 6 to ally (70 -> 64) and stayed; MagicBomb dealt 12 to e1 (50 -> 38) and removed itself
  let okTurn := (findC csAfterPlayer 101).currentHp == 64 &&
    (findC csAfterPlayer 101).hasPower (ModelId.mkPower "CONSTRICT_POWER") &&
    (findC csAfterEnemy 200).currentHp == 38 &&
    !(findC csAfterEnemy 200).hasPower (ModelId.mkPower "MAGIC_BOMB_POWER")
  -- Killing enemy 200 removes Constrict from ally 101
  let (csKilled, _) := kill csAfterPlayer (vanillaBehaviorRegistry csAfterPlayer) 200 true
  okTurn && !(findC csKilled 101).hasPower (ModelId.mkPower "CONSTRICT_POWER")

-- 7. ConsumingShadow evokes LAST orb at turn end; Coolant grants distinctOrbKinds * amount block at turn start
private def testConsumingShadowAndCoolant : Bool :=
  let orbs : List OrbInstance :=
    [ { instanceId := 1, kind := .lightning, modelId := ModelId.mkOrb "LIGHTNING_ORB"
      , basePassive := Dec.ofNat 3, baseEvoke := Dec.ofNat 8 }
    , { instanceId := 2, kind := .frost, modelId := ModelId.mkOrb "FROST_ORB"
      , basePassive := Dec.ofNat 2, baseEvoke := Dec.ofNat 5 }
    , { instanceId := 3, kind := .frost, modelId := ModelId.mkOrb "FROST_ORB"
      , basePassive := Dec.ofNat 2, baseEvoke := Dec.ofNat 5 } ]
  let p1 := mkPlayer 1 101 "DEFECT" (orbs := orbs)
  let ally := mkAlly 101 1 "DEFECT" 70 70 0
    (powers := [mkPow 10 "COOLANT_POWER" 101 3, mkPow 11 "CONSUMING_SHADOW_POWER" 101 1])
  let cs0 := mkState [p1] [ally] [mkEnemy 200 50 50]
  -- Coolant: 2 distinct orb kinds (lightning, frost) * 3 = 6 block
  let (csStart, _) := runSideTurnStartLifecycle cs0 (vanillaBehaviorRegistry cs0) .player
  let blkAfterCoolant := (findC csStart 101).block
  -- ConsumingShadow: end-of-turn fires 2 Frost passives (+4), then evokes LAST orb (frost -> +5 block), leaving [lightning, frost]
  let csEnd := endSide csStart .player
  let remOrbs := ((csEnd.findPlayer 1).bind (·.combatState)).elim [] (·.orbQueue.orbs)
  blkAfterCoolant == 6 &&
    (findC csEnd 101).block == 15 &&
    remOrbs.map (·.instanceId) == [1, 2]

-- 8. Countdown applies Doom to random enemy; Neurosurge applies Doom to self
private def testCountdownAndNeurosurge : Bool :=
  let p1 := mkPlayer 1 101 "NECROBINDER"
  let ally := mkAlly 101 1 "NECROBINDER" (powers :=
    [mkPow 10 "COUNTDOWN_POWER" 101 6, mkPow 11 "NEUROSURGE_POWER" 101 3 .debuff])
  let cs0 := mkState [p1] [ally] [mkEnemy 200 50 50, mkEnemy 201 50 50]
  let (cs1, _) := runSideTurnStartLifecycle cs0 (vanillaBehaviorRegistry cs0) .player
  let doomId := ModelId.mkPower "DOOM_POWER"
  let enemyDoom := (findC cs1 200).getPowerAmount doomId + (findC cs1 201).getPowerAmount doomId
  enemyDoom == 6 && (findC cs1 101).getPowerAmount doomId == 3

-- 9. Demise deals unblockable HP loss bypassing block; Explosive damages all living players on death
private def testDemiseAndExplosive : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let p2 := mkPlayer 2 102 "SILENT"
  let a1 := mkAlly 101 1 "IRONCLAD" 60 70 20 (powers := [mkPow 10 "DEMISE_POWER" 101 7 .debuff])
  let a2 := mkAlly 102 2 "SILENT" 60 70 5
  let e1 := mkEnemy 200 10 10 0 (powers := [mkPow 11 "EXPLOSIVE_POWER" 200 15])
  let cs0 := mkState [p1, p2] [a1, a2] [e1]
  let csEnd := endSide cs0 .player
  -- Demise bypassed 20 block on a1: HP 60 -> 53, block still 20
  let okDemise := (findC csEnd 101).currentHp == 53 && (findC csEnd 101).block == 20
  -- Killing e1 triggers Explosive (15 unpowered to both living players): a1 20->5 blk (HP 53), a2 5->0 blk & 60->50 HP
  let (csBoom, _) := kill csEnd (vanillaBehaviorRegistry csEnd) 200 true
  okDemise && (findC csBoom 101).currentHp == 53 && (findC csBoom 101).block == 5 &&
    (findC csBoom 102).currentHp == 50 && (findC csBoom 102).block == 0

-- 10. Fasten buffs Defend-tagged card block & monster block; NoBlock zeroes powered card block
private def testFastenAndNoBlock : Bool :=
  let defend := mkCard! "DEFEND_IRONCLAD" 1 20
  let shrug := mkCard! "SHRUG_IT_OFF" 1 21
  let p1 := mkPlayer 1 101 "IRONCLAD" (hand := [defend, shrug])
  let allyFasten := mkAlly 101 1 "IRONCLAD" (powers := [mkPow 10 "FASTEN_POWER" 101 4])
  let csF := mkState [p1] [allyFasten] [mkEnemy 200]
  let regF := vanillaBehaviorRegistry csF
  let defPlay : CardPlay := { cardId := defend.instanceId, playerId := 1 }
  let shrugPlay : CardPlay := { cardId := shrug.instanceId, playerId := 1 }
  let (_, blkDef) := gainBlock csF regF 101 (Dec.ofNat 5) BlockProps.card (some defend) [] (some defPlay)
  let (_, blkOther) := gainBlock csF regF 101 (Dec.ofNat 5) BlockProps.card (some shrug) [] (some shrugPlay)
  let (_, blkMove) := gainBlock csF regF 101 (Dec.ofNat 5) BlockProps.monsterMove none
  let allyNoBlk := mkAlly 101 1 "IRONCLAD" (powers := [mkPow 11 "NO_BLOCK_POWER" 101 2 .debuff])
  let csN := mkState [p1] [allyNoBlk] [mkEnemy 200]
  let regN := vanillaBehaviorRegistry csN
  let (_, blkZero) := gainBlock csN regN 101 (Dec.ofNat 5) BlockProps.card (some defend) [] (some defPlay)
  let (_, blkUnpow) := gainBlock csN regN 101 (Dec.ofNat 5) BlockProps.nonCardUnpowered none
  let csNEnd := endSide csN .enemy
  blkDef == Dec.ofNat 9 && blkOther == Dec.ofNat 5 && blkMove == Dec.ofNat 9 &&
    blkZero == Dec.zero && blkUnpow == Dec.ofNat 5 &&
    (findC csNEnd 101).getPowerAmount (ModelId.mkPower "NO_BLOCK_POWER") == 1

-- 11. Friendship (+maxEnergy), Genesis (+stars), Archery/BiasedCognition/DemonForm/HiddenRoots/PrepTime
private def testTurnStartStatAndResourcePowers : Bool :=
  let p1 := mkPlayer 1 101 "REGENT" 3 1
  let ally := mkAlly 101 1 "REGENT" (powers :=
    [ mkPow 10 "FRIENDSHIP_POWER" 101 2
    , mkPow 11 "GENESIS_POWER" 101 3
    , mkPow 12 "ARCHERY_POWER" 101 2
    , mkPow 13 "BIASED_COGNITION_POWER" 101 1 .debuff
    , mkPow 14 "DEMON_FORM_POWER" 101 2
    , mkPow 15 "HIDDEN_ROOTS_POWER" 101 3
    , mkPow 16 "PREP_TIME_POWER" 101 4 ])
  let cs0 := mkState [p1] [ally] [mkEnemy 200]
  let csEnergy := setupPlayerTurnEnergy cs0 (vanillaBehaviorRegistry cs0) 1
  let (csStart, _) := runSideTurnStartLifecycle csEnergy (vanillaBehaviorRegistry csEnergy) .player
  let pcs := (csStart.findPlayer 1).bind (·.combatState)
  let a := findC csStart 101
  pcs.map (fun s => (s.energy, s.stars)) == some (5, 3) &&
    a.getPowerAmount (ModelId.mkPower "AIM_POWER") == 2 &&
    a.getPowerAmount (ModelId.mkPower "FOCUS_POWER") == (-1) &&
    a.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 2 &&
    a.getPowerAmount (ModelId.mkPower "STRETCH_POWER") == 3 &&
    a.getPowerAmount (ModelId.mkPower "VIGOR_POWER") == 4

-- 12. InsatiableDominion, LagavulinMatriarchDominion, and YouAreMine turn-2 gate
private def testDominionPowers : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD" 3 2
  let ally := mkAlly 101 1 "IRONCLAD" 70 70 0 (powers :=
    [ mkPow 10 "INSATIABLE_DOMINION_POWER" 101 1 .debuff
    , mkPow 11 "LAGAVULIN_MATRIARCH_DOMINION_POWER" 101 1 .debuff .single
    , mkPow 12 "YOU_ARE_MINE_POWER" 101 2 .debuff .single ])
  let csT1 := mkState [mkPlayer 1 101 "IRONCLAD" 3 1] [ally] [mkEnemy 200]
  -- Turn 1: YouAreMine does NOT trigger
  let okT1 := match setupPlayerTurn csT1 (vanillaBehaviorRegistry csT1) 1 0 with
    | .ok s => (findC s 101).hasPower (ModelId.mkPower "YOU_ARE_MINE_POWER") &&
               !(findC s 101).hasPower (ModelId.mkPower "WEAK_POWER")
    | .error _ => false
  -- Turn 2: YouAreMine applies Weak/Vuln/Frail(2) and removes itself
  let csT2 := mkState [p1] [ally] [mkEnemy 200]
  let okT2 := match setupPlayerTurn csT2 (vanillaBehaviorRegistry csT2) 1 0 with
    | .error _ => false
    | .ok sStart =>
        let aStart := findC sStart 101
        let yOk := !aStart.hasPower (ModelId.mkPower "YOU_ARE_MINE_POWER") &&
          aStart.getPowerAmount (ModelId.mkPower "WEAK_POWER") == 2 &&
          aStart.getPowerAmount (ModelId.mkPower "VULNERABLE_POWER") == 2 &&
          aStart.getPowerAmount (ModelId.mkPower "FRAIL_POWER") == 2
        -- Turn end on Turn 2: Lagavulin applies -1 Str/-1 Dex & removes; Insatiable deals 2 + 2 = 4 unpowered
        let sEnd := endSide sStart .player
        let aEnd := findC sEnd 101
        yOk && aEnd.currentHp == 66 &&
          aEnd.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == (-1) &&
          aEnd.getPowerAmount (ModelId.mkPower "DEXTERITY_POWER") == (-1) &&
          !aEnd.hasPower (ModelId.mkPower "LAGAVULIN_MATRIARCH_DOMINION_POWER")
  okT1 && okT2

-- 13. Regen scales in multiplayer, heals & decrements at beforeSideTurnEndEarly; RollingBoulder escalates +5
private def testRegenAndRollingBoulder : Bool :=
  let p1 := mkPlayer 1 101 "IRONCLAD"
  let p2 := mkPlayer 2 102 "SILENT"
  let a1 := mkAlly 101 1 "IRONCLAD" 50 70 0 (powers := [mkPow 10 "ROLLING_BOULDER_POWER" 101 5])
  let a2 := mkAlly 102 2 "SILENT" 50 70 0
  let e1 := mkEnemy 200 30 50
  let cs0 := mkState [p1, p2] [a1, a2] [e1]
  -- Apply Regen(3) to enemy in 2-player combat => scaled to 6
  let regenTmpl : PowerInstance :=
    { instanceId := 0, modelId := ModelId.mkPower "REGEN_POWER", ownerId := 200, powerType := .buff }
  let (csRegen, _) := applyPower cs0 (vanillaBehaviorRegistry cs0) regenTmpl 200 (Dec.ofNat 3) none
  let scaledAmt := (findC csRegen 200).getPowerAmount (ModelId.mkPower "REGEN_POWER")
  -- RollingBoulder on player turn 1: hits e1 for 5 (30 -> 25), raises power amount 5 -> 10
  let okBoulder := match setupPlayerTurn csRegen (vanillaBehaviorRegistry csRegen) 1 0 with
    | .error _ => false
    | .ok csB =>
        let afterEnd := endSide csB .enemy
        -- Enemy Regen(6): heals 25 -> 31 and decrements 6 -> 5
        scaledAmt == 6 &&
          (findC csB 200).currentHp == 25 &&
          (findC csB 101).getPowerAmount (ModelId.mkPower "ROLLING_BOULDER_POWER") == 10 &&
          (findC afterEnd 200).currentHp == 31 &&
          (findC afterEnd 200).getPowerAmount (ModelId.mkPower "REGEN_POWER") == 5
  okBoulder

-- 14. SerratedArrows multiplies powered damage vs Impaled targets (including pets) & all 38 Wave 6A IDs resolve
private def testSerratedArrowsAndRegistry : Bool :=
  let p1 := mkPlayer 1 101 "FOOL"
  let ally := mkAlly 101 1 "FOOL" (powers := [mkPow 10 "SERRATED_ARROWS_POWER" 101 50])
  let osty := mkOsty 150 1 20
  let eImp := mkEnemy 200 80 80 (powers := [mkPow 11 "IMPALED_POWER" 200 1 .debuff])
  let eClean := mkEnemy 201 80 80
  let cs := mkState [p1] [ally, osty] [eImp, eClean]
  let reg := vanillaBehaviorRegistry cs
  let (_, rImp) := damageSingleTarget cs reg 200 (Dec.ofNat 10) DamageProps.card (some 101) none
  let (_, rPet) := damageSingleTarget cs reg 200 (Dec.ofNat 10) DamageProps.card (some 150) none
  let (_, rClean) := damageSingleTarget cs reg 201 (Dec.ofNat 10) DamageProps.card (some 101) none
  let allResolved := wave6CorePowerEntries.length == 38 &&
    wave6CorePowerEntries.all (fun (id, _) => (lookupPowerBehavior id).isSome)
  rImp.map (·.unblockedDamage) == [15] &&
    rPet.map (·.unblockedDamage) == [15] &&
    rClean.map (·.unblockedDamage) == [10] &&
    allResolved

def allPowerWave6ATests : List (String × Bool) :=
  [ ("wave6a_cruelty_and_debilitate_vulnerable_weak_stacking", testCrueltyAndDebilitate)
  , ("wave6a_aeonglass_dominion_adds_wither_to_top_of_draw", testAeonglassDominion)
  , ("wave6a_borrowed_time_cost_increase_and_turn_end_removal", testBorrowedTime)
  , ("wave6a_calcify_and_leadership_powered_attack_bonuses", testCalcifyAndLeadership)
  , ("wave6a_colossus_halves_vulnerable_attacker_and_decrements", testColossus)
  , ("wave6a_constrict_and_magic_bomb_applier_death_cleanup", testConstrictAndMagicBomb)
  , ("wave6a_consuming_shadow_last_orb_and_coolant_distinct_orbs", testConsumingShadowAndCoolant)
  , ("wave6a_countdown_and_neurosurge_doom_applications", testCountdownAndNeurosurge)
  , ("wave6a_demise_hp_loss_and_explosive_death_blast", testDemiseAndExplosive)
  , ("wave6a_fasten_defend_block_and_no_block_suppression", testFastenAndNoBlock)
  , ("wave6a_friendship_genesis_and_turn_start_stat_buffs", testTurnStartStatAndResourcePowers)
  , ("wave6a_insatiable_lagavulin_and_you_are_mine_dominions", testDominionPowers)
  , ("wave6a_regen_multiplayer_scale_and_rolling_boulder", testRegenAndRollingBoulder)
  , ("wave6a_serrated_arrows_impaled_and_38_power_registry", testSerratedArrowsAndRegistry)
  ]

end Sts2Tests.PowerWave6ATests
