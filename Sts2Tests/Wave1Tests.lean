/-
  Executable scenario & regression suite covering Wave 1 shared primitives + 32 cards:
  - Special (9): 8 existing-hook Curses/Statuses (`inheritsEmptyOnPlay := true`) & `DINGY_DAGGER`
  - Necrobinder (4): `EIDOLON`, `END_OF_DAYS`, `HANG` (+ `HANG_POWER`), `SCULPTING_STRIKE`
  - Defect (3): `REBOOT`, `SCRAPE`, `SYNCHRONIZE` (+ `SYNCHRONIZE_POWER` temporary Focus)
  - Fool (10): `ARROW_STAB`, `BOW_SMACK`, `BRACE`, `CHO_CHORUS`, `CHO_FIRM`,
    `GROWTH`, `KI_HOP`, `NAIL`, `WAH_HAMMER` (+ `wahHammerBehavior`), `WAH_SYMPHONY`
  - Regent (2): `CONSTELLATION`, `HEIRLOOM_HAMMER` (`VisualCardPool.IsColorless`)
  - Ironclad (1): `OUTRAGE` (living teammate clones including caster, excluding dead allies)
  - Tokens (3): `JUDGEMENT`, `THE_HERMIT` (`discardOrExhaustCurseHand`), `WHEEL_OF_FORTUNE`
  - Strict boundary: Quest cards remain unmodeled. Knowledge Demon choices inherit CardModel.OnPlay.
-/
import Sts2Model

namespace Sts2Tests.Wave1Tests

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Combat
open Sts2Model.Content

private def mkCard! (entry : String) (pid : PlayerId := 1) (id : CardInstanceId)
    (upgraded : Bool := false) : CardInstance :=
  let base := (instantiateCard entry pid id).getD default
  if upgraded then (vanillaUpgradeCard base).toOption.getD base else base

private def mkPow (instId : PowerInstanceId) (ownerId : CreatureId) (entry : String) (amt : Int)
    (ptype : PowerType := .buff) (stype : PowerStackType := .counter)
    (itype : PowerInstanceType := .none) (applier : Option CreatureId := none)
    (allowNeg : Bool := false) : PowerInstance :=
  { instanceId := instId
  , modelId := ModelId.mkPower entry
  , ownerId := ownerId
  , applierId := applier
  , powerType := ptype
  , stackType := stype
  , instanceType := itype
  , allowNegative := allowNeg
  , amount := amt }

private def mkPlayer (pid : PlayerId := 1) (cid : CreatureId := 101) (energy : Nat := 3)
    (stars : Nat := 0) (hand : List CardInstance := []) (draw : List CardInstance := [])
    (discard : List CardInstance := []) (exhaust : List CardInstance := [])
    (orbs : List OrbInstance := []) (arrows : List ArrowSlot := []) : Player :=
  { playerId := pid
  , creatureId := cid
  , characterId := ModelId.mkCharacter "IRONCLAD"
  , baseMaxEnergy := energy
  , combatState := some
      { energy := energy
      , baseMaxEnergy := energy
      , stars := stars
      , turnNumber := 1
      , phase := .play
      , piles := { hand, draw, discard, exhaust }
      , orbQueue := { capacity := max 3 orbs.length, orbs := orbs }
      , arrows := arrows } }

private def mkAlly (id : CreatureId := 101) (pid : PlayerId := 1)
    (hp : Nat := 70) (blk : Nat := 0) (powers : List PowerInstance := []) : Creature :=
  { id := id
  , modelId := ModelId.mkCharacter "IRONCLAD"
  , side := .player
  , playerId := some pid
  , currentHp := hp
  , maxHp := max hp 70
  , block := blk
  , powers := powers }

private def mkEnemy (id : CreatureId := 200) (hp : Nat := 80) (blk : Nat := 0)
    (powers : List PowerInstance := []) : Creature :=
  { id := id
  , modelId := ModelId.mkMonster "BIG_DUMMY"
  , side := .enemy
  , currentHp := hp
  , maxHp := max hp 80
  , block := blk
  , powers := powers }

private def mkState (players : List Player) (allies : List Creature) (enemies : List Creature)
    (seed : UInt64 := 4242) : CombatState :=
  { combatId := 1
  , roundNumber := 1
  , currentSide := .player
  , isInProgress := true
  , players := players
  , allies := allies
  , enemies := enemies
  , rng := Rng.ofSeed seed
  , shuffleRng := some (Rng.ofSeed (seed + 1))
  , nextInstanceId := 500 }

private def findCreature (cs : CombatState) (id : CreatureId) : Creature :=
  (cs.findCreature id).getD default

private def playerState (cs : CombatState) (pid : PlayerId := 1) : PlayerCombatState :=
  ((cs.findPlayer pid).bind (·.combatState)).getD default

private def playerPiles (cs : CombatState) (pid : PlayerId := 1) : PlayerPiles :=
  (playerState cs pid).piles

/-- Shared registry boundary checked by the card coverage waves. -/
def checkQuestAndKnowledgeCards : Bool :=
  let quests := ["BYRDONIS_EGG", "LANTERN_KEY", "SPOILS_MAP"]
  let choices := ["AMNESIA", "DISINTEGRATION", "MIND_ROT", "SLOTH", "WASTE_AWAY"]
  quests.all (fun id => (lookupCardDef id).any fun d => d.onPlay.isNone && !d.inheritsEmptyOnPlay) &&
    ((lookupCardDef "DOWSING").any fun d =>
      d.cardType == .quest && d.onPlay.isSome && d.inheritsEmptyOnPlay && d.keywords.contains .unplayable) &&
    ((lookupCardDef "GUILTY").any fun d =>
      d.cardType == .curse && d.onPlay.isSome && d.inheritsEmptyOnPlay && d.keywords.contains .unplayable) &&
    choices.all (fun id => (lookupCardDef id).any fun d =>
      d.cardType == .status && d.onPlay.isSome && d.inheritsEmptyOnPlay && d.baseCost == -1)

private def checkSpecialWave1 : Bool :=
  let hookCurses := ["BAD_LUCK", "BURN", "DECAY", "DOUBT", "INFECTION", "SHAME", "VOID", "WITHER"]
  let cursesOk := hookCurses.all fun id =>
    match lookupCardDef id with
    | some d => d.inheritsEmptyOnPlay && d.onPlay.isSome && d.hooks.isSome
    | none => false
  let dagger := mkCard! "DINGY_DAGGER" 1 10
  let daggerUp : CardInstance := { dagger with instanceId := 11, upgradeLevel := 1, baseDamage := Dec.ofInt 9 }
  let cs := mkState [mkPlayer 1 101 3 0 [dagger, daggerUp]] [mkAlly 101 1] [mkEnemy 200 80]
  let r1 := execPlayCardHeadless vanillaEffectEnv cs 1 10 (some 200)
  let r2 := execPlayCardHeadless vanillaEffectEnv r1.combat 1 11 (some 200)
  let upgradeNone := (lookupCardDef "DINGY_DAGGER").any (·.upgradeOps.isNone)
  cursesOk && upgradeNone && r1.accepted && r2.accepted && (findCreature r2.combat 200).currentHp == 64

private def checkNecrobinderWave1 : Bool :=
  -- 1. EIDOLON: plays Ethereal playable Strike from exhaust, skips unplayable Dazed & non-ethereal Defend
  let eidolon := mkCard! "EIDOLON" 1 10
  let ethStrike := (mkCard! "STRIKE_NECROBINDER" 1 20).addKeyword .ethereal
  let ethDazed := mkCard! "DAZED" 1 21
  let plainDef := mkCard! "DEFEND_NECROBINDER" 1 22
  let csEid := mkState
    [mkPlayer 1 101 3 0 [eidolon] [] [] [ethStrike, ethDazed, plainDef]]
    [mkAlly 101 1] [mkEnemy 200 80]
  let rEid := execPlayCardHeadless vanillaEffectEnv csEid 1 10 none
  let eidOk := rEid.accepted &&
    (findCreature rEid.combat 200).currentHp == 74 &&
    (findCreature rEid.combat 101).block == 0
  -- 2. END_OF_DAYS: applies 29 Doom & kills doomed enemy (29 HP) while sparing non-doomed (35 HP)
  let eod := mkCard! "END_OF_DAYS" 1 10
  let csEod := mkState
    [mkPlayer 1 101 3 0 [eod]] [mkAlly 101 1] [mkEnemy 200 29, mkEnemy 201 35]
  let rEod := execPlayCardHeadless vanillaEffectEnv csEod 1 10 none
  let eodOk := rEod.accepted &&
    (findCreature rEod.combat 200).isDead &&
    (findCreature rEod.combat 201).isAlive &&
    (findCreature rEod.combat 201).getPowerAmount (ModelId.mkPower "DOOM_POWER") == 29
  -- 3. HANG + HANG_POWER: 10 + 20 + 40 = 70 damage; Strike unmultiplied (6 dmg)
  let h1 := mkCard! "HANG" 1 10
  let h2 := mkCard! "HANG" 1 11
  let h3 := mkCard! "HANG" 1 12
  let str := mkCard! "STRIKE_NECROBINDER" 1 13
  let csHang := mkState
    [mkPlayer 1 101 5 0 [h1, h2, h3, str]] [mkAlly 101 1] [mkEnemy 200 100]
  let rH1 := execPlayCardHeadless vanillaEffectEnv csHang 1 10 (some 200)
  let rH2 := execPlayCardHeadless vanillaEffectEnv rH1.combat 1 11 (some 200)
  let rH3 := execPlayCardHeadless vanillaEffectEnv rH2.combat 1 12 (some 200)
  let rHs := execPlayCardHeadless vanillaEffectEnv rH3.combat 1 13 (some 200)
  let hangOk := rH1.accepted && rH2.accepted && rH3.accepted && rHs.accepted &&
    (findCreature rH1.combat 200).currentHp == 90 &&
    (findCreature rH1.combat 200).getPowerAmount (ModelId.mkPower "HANG_POWER") == 2 &&
    (findCreature rH2.combat 200).currentHp == 70 &&
    (findCreature rH2.combat 200).getPowerAmount (ModelId.mkPower "HANG_POWER") == 4 &&
    (findCreature rH3.combat 200).currentHp == 30 &&
    (findCreature rH3.combat 200).getPowerAmount (ModelId.mkPower "HANG_POWER") == 8 &&
    (findCreature rHs.combat 200).currentHp == 24
  -- 4. SCULPTING_STRIKE: deals 12 upgraded dmg and filters out already-ethereal cards
  let sc := mkCard! "SCULPTING_STRIKE" 1 10 true
  let plainA := mkCard! "STRIKE_NECROBINDER" 1 20
  let alreadyEth := (mkCard! "DEFEND_NECROBINDER" 1 21).addKeyword .ethereal
  let csSc := mkState [mkPlayer 1 101 3 0 [sc, plainA, alreadyEth]] [mkAlly 101 1] [mkEnemy 200 80]
  let rSc := execPlayCardHeadless vanillaEffectEnv csSc 1 10 (some 200)
  let scOk := rSc.accepted && (findCreature rSc.combat 200).currentHp == 68 &&
    ((playerPiles rSc.combat).hand.find? (·.instanceId == 20)).any (·.hasKeyword .ethereal)
  eidOk && eodOk && hangOk && scOk

private def checkDefectWave1 : Bool :=
  -- 1. REBOOT: shuffles hand into draw even with empty discard & draws 4 (6 upgraded)
  let reb := mkCard! "REBOOT" 1 10
  let h1 := mkCard! "STRIKE_DEFECT" 1 20
  let h2 := mkCard! "DEFEND_DEFECT" 1 21
  let d1 := mkCard! "CLAW" 1 22
  let d2 := mkCard! "ZAP" 1 23
  let csReb := mkState [mkPlayer 1 101 3 0 [reb, h1, h2] [d1, d2] [] []] [mkAlly 101 1] [mkEnemy 200 80]
  let rReb := execPlayCardHeadless vanillaEffectEnv csReb 1 10 none
  let rebOk := rReb.accepted && rReb.combat.shuffleRng != csReb.shuffleRng &&
    (playerPiles rReb.combat).hand.length == 4 &&
    (playerPiles rReb.combat).exhaust.any (·.instanceId == 10)
  -- 2. SCRAPE: deals 7, draws 4 (0-cost Claw kept, 1-cost Strike discarded, X-cost Brace discarded, Sly 1-cost Defend auto-played)
  let scrape := mkCard! "SCRAPE" 1 10
  let c0 := mkCard! "CLAW" 1 20
  let c1 := mkCard! "STRIKE_DEFECT" 1 21
  let cX := mkCard! "BRACE" 1 22
  let cSly := { mkCard! "DEFEND_DEFECT" 1 23 with singleTurnSly := true }
  let csScr := mkState [mkPlayer 1 101 3 0 [scrape] [c0, c1, cX, cSly]] [mkAlly 101 1] [mkEnemy 200 80]
  let rScr := execPlayCardHeadless vanillaEffectEnv csScr 1 10 (some 200)
  let scrOk := rScr.accepted &&
    (findCreature rScr.combat 200).currentHp == 73 &&
    (findCreature rScr.combat 101).block == 5 &&
    ((playerPiles rScr.combat).hand.map (·.instanceId) == [20]) &&
    (playerPiles rScr.combat).discard.any (·.instanceId == 21) &&
    (playerPiles rScr.combat).discard.any (·.instanceId == 22) &&
    (playerPiles rScr.combat).discard.any (·.instanceId == 23)
  -- 3. SYNCHRONIZE: 2 Lightning + 1 Frost = 2 distinct OrbKinds -> +2 Focus (base), removed at turn end
  let syn := mkCard! "SYNCHRONIZE" 1 10
  let orbs := [OrbInstance.mkDefault 1 .lightning, OrbInstance.mkDefault 2 .lightning, OrbInstance.mkDefault 3 .frost]
  let csSyn := mkState [mkPlayer 1 101 3 0 [syn] [] [] [] orbs] [mkAlly 101 1] [mkEnemy 200 80]
  let rSyn := execPlayCardHeadless vanillaEffectEnv csSyn 1 10 none
  let synMidOk := rSyn.accepted &&
    (findCreature rSyn.combat 101).getPowerAmount (ModelId.mkPower "FOCUS_POWER") == 2 &&
    (findCreature rSyn.combat 101).getPowerAmount (ModelId.mkPower "SYNCHRONIZE_POWER") == 2
  let synEndOk := match runSideTurnEndLifecycle rSyn.combat (vanillaBehaviorRegistry rSyn.combat) .player [] with
    | .ok (ended, _) =>
        (findCreature ended 101).getPowerAmount (ModelId.mkPower "FOCUS_POWER") == 0 &&
        (findCreature ended 101).getPowerAmount (ModelId.mkPower "SYNCHRONIZE_POWER") == 0
    | .error _ => false
  rebOk && scrOk && synMidOk && synEndOk

private def checkFoolWave1 : Bool :=
  -- 1. ARROW_STAB & CHO_FIRM: check available arrow gating
  let stab0 := mkCard! "ARROW_STAB" 1 10
  let stab1 := mkCard! "ARROW_STAB" 1 11
  let firm0 := mkCard! "CHO_FIRM" 1 12
  let firm1 := mkCard! "CHO_FIRM" 1 13
  let shoot := mkCard! "QUICK_SHOT" 1 20
  let nonShoot := mkCard! "STRIKE_FOOL" 1 21
  let csNoArrow := mkState [mkPlayer 1 101 5 0 [stab0, firm0] [] [shoot, nonShoot]] [mkAlly 101 1] [mkEnemy 200 80]
  let rStab0 := execPlayCardHeadless vanillaEffectEnv csNoArrow 1 10 (some 200)
  let rFirm0 := execPlayCardHeadless vanillaEffectEnv rStab0.combat 1 12 none
  let csArrow := mkState
    [mkPlayer 1 101 5 0 [stab1, firm1] [] [shoot, nonShoot] [] [] [{}]]
    [mkAlly 101 1] [mkEnemy 200 80]
  let rStab1 := execPlayCardHeadless vanillaEffectEnv csArrow 1 11 (some 200)
  let rFirm1 := execPlayCardHeadless vanillaEffectEnv rStab1.combat 1 13 none
  let arrowGateOk := rStab0.accepted && rFirm0.accepted &&
    (findCreature rFirm0.combat 101).block == 6 &&
    !(playerPiles rStab0.combat).hand.any (·.instanceId == 20) &&
    rStab1.accepted && rFirm1.accepted &&
    (findCreature rFirm1.combat 101).block == 12 &&
    (playerPiles rStab1.combat).hand.any (·.instanceId == 20) &&
    !(playerPiles rStab1.combat).hand.any (·.instanceId == 21)
  -- 2. BOW_SMACK & KI_HOP: wasImpaled captured before killing blow still grants energy / draws cards
  let impPow := { mkPow 90 200 "IMPALED_POWER" 1 .none .counter .instancedPerApplier (some 101) with
    internalData := ImpaledArrows.writeTo {} (some { slots := [0] }) }
  let bow := mkCard! "BOW_SMACK" 1 10
  let csBow := mkState [mkPlayer 1 101 3 0 [bow] [] [] [] [] [{ status := .away }]]
    [mkAlly 101 1] [mkEnemy 200 5 0 [impPow], mkEnemy 201 80]
  let rBow := execPlayCardHeadless vanillaEffectEnv csBow 1 10 (some 200)
  let bowOk := rBow.accepted && (findCreature rBow.combat 200).isDead &&
    (playerState rBow.combat).energy == 3
  let hop := mkCard! "KI_HOP" 1 10
  let csHop := mkState [mkPlayer 1 101 3 0 [hop] [mkCard! "STRIKE_FOOL" 1 20, mkCard! "DEFEND_FOOL" 1 21] [] [] [] [{ status := .away }]]
    [mkAlly 101 1] [mkEnemy 200 5 0 [impPow], mkEnemy 201 80]
  let rHop := execPlayCardHeadless vanillaEffectEnv csHop 1 10 (some 200)
  let hopOk := rHop.accepted && (findCreature rHop.combat 200).isDead &&
    (playerPiles rHop.combat).hand.length == 2
  -- 3. BRACE (X=2 upgraded -> 22 Aim), NAIL (no-op non-impaled vs 20 dmg + 2 Weak + 2 Vuln impaled)
  let braceUp := mkCard! "BRACE" 1 10 true
  let nail0 := mkCard! "NAIL" 1 11
  let nail1 := mkCard! "NAIL" 1 12
  let csBraceNail := mkState [mkPlayer 1 101 2 0 [braceUp]] [mkAlly 101 1] [mkEnemy 200 80]
  let rBrace := execPlayCardHeadless vanillaEffectEnv csBraceNail 1 10 none
  let csNail := mkState [mkPlayer 1 101 5 0 [nail0, nail1]]
    [mkAlly 101 1] [mkEnemy 200 80, mkEnemy 201 80 0 [{ impPow with ownerId := 201 }]]
  let rNail0 := execPlayCardHeadless vanillaEffectEnv csNail 1 11 (some 200)
  let rNail1 := execPlayCardHeadless vanillaEffectEnv rNail0.combat 1 12 (some 201)
  let braceNailOk := rBrace.accepted &&
    (findCreature rBrace.combat 101).getPowerAmount (ModelId.mkPower "AIM_POWER") == 22 &&
    rNail0.accepted && (findCreature rNail0.combat 200).currentHp == 80 &&
    (findCreature rNail0.combat 200).getPowerAmount (ModelId.mkPower "WEAK_POWER") == 0 &&
    rNail1.accepted && (findCreature rNail1.combat 201).currentHp == 60 &&
    (findCreature rNail1.combat 201).getPowerAmount (ModelId.mkPower "WEAK_POWER") == 2 &&
    (findCreature rNail1.combat 201).getPowerAmount (ModelId.mkPower "VULNERABLE_POWER") == 2
  -- 4. WAH_HAMMER (2x impaled), WAH_SYMPHONY (counts all piles incl self), CHO_CHORUS, GROWTH
  let wh := mkCard! "WAH_HAMMER" 1 10
  let strike := mkCard! "STRIKE_FOOL" 1 11
  let csWh := mkState [mkPlayer 1 101 5 0 [wh, strike]] [mkAlly 101 1] [mkEnemy 200 80 0 [impPow], mkEnemy 201 80]
  let rWh := execPlayCardHeadless vanillaEffectEnv csWh 1 10 (some 200)
  let rWhS := execPlayCardHeadless vanillaEffectEnv rWh.combat 1 11 (some 200)
  let whOk := rWh.accepted && rWhS.accepted &&
    (findCreature rWh.combat 200).currentHp == 62 &&
    (findCreature rWhS.combat 200).currentHp == 56
  let sym := mkCard! "WAH_SYMPHONY" 1 10
  let symCs := mkState
    [mkPlayer 1 101 5 0 [sym, mkCard! "WAH_TOUCH" 1 20] [mkCard! "KI_REST" 1 21] [mkCard! "CHO_FIRM" 1 22] []]
    [mkAlly 101 1] [mkEnemy 200 80]
  let rSym := execPlayCardHeadless vanillaEffectEnv symCs 1 10 none
  let symOk := rSym.accepted && (findCreature rSym.combat 200).currentHp == 58 -- 6 + 4*4 = 22
  let chorus := mkCard! "CHO_CHORUS" 1 10
  let wTouch := mkCard! "WAH_TOUCH" 1 20
  let kHop := mkCard! "KI_HOP" 1 21
  let cReady := mkCard! "CHO_FIRM" 1 22
  let csChor := mkState [mkPlayer 1 101 5 0 [chorus, wTouch, kHop, cReady]] [mkAlly 101 1] [mkEnemy 200 80]
  let rChor := execPlayCardHeadless vanillaEffectEnv csChor 1 10 none
  let chorOk := rChor.accepted && (findCreature rChor.combat 101).block == 12 &&
    (playerPiles rChor.combat).hand.map (·.instanceId) == [22] &&
    (findCreature rChor.combat 200).currentHp < 80
  let growth := mkCard! "GROWTH" 1 10 true
  let sad1 := mkCard! "SADNESS" 1 20
  let sad2 := mkCard! "SADNESS" 1 21
  let keep := mkCard! "STRIKE_FOOL" 1 22
  let csGro := mkState [mkPlayer 1 101 3 0 [growth, sad1, sad2, keep]] [mkAlly 101 1] [mkEnemy 200 80]
  let rGro := execPlayCardHeadless vanillaEffectEnv csGro 1 10 none
  let groOk := rGro.accepted &&
    (playerPiles rGro.combat).hand.map (·.instanceId) == [22] &&
    (findCreature rGro.combat 101).getPowerAmount (ModelId.mkPower "STRETCH_POWER") == 12
  arrowGateOk && bowOk && hopOk && braceNailOk && whOk && symOk && chorOk && groOk

private def checkRegentAndIroncladWave1 : Bool :=
  -- 1. CONSTELLATION: P1 pays 2 stars, P2 draws 1, gains 1 energy, gains 9 + caster Dex block (P1 Dex 5 -> 14)
  let con := mkCard! "CONSTELLATION" 1 10
  let p1 := mkPlayer 1 101 3 2 [con]
  let p2 := mkPlayer 2 102 1 0 [] [mkCard! "STRIKE_REGENT" 2 20]
  let c1 := mkAlly 101 1 70 0 [mkPow 90 101 "DEXTERITY_POWER" 5]
  let c2 := mkAlly 102 2 70 0 [mkPow 91 102 "DEXTERITY_POWER" 2]
  let csCon := mkState [p1, p2] [c1, c2] [mkEnemy 200 80]
  let rCon := execPlayCardHeadless vanillaEffectEnv csCon 1 10 (some 102)
  let conOk := rCon.accepted &&
    (playerState rCon.combat 1).stars == 0 &&
    (playerPiles rCon.combat 2).hand.map (·.instanceId) == [20] &&
    (playerState rCon.combat 2).energy == 2 &&
    (findCreature rCon.combat 102).block == 14
  -- 2. HEIRLOOM_HAMMER: colorless filter (FINESSE/SHIV/APOTHEOSIS ok, STRIKE_REGENT/CALTROPS/STACK rejected)
  let hh := mkCard! "HEIRLOOM_HAMMER" 1 10
  let cFin := mkCard! "FINESSE" 1 20
  let cShiv := mkCard! "SHIV" 1 21
  let cApo := mkCard! "APOTHEOSIS" 1 22
  let cReg := mkCard! "STRIKE_REGENT" 1 23
  let cCal := mkCard! "CALTROPS" 1 24
  let cSta := mkCard! "STACK" 1 25
  let csHh := mkState [mkPlayer 1 101 5 0 [hh, cFin, cShiv, cApo, cReg, cCal, cSta]]
    [mkAlly 101 1] [mkEnemy 200 80]
  let rHhPend := execPlayCardHeadless vanillaEffectEnv csHh 1 10 (some 200)
  let hhFilterOk := match rHhPend.pending with
    | some pend => pend.candidates == [20, 21, 22]
    | none => false
  let hhResOk := match rHhPend.pending with
    | some pend =>
        match resumeCardPlay vanillaEffectEnv rHhPend.combat pend 0 [(1, pend.choiceId, .cards [20])] rHhPend.sync with
        | .ok res => (playerPiles res.combat 1).hand.countP (·.modelId == ModelId.mkCard "FINESSE") == 2 &&
            (findCreature res.combat 200).currentHp == 60
        | .error _ => false
    | none => false
  -- 3. OUTRAGE: deals 9 dmg and clones self into living P1 + living P2 discard, NOT dead P3
  let out := mkCard! "OUTRAGE" 1 10
  let csOut := mkState
    [mkPlayer 1 101 3 0 [out], mkPlayer 2 102, mkPlayer 3 103]
    [mkAlly 101 1 70, mkAlly 102 2 50, mkAlly 103 3 0]
    [mkEnemy 200 80]
  let rOut := execPlayCardHeadless vanillaEffectEnv csOut 1 10 (some 200)
  let outOk := rOut.accepted &&
    (findCreature rOut.combat 200).currentHp == 71 &&
    (playerPiles rOut.combat 1).discard.countP (·.modelId == ModelId.mkCard "OUTRAGE") == 2 &&
    (playerPiles rOut.combat 2).discard.countP (·.modelId == ModelId.mkCard "OUTRAGE") == 1 &&
    (playerPiles rOut.combat 3).discard.isEmpty
  conOk && hhFilterOk && hhResOk && outOk

private def checkTokensWave1 : Bool :=
  -- 1. JUDGEMENT: kills <= 30 (40 upgraded), spares 31 (41 upgraded)
  let j0a := mkCard! "JUDGEMENT" 1 10
  let j0b := mkCard! "JUDGEMENT" 1 11
  let j1 := mkCard! "JUDGEMENT" 1 12 true
  let csJ := mkState [mkPlayer 1 101 3 0 [j0a, j0b, j1]] [mkAlly 101 1] [mkEnemy 200 31, mkEnemy 201 30, mkEnemy 202 40]
  let rJ1 := execPlayCardHeadless vanillaEffectEnv csJ 1 10 (some 200)
  let rJ2 := execPlayCardHeadless vanillaEffectEnv rJ1.combat 1 11 (some 201)
  let rJ3 := execPlayCardHeadless vanillaEffectEnv rJ2.combat 1 12 (some 202)
  let jOk := rJ1.accepted && (findCreature rJ1.combat 200).isAlive &&
    rJ2.accepted && (findCreature rJ2.combat 201).isDead &&
    rJ3.accepted && (findCreature rJ3.combat 202).isDead
  -- 2. THE_HERMIT: Curse goes to Exhaust; non-Curse goes to Discard & triggers Sly; then draws 2
  let her1 := mkCard! "THE_HERMIT" 1 10
  let curse := mkCard! "ASCENDERS_BANE" 1 20
  let drawCards := [mkCard! "STRIKE_IRONCLAD" 1 30, mkCard! "DEFEND_IRONCLAD" 1 31]
  let csHerCurse := mkState [mkPlayer 1 101 3 0 [her1, curse] drawCards] [mkAlly 101 1] [mkEnemy 200 80]
  let rHerCurse := execPlayCardHeadless vanillaEffectEnv csHerCurse 1 10 none
  let herCurseOk := rHerCurse.accepted &&
    (playerPiles rHerCurse.combat).exhaust.any (·.instanceId == 20) &&
    (playerPiles rHerCurse.combat).hand.map (·.instanceId) == [30, 31]
  let her2 := mkCard! "THE_HERMIT" 1 10
  let slyDef := { mkCard! "DEFEND_IRONCLAD" 1 20 with singleTurnSly := true }
  let csHerSly := mkState [mkPlayer 1 101 3 0 [her2, slyDef] drawCards] [mkAlly 101 1] [mkEnemy 200 80]
  let rHerSly := execPlayCardHeadless vanillaEffectEnv csHerSly 1 10 none
  let herSlyOk := rHerSly.accepted &&
    (playerPiles rHerSly.combat).discard.any (·.instanceId == 20) &&
    (findCreature rHerSly.combat 101).block == 5 &&
    (playerPiles rHerSly.combat).hand.map (·.instanceId) == [30, 31]
  let herEmpty := mkCard! "THE_HERMIT" 1 10
  let csHerEmpty := mkState [mkPlayer 1 101 3 0 [herEmpty] drawCards] [mkAlly 101 1] [mkEnemy 200 80]
  let rHerEmpty := execPlayCardHeadless vanillaEffectEnv csHerEmpty 1 10 none
  let herEmptyOk := rHerEmpty.accepted && (playerPiles rHerEmpty.combat).hand.map (·.instanceId) == [30, 31]
  -- 3. WHEEL_OF_FORTUNE: discards hand, draws 7, triggers Sly (also draws on empty hand)
  let wof := mkCard! "WHEEL_OF_FORTUNE" 1 10
  let slyHand := { mkCard! "DEFEND_IRONCLAD" 1 20 with singleTurnSly := true }
  let d7 := (List.range 7).map fun i => mkCard! "STRIKE_IRONCLAD" 1 (30 + i)
  let csWof := mkState [mkPlayer 1 101 3 0 [wof, slyHand] d7] [mkAlly 101 1] [mkEnemy 200 80]
  let rWof := execPlayCardHeadless vanillaEffectEnv csWof 1 10 none
  let wofOk := rWof.accepted &&
    (playerPiles rWof.combat).hand.length == 7 &&
    (playerPiles rWof.combat).discard.any (·.instanceId == 20) &&
    (findCreature rWof.combat 101).block == 5
  let csWofEmpty := mkState [mkPlayer 1 101 3 0 [mkCard! "WHEEL_OF_FORTUNE" 1 10] d7] [mkAlly 101 1] [mkEnemy 200 80]
  let rWofEmpty := execPlayCardHeadless vanillaEffectEnv csWofEmpty 1 10 none
  let wofEmptyOk := rWofEmpty.accepted && (playerPiles rWofEmpty.combat).hand.length == 7
  jOk && herCurseOk && herSlyOk && herEmptyOk && wofOk && wofEmptyOk

def allWave1Tests : List (String × Bool) :=
  [ ("wave1_strict_unmodeled_boundary", checkQuestAndKnowledgeCards)
  , ("wave1_special_8_hooks_and_dingy_dagger", checkSpecialWave1)
  , ("wave1_necrobinder_4_cards", checkNecrobinderWave1)
  , ("wave1_defect_3_cards", checkDefectWave1)
  , ("wave1_fool_10_cards", checkFoolWave1)
  , ("wave1_regent_and_ironclad_3_cards", checkRegentAndIroncladWave1)
  , ("wave1_tokens_3_cards", checkTokensWave1) ]

end Sts2Tests.Wave1Tests
