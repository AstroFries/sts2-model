/-
  Unified Act3 monster definitions (25 monsters, plus two shared constructs).
-/
import Sts2Model.Content.Types

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Combat

open Sts2Model.Hook

private def strike (id : String) (base asc : Nat) (hits : Nat := 1)
    (afterAttack : EffectM Unit := pure ()) : MonsterMove :=
  { moveId := id, isAttackIntent := true, effect := do
      EffectM.attackAsc .allAllies { threshold := 9, baseVal := base, ascVal := asc } hits
      afterAttack }

private def applyToPlayers (power : PowerInstance) (amount : Int) : EffectM Unit := do
  for c in (← EffectM.getCombat).allies do
    if c.isPlayer then EffectM.applyPower (.creature c.id) power (Dec.ofInt amount)

/-- Several native calls explicitly pass null as the applier. -/
private def applyUnattributed (id : CreatureId) (power : PowerInstance) (amount : Nat) : EffectM Unit := do
  let ctx ← EffectM.getCtx
  let cs ← EffectM.getCombat
  let (next, applied) := Sts2Model.Command.applyPower cs (ctx.behaviorReg cs) power id (Dec.ofNat amount) none
  EffectM.setCombat next
  if applied.isSome then
    EffectM.emitHistory [.powerReceived cs.roundNumber cs.currentSide power.modelId id none amount]

private def possess (entry : String) : EffectM Unit := do
  applyUnattributed (← EffectM.getCtx).actorCid (mkGenPower entry .buff .single .none false) 1

private def uniform (id : String) (repeatType : MoveRepeatType) : DynamicMonsterBranch :=
  { target := { stateId := id, repeatType }, conditions := [], weight := (1, 1) }

private def highVoltage : EffectM Unit :=
  EffectM.applyPower .self (mkGenPower "HIGH_VOLTAGE_POWER" .buff .counter .none false) (Dec.ofNat 2)

/-- Non-boss Act 3 HP and Rampart multiplier. -/
private def gloryScale : Dec := Dec.ofScaled 12 1

private def bot (entry move : String) (lo hi : Nat) : SpawnMonsterSpec :=
  { modelId := ModelId.mkMonster entry, initialMoveId := move
  , minHpBase := lo, maxHpBase := hi, minHpAsc := lo + 1, maxHpAsc := hi + 1 }

private def defenseSpawns := [bot "GUARDBOT" "GUARD_MOVE" 16 20, bot "NOISEBOT" "NOISE_MOVE" 18 23]
private def aggroSpawns := [bot "ZAPBOT" "ZAP" 18 23, bot "STABBOT" "STAB_MOVE" 18 23]

/-- Fabricator.cs:110–118. The exclusion belongs to the summoner and survives bot death.
    GetNextSlot scans the encounter's ordered slots from the front. -/
private def spawnBot (pool : List SpawnMonsterSpec) : EffectM Unit := do
  let ctx ← EffectM.getCtx
  let cs ← EffectM.getCombat
  let some owner := (cs.findCreature ctx.actorCid).bind (·.monster)
    | EffectM.fail "missing Fabricator"
  let some rng := cs.monsterAiRng | EffectM.fail "missing MonsterAi stream"
  if let some previous := owner.lastSpawned then
    unless (defenseSpawns ++ aggroSpawns).any (·.modelId.entry == previous) do
      EffectM.fail s!"unknown Fabricator spawn {previous}"
  let options := pool.filter fun spec => some spec.modelId.entry != owner.lastSpawned
  let (some spec, next) := rng.nextItem options | EffectM.fail "empty Fabricator spawn pool"
  let slots := ["bot1", "bot2", "fabricator", "bot3", "bot4"]
  EffectM.setCombat <| ({ cs with monsterAiRng := some next } : CombatState).updateCreature ctx.actorCid fun c =>
    { c with monster := c.monster.map fun m => { m with lastSpawned := some spec.modelId.entry } }
  EffectM.spawnMonstersInLastFreeSlots slots 1 spec (do
    if spec.modelId == ModelId.mkMonster "ZAPBOT" then highVoltage
    EffectM.withCtx (fun child => { child with powerApplier := some ctx.actorCid })
      (EffectM.applyPower .self (mkMinionPower 0) Dec.one)) false (some gloryScale)

private def bootUp : EffectM Unit := do
  let remaining ← EffectM.getActorPowerAmount (ModelId.mkPower "STOCK_POWER")
  EffectM.gainBlockAsc .self { threshold := 9, baseVal := 10, ascVal := 15 }
  let gain ← EffectM.evalAscensionVal { threshold := 9, baseVal := 3, ascVal := 4 }
  EffectM.applyPower .self (mkStrengthPower 0) (gain.mul (Dec.ofInt (2 - remaining)))

/-- TestSubject.cs:263–285,342–349. Unlike a replacement, revival does not roll HP.
    Escalation stores the number of completed revivals, not the turn number. -/
private def respawnSubject : EffectM Unit := do
  let ctx ← EffectM.getCtx
  let cs ← EffectM.getCombat
  let phase := (← EffectM.getActorEscalation) + 1
  let hp ← match phase with
    | 1 => pure (if cs.ascensionLevel ≥ 8 then 212 else 200)
    | 2 => pure (if cs.ascensionLevel ≥ 8 then 313 else 300)
    | _ => EffectM.fail s!"invalid Test Subject revival {phase}"
  let scaled := if cs.players.length > 1 then
      (Dec.ofNat (hp * cs.players.length)).mul (Dec.ofScaled 13 1) else Dec.ofNat hp
  let adaptable := ModelId.mkPower "ADAPTABLE_POWER"
  EffectM.patchActorPowerData adaptable [(InternalKey.adaptableReviving, none)]
  EffectM.modifyCombat fun s =>
    let next := s.updateCreature ctx.actorCid fun c =>
      { c with monster := c.monster.map fun m =>
        { m with escalation := phase, shouldDisappearFromDoom := phase ≥ 2 } }
    let resized := Sts2Model.Command.setMaxHp next ctx.actorCid scaled
    Sts2Model.Command.healWithHooks resized (ctx.behaviorReg resized) ctx.actorCid scaled
  if phase == 1 then
    EffectM.applyPower .self (mkGenPower "PAINFUL_STABS_POWER" .buff .counter .none false) Dec.one
  else
    EffectM.applyPower .self (mkGenPower "NEMESIS_POWER" .buff .single .none false) Dec.one
    EffectM.removePower .self adaptable
    EffectM.removePower .self (ModelId.mkPower "PAINFUL_STABS_POWER")

/-- MagiKnight.cs:78–96: an existing DampenPower only gains a caster; it is not reapplied. -/
private def dampen : EffectM Unit := do
  let caster := (← EffectM.getCtx).actorCid
  let key := InternalKey.dampenCasters
  for c in (← EffectM.getCombat).allies do
    if c.isPlayer then
      match c.getPower (ModelId.mkPower "DAMPEN_POWER") with
      | some p =>
          let casters := p.internalData.getNatListD key
          if !casters.contains caster then
            EffectM.modifyCombat fun cs => cs.patchPowerData c.id p.instanceId
              [(key, some (.natList (caster :: casters)))]
      | none =>
          EffectM.applyPower (.creature c.id)
            { (mkGenPower "DAMPEN_POWER" .debuff .none .none false) with
              internalData := InternalData.empty.setNatList key [caster] }
            Dec.one

private def multiClaw : EffectM Unit := do
  let actor := (← EffectM.getCtx).actorCid
  let some m := ((← EffectM.getCombat).findCreature actor).bind (·.monster)
    | EffectM.fail "missing Multi Claw actor"
  let hits := (if ← EffectM.isDreadMode then 4 else 3) + m.movesPerformed
  EffectM.attackAsc .allAllies { threshold := 9, baseVal := 10, ascVal := 11 } hits
  EffectM.modifyCombat fun cs => cs.updateCreature actor fun c =>
    { c with monster := c.monster.map fun info => { info with movesPerformed := info.movesPerformed + 1 } }

def act3MonsterDefs : List MonsterDef := [
  { id := "AEONGLASS"
  , initialStateId := "EBB_MOVE"
  , nodes := [
      { id := "EBB_MOVE", followUpId := "EYE_LASERS_MOVE" },
      { id := "EYE_LASERS_MOVE", followUpId := "INCREASING_INTENSITY_MOVE" },
      { id := "INCREASING_INTENSITY_MOVE", followUpId := "EBB_MOVE" } ]
  , moves := [
      { moveId := "EBB_MOVE", effect := (do
        EffectM.attackAsc .allAllies { threshold := 9, baseVal := 22, ascVal := 26 } 1 DamageProps.monsterMove true
        EffectM.gainBlock .self (Dec.ofNat 33) BlockProps.monsterMove) },
      { moveId := "EYE_LASERS_MOVE", effect := (EffectM.attackAsc .allAllies { threshold := 9, baseVal := 11, ascVal := 12 } 2 DamageProps.monsterMove true) },
      { moveId := "INCREASING_INTENSITY_MOVE", requiresShuffleRng := true, effect := (do
        EffectM.escalateCardDamage (ModelId.mkCard "WITHER") (Dec.ofNat 3)
        let dread ← EffectM.isDreadMode
        let count : AscensionVal := if dread then { threshold := 9, baseVal := 2, ascVal := 3 }
          else { threshold := 9, baseVal := 1, ascVal := 2 }
        EffectM.addGeneratedCardsToPlayers "WITHER" [(if dread then .draw else .discard, .random, count)]
        let base ← EffectM.evalAscensionVal { threshold := 9, baseVal := 3, ascVal := 4 }
        let esc ← EffectM.getActorEscalation
        EffectM.applyPower .self (mkStrengthPower 0) (base.add (Dec.ofNat (esc - 1)))) } ]
  , afterAddedToRoom := (do
        EffectM.applyLinkedPowerToOpponents { (mkGenPower "WITHERING_PRESENCE_POWER" .buff .counter .instanced false) with internalData := InternalData.empty.setOptNat InternalKey.playsUntilTrigger (some 6) } (Dec.ofNat 6) true
        EffectM.applyPower .self (mkGenPower "ARTIFACT_POWER" .buff .counter .none false) (Dec.ofNat 3)) },
  { id := "AXEBOT"
  , initialStateId := "HAMMER_UPPERCUT_MOVE"
  , nodes := [
      { id := "BOOT_UP_MOVE", followUpId := "HAMMER_UPPERCUT_MOVE" },
      { id := "HAMMER_UPPERCUT_MOVE", followUpId := "ONE_TWO_MOVE" },
      { id := "ONE_TWO_MOVE", followUpId := "HAMMER_UPPERCUT_MOVE" } ]
  , moves := [
      { moveId := "BOOT_UP_MOVE", effect := bootUp },
      strike "HAMMER_UPPERCUT_MOVE" 14 18 1 (do
        applyToPlayers (mkWeakPower 2) 2
        applyToPlayers (mkFrailPower 2) 2),
      strike "ONE_TWO_MOVE" 10 11 2 ]
  , afterAddedToRoom := do
      applyUnattributed (← EffectM.getCtx).actorCid (mkGenPower "STOCK_POWER" .buff .counter .none false) 2 },
  { id := "DEVOTED_SCULPTOR"
  , initialStateId := "FORBIDDEN_INCANTATION_MOVE"
  , nodes := [
      { id := "FORBIDDEN_INCANTATION_MOVE", followUpId := "SAVAGE_MOVE" },
      { id := "SAVAGE_MOVE", followUpId := "SAVAGE_MOVE" } ]
  , moves := [
      { moveId := "FORBIDDEN_INCANTATION_MOVE", effect := (EffectM.applyPowerAsc .self (mkGenPower "RITUAL_POWER" .buff .counter .none false) (AscensionVal.const 9)) },
      { moveId := "SAVAGE_MOVE", effect := (EffectM.attackAsc .allAllies { threshold := 9, ascVal := 15, baseVal := 12 } 1 DamageProps.monsterMove true) } ] },
  { id := "FABRICATOR"
  , initialStateId := "fabricateBranch"
  , nodes := [
      { id := "fabricateBranch", isConditionalBranch := true
        condBranches := [(.livingTeammatesLe 3, "RAND")], fallbackId := "DISINTEGRATE_MOVE" },
      { id := "RAND", dynamicBranches := [uniform "FABRICATE_MOVE" .canRepeatForever,
                                         uniform "FABRICATING_STRIKE_MOVE" .canRepeatForever] },
      { id := "FABRICATE_MOVE", followUpId := "fabricateBranch" },
      { id := "FABRICATING_STRIKE_MOVE", followUpId := "fabricateBranch" },
      { id := "DISINTEGRATE_MOVE", followUpId := "fabricateBranch" } ]
  , moves := [
      { moveId := "FABRICATE_MOVE", effect := do
          spawnBot defenseSpawns
          spawnBot aggroSpawns },
      strike "FABRICATING_STRIKE_MOVE" 18 21 1 (spawnBot aggroSpawns),
      strike "DISINTEGRATE_MOVE" 11 13 ] },
  { id := "FLAIL_KNIGHT"
  , initialStateId := "RAM_MOVE"
  , nodes := [
      { id := "WAR_CHANT", followUpId := "RAND" },
      { id := "FLAIL_MOVE", followUpId := "RAND" },
      { id := "RAM_MOVE", followUpId := "RAND" },
      { id := "RAND", dynamicBranches := [
          uniform "WAR_CHANT" .cannotRepeat, uniform "FLAIL_MOVE" (.canRepeatXTimes 2),
          uniform "RAM_MOVE" (.canRepeatXTimes 2) ] } ]
  , moves := [
      { moveId := "WAR_CHANT", effect := EffectM.applyPower .self (mkStrengthPower 3) (Dec.ofNat 3) },
      strike "FLAIL_MOVE" 9 10 2,
      strike "RAM_MOVE" 15 17 ] },
  { id := "FROG_KNIGHT"
  , initialStateId := "TONGUE_LASH", preRollMoves := true
  , nodes := [
      { id := "TONGUE_LASH", followUpId := "STRIKE_DOWN_EVIL" },
      { id := "STRIKE_DOWN_EVIL", followUpId := "FOR_THE_QUEEN" },
      { id := "FOR_THE_QUEEN", followUpId := "CHECK_CHARGE" },
      { id := "CHECK_CHARGE", isConditionalBranch := true
        condBranches := [(.escalationLt 1, "CHECK_HEALTH")], fallbackId := "TONGUE_LASH" },
      { id := "CHECK_HEALTH", isConditionalBranch := true
        condBranches := [(.hpBelowHalf, "BEETLE_CHARGE")], fallbackId := "TONGUE_LASH" },
      { id := "BEETLE_CHARGE", followUpId := "TONGUE_LASH" } ]
  , moves := [
      strike "TONGUE_LASH" 13 14 1 (applyToPlayers (mkFrailPower 2) 2),
      strike "STRIKE_DOWN_EVIL" 21 23,
      { moveId := "FOR_THE_QUEEN", effect := EffectM.applyPower .self (mkStrengthPower 5) (Dec.ofNat 5) },
      { moveId := "BEETLE_CHARGE", isAttackIntent := true, effect := do
          EffectM.incrementActorEscalation
          EffectM.attackAsc .allAllies { threshold := 9, baseVal := 35, ascVal := 40 } } ]
  , afterAddedToRoom := EffectM.applyPowerAsc .self (mkPlatingPower 15) { threshold := 8, baseVal := 15, ascVal := 19 } },
  { id := "GLOBE_HEAD"
  , initialStateId := "SHOCKING_SLAP"
  , nodes := [
      { id := "SHOCKING_SLAP", followUpId := "THUNDER_STRIKE" },
      { id := "THUNDER_STRIKE", followUpId := "GALVANIC_BURST" },
      { id := "GALVANIC_BURST", followUpId := "SHOCKING_SLAP" } ]
  , moves := [
      strike "SHOCKING_SLAP" 13 14 1 (applyToPlayers (mkFrailPower 2) 2),
      strike "THUNDER_STRIKE" 6 7 3,
      { moveId := "GALVANIC_BURST", isAttackIntent := true, effect := do
          EffectM.attackAsc .allAllies { threshold := 9, baseVal := 16, ascVal := 17 } 1
          EffectM.applyPower .self (mkStrengthPower 2) (Dec.ofNat 2) } ]
  , afterAddedToRoom := EffectM.applyPowerAsc .self
      (mkGenPower "GALVANIC_POWER" .buff .counter .none false) { threshold := 9, baseVal := 6, ascVal := 8 } },
  { id := "GUARDBOT"
  , initialStateId := "GUARD_MOVE"
  , nodes := [{ id := "GUARD_MOVE", followUpId := "GUARD_MOVE" }]
  , moves := [{ moveId := "GUARD_MOVE", effect := do
      for enemy in (← EffectM.getCombat).enemies do
        if enemy.modelId == ModelId.mkMonster "FABRICATOR" then
          EffectM.gainBlock (.creature enemy.id) (Dec.ofNat 15) BlockProps.nonCardUnpowered }] },
  { id := "LIVING_SHIELD"
  , initialStateId := "SHIELD_SLAM_MOVE", preRollMoves := true
  , nodes := [
      { id := "SHIELD_SLAM_MOVE", followUpId := "SHIELD_SLAM_BRANCH" },
      { id := "SHIELD_SLAM_BRANCH", isConditionalBranch := true
        condBranches := [(.livingTeammatesLe 1, "SMASH_MOVE")], fallbackId := "SHIELD_SLAM_MOVE" },
      { id := "SMASH_MOVE", followUpId := "SMASH_MOVE" } ]
  , moves := [strike "SHIELD_SLAM_MOVE" 6 6,
              strike "SMASH_MOVE" 16 18 1 (EffectM.applyPower .self (mkStrengthPower 3) (Dec.ofNat 3))]
  , afterAddedToRoom := do
      let n := (← EffectM.getCombat).players.length
      let amount := if n > 1 then (Dec.ofNat (25 * n)).mul gloryScale else Dec.ofNat 25
      EffectM.applyPower .self (mkGenPower "RAMPART_POWER" .buff .counter .none false) amount },
  { id := "MAGI_KNIGHT"
  , initialStateId := "POWER_SHIELD_MOVE"
  , nodes := [
      { id := "POWER_SHIELD_MOVE", followUpId := "DAMPEN_MOVE" },
      { id := "DAMPEN_MOVE", followUpId := "RAM_MOVE" },
      { id := "RAM_MOVE", followUpId := "PREP_MOVE" },
      { id := "PREP_MOVE", followUpId := "MAGIC_BOMB" },
      { id := "MAGIC_BOMB", followUpId := "RAM_MOVE" } ]
  , moves := [
      strike "POWER_SHIELD_MOVE" 6 7 1 (EffectM.gainBlockAsc .self
        { threshold := 8, baseVal := 5, ascVal := 9 } BlockProps.monsterMove),
      { moveId := "DAMPEN_MOVE", effect := dampen },
      strike "RAM_MOVE" 10 11,
      { moveId := "PREP_MOVE", effect := EffectM.gainBlockAsc .self
          { threshold := 8, baseVal := 5, ascVal := 9 } BlockProps.monsterMove },
      strike "MAGIC_BOMB" 35 40 ] },
  { id := "MECHA_KNIGHT"
  , initialStateId := "CHARGE_MOVE"
  , nodes := [
      { id := "CHARGE_MOVE", followUpId := "FLAMETHROWER_MOVE" },
      { id := "FLAMETHROWER_MOVE", followUpId := "WINDUP_MOVE" },
      { id := "WINDUP_MOVE", followUpId := "HEAVY_CLEAVE_MOVE" },
      { id := "HEAVY_CLEAVE_MOVE", followUpId := "FLAMETHROWER_MOVE" } ]
  , moves := [
      strike "CHARGE_MOVE" 25 30,
      strike "FLAMETHROWER_MOVE" 8 12 1 (EffectM.addGeneratedCardsToPlayers "BURN" [(.hand, .bottom, .const 4)]),
      { moveId := "WINDUP_MOVE", effect := do
          EffectM.gainBlock .self (Dec.ofNat 15) BlockProps.monsterMove
          EffectM.applyPower .self (mkStrengthPower 5) (Dec.ofNat 5) },
      strike "HEAVY_CLEAVE_MOVE" 35 40 ]
  , afterAddedToRoom := EffectM.applyPower .self (mkArtifactPower 3) (Dec.ofNat 3) },
  { id := "NOISEBOT"
  , initialStateId := "NOISE_MOVE"
  , nodes := [{ id := "NOISE_MOVE", followUpId := "NOISE_MOVE" }]
  , moves := [{ moveId := "NOISE_MOVE", requiresShuffleRng := true
                effect := EffectM.addGeneratedCardsToPlayers "DAZED"
                  [(.discard, .bottom, .const 1), (.draw, .random, .const 1)] false }] },
  { id := "OWL_MAGISTRATE"
  , initialStateId := "MAGISTRATE_SCRUTINY"
  , nodes := [
      { id := "MAGISTRATE_SCRUTINY", followUpId := "PECK_ASSAULT" },
      { id := "PECK_ASSAULT", followUpId := "JUDICIAL_FLIGHT" },
      { id := "JUDICIAL_FLIGHT", followUpId := "VERDICT" },
      { id := "VERDICT", followUpId := "MAGISTRATE_SCRUTINY" } ]
  , moves := [
      strike "MAGISTRATE_SCRUTINY" 16 17,
      strike "PECK_ASSAULT" 4 4 6,
      { moveId := "JUDICIAL_FLIGHT", effect := EffectM.applyPower .self
          (mkGenPower "SOAR_POWER" .buff .single .none false) Dec.one },
      strike "VERDICT" 33 36 1 (do
        applyToPlayers (mkVulnerablePower 4) 4
        EffectM.removePower .self (ModelId.mkPower "SOAR_POWER")) ] },
  { id := "QUEEN"
  , initialStateId := "QUEEN_INIT", preRollMoves := true
  , nodes := [
      { id := "QUEEN_INIT", isConditionalBranch := true
        condBranches := [(.dreadMode, "DREAD_INITIAL_MOVE")], fallbackId := "PUPPET_STRINGS_MOVE" },
      { id := "PUPPET_STRINGS_MOVE", followUpId := "YOU_ARE_MINE_MOVE" },
      { id := "DREAD_INITIAL_MOVE", followUpId := "YOURE_MINE_NOW_BRANCH" },
      { id := "YOU_ARE_MINE_MOVE", followUpId := "YOURE_MINE_NOW_BRANCH" },
      { id := "YOURE_MINE_NOW_BRANCH", isConditionalBranch := true
        condBranches := [(.livingTeammatesLe 1, "OFF_WITH_YOUR_HEAD_MOVE")]
        fallbackId := "BURN_BRIGHT_FOR_ME_MOVE" },
      { id := "BURN_BRIGHT_FOR_ME_MOVE", followUpId := "BURN_BRIGHT_FOR_ME_BRANCH" },
      { id := "BURN_BRIGHT_FOR_ME_BRANCH", isConditionalBranch := true
        condBranches := [(.livingTeammatesLe 1, "OFF_WITH_YOUR_HEAD_MOVE")]
        fallbackId := "BURN_BRIGHT_FOR_ME_MOVE" },
      { id := "OFF_WITH_YOUR_HEAD_MOVE", followUpId := "EXECUTION_MOVE" },
      { id := "EXECUTION_MOVE", followUpId := "ENRAGE_MOVE" },
      { id := "ENRAGE_MOVE", followUpId := "OFF_WITH_YOUR_HEAD_MOVE" } ]
  , moves := [
      { moveId := "PUPPET_STRINGS_MOVE", effect := EffectM.applyPower .allAllies
          (mkGenPower "CHAINS_OF_BINDING_POWER" .debuff .counter .none false) (Dec.ofNat 3) },
      { moveId := "YOU_ARE_MINE_MOVE", effect := do
          applyToPlayers (mkFrailPower 99) 99
          applyToPlayers (mkWeakPower 99) 99
          applyToPlayers (mkVulnerablePower 99) 99 },
      { moveId := "DREAD_INITIAL_MOVE", effect := do
          EffectM.applyPower .allAllies
            (mkGenPower "CHAINS_OF_BINDING_POWER" .debuff .counter .none false) (Dec.ofNat 3)
          applyToPlayers (mkFrailPower 99) 99
          applyToPlayers (mkWeakPower 99) 99
          applyToPlayers (mkVulnerablePower 99) 99 },
      { moveId := "BURN_BRIGHT_FOR_ME_MOVE", effect := do
          let ctx ← EffectM.getCtx
          let amount := if ← EffectM.isDreadMode then 2 else 1
          for mate in (← EffectM.getCombat).enemies do
            if mate.id != ctx.actorCid then
              EffectM.applyPower (.creature mate.id) (mkStrengthPower amount) (Dec.ofInt amount)
          EffectM.gainBlock .self (Dec.ofNat 20) BlockProps.monsterMove },
      strike "OFF_WITH_YOUR_HEAD_MOVE" 3 4 5,
      strike "EXECUTION_MOVE" 15 18,
      { moveId := "ENRAGE_MOVE", effect := EffectM.applyPower .self (mkStrengthPower 2) (Dec.ofNat 2) } ] },
  { id := "SCROLL_OF_BITING"
  , initialStateId := "CHOMP"
  , nodes := [
      { id := "CHOMP", followUpId := "MORE_TEETH" },
      { id := "CHEW", followUpId := "rand" },
      { id := "MORE_TEETH", followUpId := "CHEW" },
      { id := "rand", dynamicBranches := [
          uniform "CHOMP" .cannotRepeat, uniform "CHEW" (.canRepeatXTimes 2) ] } ]
  , moves := [
      strike "CHOMP" 14 16,
      strike "CHEW" 5 6 2,
      { moveId := "MORE_TEETH", effect := EffectM.applyPower .self (mkStrengthPower 2) (Dec.ofNat 2) } ]
  , afterAddedToRoom := EffectM.applyPower .self
      (mkGenPower "PAPER_CUTS_POWER" .buff .counter .none false) (Dec.ofNat 2) },
  { id := "SLIMED_BERSERKER"
  , initialStateId := "VOMIT_ICHOR_MOVE"
  , nodes := [
      { id := "VOMIT_ICHOR_MOVE", followUpId := "FURIOUS_PUMMELING_MOVE" },
      { id := "FURIOUS_PUMMELING_MOVE", followUpId := "LEECHING_HUG_MOVE" },
      { id := "LEECHING_HUG_MOVE", followUpId := "SMOTHER_MOVE" },
      { id := "SMOTHER_MOVE", followUpId := "VOMIT_ICHOR_MOVE" } ]
  , moves := [
      { moveId := "VOMIT_ICHOR_MOVE", effect := EffectM.addGeneratedCardsToPlayers "SLIMED" [(.discard, .bottom, .const 10)] },
      strike "FURIOUS_PUMMELING_MOVE" 4 5 4,
      { moveId := "LEECHING_HUG_MOVE", effect := do
          for c in (← EffectM.getCombat).allies do
            if c.isPlayer then applyUnattributed c.id (mkWeakPower 3) 3
          EffectM.applyPower .self (mkStrengthPower 3) (Dec.ofNat 3) },
      strike "SMOTHER_MOVE" 30 33 ] },
  { id := "SOUL_NEXUS"
  , initialStateId := "SOUL_BURN_MOVE"
  , nodes := [
      { id := "SOUL_BURN_MOVE", followUpId := "RAND" },
      { id := "MAELSTROM_MOVE", followUpId := "RAND" },
      { id := "DRAIN_LIFE_MOVE", followUpId := "RAND" },
      { id := "RAND", dynamicBranches := [uniform "SOUL_BURN_MOVE" .cannotRepeat,
          uniform "MAELSTROM_MOVE" .cannotRepeat, uniform "DRAIN_LIFE_MOVE" .cannotRepeat] } ]
  , moves := [strike "SOUL_BURN_MOVE" 29 31, strike "MAELSTROM_MOVE" 6 7 4,
      strike "DRAIN_LIFE_MOVE" 18 19 1 (do
        applyToPlayers (mkVulnerablePower 2) 2
        applyToPlayers (mkWeakPower 2) 2)] },
  { id := "SPECTRAL_KNIGHT"
  , initialStateId := "HEX"
  , nodes := [
      { id := "HEX", followUpId := "SOUL_SLASH" },
      { id := "SOUL_SLASH", followUpId := "RAND" },
      { id := "SOUL_FLAME", followUpId := "RAND" },
      { id := "RAND", dynamicBranches := [
          uniform "SOUL_SLASH" (.canRepeatXTimes 2), uniform "SOUL_FLAME" .cannotRepeat ] } ]
  , moves := [
      { moveId := "HEX", effect := EffectM.applyPower .allAllies
          (mkGenPower "HEX_POWER" .debuff .single .none false) (Dec.ofNat 2) },
      strike "SOUL_SLASH" 15 17,
      strike "SOUL_FLAME" 3 4 3 ] },
  { id := "STABBOT"
  , initialStateId := "STAB_MOVE"
  , nodes := [{ id := "STAB_MOVE", followUpId := "STAB_MOVE" }]
  , moves := [strike "STAB_MOVE" 11 12 1 (applyToPlayers (mkFrailPower 1) 1)] },
  { id := "TEST_SUBJECT"
  , initialStateId := "BITE_MOVE", shouldDisappearFromDoom := false, preRollMoves := true
  , nodes := [
      { id := "BITE_MOVE", followUpId := "SKULL_BASH_MOVE" },
      { id := "SKULL_BASH_MOVE", followUpId := "BITE_MOVE" },
      { id := "RESPAWN_MOVE", followUpId := "REVIVE_BRANCH", mustPerformOnce := true },
      { id := "REVIVE_BRANCH", isConditionalBranch := true
      , condBranches := [(.escalationLt 2, "MULTI_CLAW_MOVE")], fallbackId := "PHASE3_LACERATE_MOVE" },
      { id := "MULTI_CLAW_MOVE", followUpId := "MULTI_CLAW_MOVE" },
      { id := "PHASE3_LACERATE_MOVE", followUpId := "BIG_POUNCE" },
      { id := "BIG_POUNCE", followUpId := "BURNING_GROWL_MOVE" },
      { id := "BURNING_GROWL_MOVE", followUpId := "PHASE3_LACERATE_MOVE" } ]
  , moves := [
      strike "BITE_MOVE" 20 22,
      strike "SKULL_BASH_MOVE" 14 16 1 (applyToPlayers (mkVulnerablePower 1) 1),
      { moveId := "RESPAWN_MOVE", effect := respawnSubject },
      { moveId := "MULTI_CLAW_MOVE", isAttackIntent := true, effect := multiClaw },
      strike "PHASE3_LACERATE_MOVE" 10 11 3, strike "BIG_POUNCE" 45 45,
      { moveId := "BURNING_GROWL_MOVE", effect := do
          EffectM.addGeneratedCardsToPlayers "BURN" [(.discard, .bottom, { threshold := 9, baseVal := 3, ascVal := 5 })]
          let gain ← EffectM.evalAscensionVal { threshold := 9, baseVal := 2, ascVal := 3 }
          EffectM.applyPower .self (mkStrengthPower 0) (if ← EffectM.isDreadMode then gain.add (Dec.ofNat 3) else gain) } ]
  , afterAddedToRoom := do
      EffectM.applyPower .self (mkGenPower "ADAPTABLE_POWER" .buff .single .none false) Dec.one
      let enrage ← EffectM.evalAscensionVal { threshold := 9, baseVal := 2, ascVal := 3 }
      EffectM.applyPower .self (mkGenPower "ENRAGE_POWER" .buff .counter .none false)
        (if ← EffectM.isDreadMode then enrage.add Dec.one else enrage) },
  { id := "THE_FORGOTTEN"
  , initialStateId := "MIASMA"
  , nodes := [{ id := "MIASMA", followUpId := "DREAD" }, { id := "DREAD", followUpId := "MIASMA" }]
  , moves := [
      { moveId := "MIASMA", effect := do
          applyToPlayers (mkDexterityPower (-2)) (-2)
          EffectM.gainBlock .self (Dec.ofNat 8) BlockProps.monsterMove
          EffectM.applyPower .self (mkDexterityPower 2) (Dec.ofNat 2) },
      { moveId := "DREAD", isAttackIntent := true, effect := do
          let base ← EffectM.evalAscensionVal { threshold := 9, baseVal := 13, ascVal := 15 }
          let dex ← EffectM.getActorPowerAmount (ModelId.mkPower "DEXTERITY_POWER")
          EffectM.dealDamage .allAllies (base.add (Dec.ofInt dex)) 1 DamageProps.monsterMove true } ]
  , afterAddedToRoom := possess "POSSESS_SPEED_POWER" },
  { id := "THE_LOST"
  , initialStateId := "DEBILITATING_SMOG"
  , nodes := [{ id := "DEBILITATING_SMOG", followUpId := "EYE_LASERS" },
              { id := "EYE_LASERS", followUpId := "DEBILITATING_SMOG" }]
  , moves := [
      { moveId := "DEBILITATING_SMOG", effect := do
          applyToPlayers (mkStrengthPower (-2)) (-2)
          EffectM.applyPower .self (mkStrengthPower 2) (Dec.ofNat 2) },
      strike "EYE_LASERS" 4 5 2 ]
  , afterAddedToRoom := possess "POSSESS_STRENGTH_POWER" },
  { id := "TORCH_HEAD_AMALGAM"
  , initialStateId := "STRONG_TACKLE_MOVE", preRollMoves := true
  , nodes := [
      { id := "STRONG_TACKLE_MOVE", followUpId := "TACKLE_2_MOVE" },
      { id := "TACKLE_2_MOVE", followUpId := "BEAM_MOVE" },
      { id := "BEAM_MOVE", followUpId := "TACKLE_3_MOVE" },
      { id := "TACKLE_3_MOVE", followUpId := "TACKLE_4_MOVE" },
      { id := "TACKLE_4_MOVE", followUpId := "BEAM_MOVE" } ]
  , moves := [
      { moveId := "STRONG_TACKLE_MOVE", isAttackIntent := true, effect := do
          let dread ← EffectM.isDreadMode
          EffectM.attackAsc .allAllies
            { threshold := 9, baseVal := if dread then 31 else 26, ascVal := if dread then 37 else 32 } 1 },
      strike "TACKLE_2_MOVE" 18 22,
      strike "BEAM_MOVE" 8 8 3,
      strike "TACKLE_3_MOVE" 14 16,
      strike "TACKLE_4_MOVE" 14 16 ]
  , afterAddedToRoom := EffectM.applyPower .self mkMinionPower Dec.one },
  { id := "TURRET_OPERATOR"
  , initialStateId := "UNLOAD_MOVE"
  , nodes := [
      { id := "UNLOAD_MOVE", followUpId := "UNLOAD_MOVE_2" },
      { id := "UNLOAD_MOVE_2", followUpId := "RELOAD_MOVE" },
      { id := "RELOAD_MOVE", followUpId := "UNLOAD_MOVE" } ]
  , moves := [
      { moveId := "UNLOAD_MOVE", effect := (EffectM.attackAsc .allAllies { threshold := 9, ascVal := 4, baseVal := 3 } 5 DamageProps.monsterMove true) },
      { moveId := "UNLOAD_MOVE_2", effect := (EffectM.attackAsc .allAllies { threshold := 9, ascVal := 4, baseVal := 3 } 5 DamageProps.monsterMove true) },
      { moveId := "RELOAD_MOVE", effect := (EffectM.applyPowerAsc .self (mkGenPower "STRENGTH_POWER" .buff .counter .none true) (AscensionVal.const 1)) } ] },
  { id := "ZAPBOT"
  , initialStateId := "ZAP"
  , nodes := [{ id := "ZAP", followUpId := "ZAP" }]
  , moves := [strike "ZAP" 14 15]
  , afterAddedToRoom := highVoltage }
]

end Sts2Model.Content
