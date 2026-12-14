/- Underdocks monsters. Move IDs and action order follow the corresponding native MonsterModel. -/
import Sts2Model.Content.Types

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Combat

private def attackMove (id : String) (base asc : Nat) (hits : Nat := 1)
    (afterAttack : EffectM Unit := pure ()) : MonsterMove :=
  { moveId := id, isAttackIntent := true, effect := do
      EffectM.attackAsc .allAllies { threshold := 9, baseVal := base, ascVal := asc } hits
      afterAttack }

/-- Monster move callbacks receive player creatures, while attacks hit all opponents. -/
private def applyToPlayers (power : PowerInstance) (amount : Nat) : EffectM Unit := do
  for creature in (← EffectM.getCombat).allCreatures do
    if creature.isPlayer then
      EffectM.applyPower (.creature creature.id) power (Dec.ofNat amount)

private def gasBombEntry : EffectM Unit :=
  EffectM.applyPower .self (mkMinionPower 0) (Dec.ofNat 1)

private def gasBombSpawn : SpawnMonsterSpec :=
  { modelId := ModelId.mkMonster "GAS_BOMB"
  , minHpBase := 7, maxHpBase := 7, minHpAsc := 8, maxHpAsc := 8
  , initialMoveId := "EXPLODE_MOVE" }

private def killAfterExplosion : EffectM Unit := do
  let ctx ← EffectM.getCtx
  let cs ← EffectM.getCombat
  if (cs.findCreature ctx.actorCid).any Creature.isAlive then
    EffectM.setCombat (Sts2Model.Command.kill cs (ctx.behaviorReg cs) ctx.actorCid).1

private def ratId : ModelId := ModelId.mkMonster "TWO_TAILED_RAT"

private def ratSlots : List String := ["first", "second", "third", "fourth", "fifth"]

private def callForBackupId : String := "CALL_FOR_BACKUP_MOVE"

private def ratCanSummon : List MonsterBranchCond :=
  [.movesPerformedGe 2, .escalationLt 3, .freeEnemySlot ratSlots, .noTeammateNextMove callForBackupId]

private def ratRegularBranch (id : String) (cooldown : Nat := 0) : DynamicMonsterBranch :=
  { target := { stateId := id, repeatType := .cannotRepeat, cooldown }
  , conditions := ratCanSummon, weight := (1, 12), otherwiseWeight := (1, 1) }

private def ratCountRegularMove : EffectM Unit := do
  let ctx ← EffectM.getCtx
  EffectM.modifyCombat fun cs => cs.updateCreature ctx.actorCid fun creature =>
    { creature with monster := creature.monster.map fun m =>
      { m with movesPerformed := m.movesPerformed + 1 } }

private def ratCallForBackup : EffectM Unit := do
  let cs ← EffectM.getCombat
  if !cs.isInProgress || cs.isEnding then return ()
  EffectM.spawnMonstersInLastFreeSlots ratSlots 1
    { modelId := ratId, minHpBase := 17, maxHpBase := 21, minHpAsc := 18, maxHpAsc := 22
    , initialMoveId := "RAND" }
  EffectM.modifyCombat fun state =>
    let rats := state.enemies.filter fun c => c.isAlive && c.modelId == ratId
    let count := rats.foldl (fun highest c => max highest (c.monster.elim 0 (·.escalation))) 0 + 1
    { state with enemies := state.enemies.map fun c =>
        if c.isAlive && c.modelId == ratId then
          { c with monster := c.monster.map fun m => { m with escalation := count } }
        else c }

private def uniformBranch (id : String) (repeatType : MoveRepeatType) : DynamicMonsterBranch :=
  { target := { stateId := id, repeatType }, conditions := [], weight := (1, 1) }

private def stealGold : EffectM Unit := do
  let cs ← EffectM.getCombat
  if cs.isBlitz then return ()
  let actor := (← EffectM.getCtx).actorCid
  let some merc := cs.findCreature actor | EffectM.fail "missing Gremlin Merc"
  for power in merc.powers do
    if power.modelId == ModelId.mkPower "THIEVERY_POWER" then
      let state ← EffectM.getCombat
      let some target := power.targetId.bind state.findCreature | EffectM.fail "missing Thievery target"
      let some player := target.playerId.bind state.findPlayer | EffectM.fail "missing Thievery player"
      if target.isAlive && player.gold > 0 then
        let amount := min power.amount.toNat player.gold
        let stolen := power.internalData.getNatD "stolenGold" 0 + amount
        let paid := state.updatePlayer player.playerId fun p => { p with gold := p.gold - amount }
        EffectM.setCombat (paid.patchPowerData actor power.instanceId [("stolenGold", some (.nat stolen))])

private def mercAttack (id : String) (base asc hits : Nat) (after : EffectM Unit) : MonsterMove :=
  { moveId := id, isAttackIntent := true, effect := do
      EffectM.attackAsc .allAllies { threshold := 8, baseVal := base, ascVal := asc } hits
      stealGold
      after }

private def steam := mkGenPower "STEAM_ERUPTION_POWER" .buff .counter .none false

private def boostSteam : EffectM Unit := do
  EffectM.applyPower .self steam (Dec.ofNat (if ← EffectM.isDreadMode then 4 else 3))

private def setSteamPhase (active : Bool) (damage : Nat := 0) : EffectM Unit := do
  let actor := (← EffectM.getCtx).actorCid
  EffectM.modifyCombat fun cs => cs.updateCreature actor fun c =>
    { c with monster := c.monster.map fun m =>
      { m with shouldDisappearFromDoom := !active, escalation := damage } }

def underdocksMonsterDefs : List MonsterDef :=
  [ { id := "CORPSE_SLUG"
    , initialStateId := "WHIP_SLAP_MOVE", preRollMoves := true
    , nodes :=
        [{ id := "WHIP_SLAP_MOVE", followUpId := "GLOMP_MOVE" },
         { id := "GLOMP_MOVE", followUpId := "GOOP_MOVE" },
         { id := "GOOP_MOVE", followUpId := "WHIP_SLAP_MOVE" }]
    , moves :=
        [attackMove "WHIP_SLAP_MOVE" 3 3 2, attackMove "GLOMP_MOVE" 8 9,
         { moveId := "GOOP_MOVE", effect := applyToPlayers (mkFrailPower 2) 2 }]
    , afterAddedToRoom := EffectM.applyPowerAsc .self
        (mkGenPower "RAVENOUS_POWER" .buff .counter .none false)
        { threshold := 9, baseVal := 4, ascVal := 5 } }
  , { id := "FOSSIL_STALKER"
    , initialStateId := "LATCH_MOVE"
    , nodes :=
        [{ id := "LATCH_MOVE", followUpId := "RAND" },
         { id := "TACKLE_MOVE", followUpId := "RAND" },
         { id := "LASH_MOVE", followUpId := "RAND" },
         { id := "RAND", dynamicBranches :=
            [uniformBranch "LATCH_MOVE" (.canRepeatXTimes 2), uniformBranch "TACKLE_MOVE" (.canRepeatXTimes 2),
             uniformBranch "LASH_MOVE" (.canRepeatXTimes 2)] }]
    , moves :=
        [attackMove "LATCH_MOVE" 12 14,
         attackMove "TACKLE_MOVE" 9 11 (afterAttack := applyToPlayers (mkFrailPower 1) 1),
         attackMove "LASH_MOVE" 3 4 2]
    , afterAddedToRoom := EffectM.applyPower .self
        (mkGenPower "SUCK_POWER" .buff .counter .none false) (Dec.ofNat 3) }
  , { id := "GAS_BOMB"
    , initialStateId := "EXPLODE_MOVE"
    , nodes := [{ id := "EXPLODE_MOVE", followUpId := "EXPLODE_MOVE" }]
    , moves := [attackMove "EXPLODE_MOVE" 8 9 (afterAttack := killAfterExplosion)]
    , afterAddedToRoom := gasBombEntry }
  , { id := "GREMLIN_MERC"
    , initialStateId := "GIMME_MOVE"
    , nodes :=
        [{ id := "GIMME_MOVE", followUpId := "DOUBLE_SMASH_MOVE" },
         { id := "DOUBLE_SMASH_MOVE", followUpId := "HEHE_MOVE" },
         { id := "HEHE_MOVE", followUpId := "GIMME_MOVE" }]
    , moves :=
        [mercAttack "GIMME_MOVE" 7 8 2 (pure ()),
         mercAttack "DOUBLE_SMASH_MOVE" 6 7 2 (applyToPlayers (mkWeakPower 2) 2),
         mercAttack "HEHE_MOVE" 8 9 1 (EffectM.applyPower .self (mkStrengthPower 2) (Dec.ofNat 2))]
    , afterAddedToRoom := do
        EffectM.applyPower .self (mkGenPower "SURPRISE_POWER" .buff .single .none false) Dec.one
        let theft := mkGenPower "THIEVERY_POWER" .buff .counter .instanced false
        for p in (← EffectM.getCombat).players do
          EffectM.applyPower .self { theft with targetId := some p.creatureId } (Dec.ofNat 20) }
  , { id := "HAUNTED_SHIP"
    , initialStateId := "HAUNT_MOVE"
    , nodes :=
        [{ id := "HAUNT_MOVE", followUpId := "SWIPE_MOVE" },
         { id := "SWIPE_MOVE", followUpId := "STOMP_MOVE" },
         { id := "STOMP_MOVE", followUpId := "SWIPE_MOVE" }]
    , moves :=
        [{ moveId := "HAUNT_MOVE", effect := do
            applyToPlayers (mkWeakPower 3) 3
            EffectM.addGeneratedCardsToPlayers "DAZED" [(.discard, .bottom, .const 5)] },
         attackMove "SWIPE_MOVE" 13 14, attackMove "STOMP_MOVE" 4 5 3] }
  , { id := "LAGAVULIN_MATRIARCH"
    , initialStateId := "SLEEP_MOVE"
    , nodes :=
        [{ id := "SLEEP_MOVE", followUpId := "SLEEP_BRANCH" },
         { id := "SLEEP_BRANCH", isConditionalBranch := true
         , condBranches := [(.hasPower "ASLEEP_POWER", "SLEEP_MOVE")], fallbackId := "SLASH_MOVE" },
         { id := "SLASH_MOVE", followUpId := "DISEMBOWEL_MOVE" },
         { id := "DISEMBOWEL_MOVE", followUpId := "SLASH2_MOVE" },
         { id := "SLASH2_MOVE", followUpId := "SOUL_SIPHON_MOVE" },
         { id := "SOUL_SIPHON_MOVE", followUpId := "SLASH_MOVE" }]
    , moves :=
        [{ moveId := "SLEEP_MOVE" }, attackMove "SLASH_MOVE" 19 21, attackMove "DISEMBOWEL_MOVE" 9 10 2,
         { moveId := "SLASH2_MOVE", isAttackIntent := true, effect := do
             let bonus : Int := if ← EffectM.isDreadMode then 2 else 0
             let val : AscensionVal := { threshold := 9, baseVal := 12 + bonus, ascVal := 14 + bonus }
             EffectM.attackAsc .allAllies val
             EffectM.gainBlockAsc .self { val with threshold := 8 } },
         { moveId := "SOUL_SIPHON_MOVE", effect := do
             let amount := Dec.ofInt (if ← EffectM.isDreadMode then -3 else -2)
             for stat in [mkStrengthPower 0, mkDexterityPower 0] do
               for c in (← EffectM.getCombat).allCreatures do
                 if c.isPlayer then EffectM.applyPower (.creature c.id) stat amount
             EffectM.applyPower .self (mkStrengthPower 2) (Dec.ofNat 2) }]
    , afterAddedToRoom := do
        EffectM.applyPower .self (mkPlatingPower 12) (Dec.ofNat 12)
        EffectM.applyPower .self (mkGenPower "ASLEEP_POWER" .buff .counter .none false) (Dec.ofNat 3) }
  , { id := "LIVING_FOG"
    , initialStateId := "ADVANCED_GAS_MOVE"
    , nodes :=
        [{ id := "ADVANCED_GAS_MOVE", followUpId := "BLOAT_MOVE" },
         { id := "BLOAT_MOVE", followUpId := "SUPER_GAS_BLAST_MOVE" },
         { id := "SUPER_GAS_BLAST_MOVE", followUpId := "BLOAT_MOVE" }]
    , moves :=
        [attackMove "ADVANCED_GAS_MOVE" 8 9 (afterAttack :=
          applyToPlayers (mkGenPower "SMOGGY_POWER" .debuff .single .none false) 1),
         { moveId := "BLOAT_MOVE", isAttackIntent := true, effect := do
             EffectM.spawnMonstersInLastFreeSlots ["bomb1", "bomb2", "bomb3", "bomb4", "bomb5", "livingFog"]
               1 gasBombSpawn gasBombEntry (fromEnd := false)
             EffectM.attackAsc .allAllies { threshold := 9, baseVal := 5, ascVal := 6 } },
         attackMove "SUPER_GAS_BLAST_MOVE" 8 9] }
  , { id := "PHANTASMAL_GARDENER"
    , initialStateId := "INIT_MOVE"
    , nodes :=
        [{ id := "INIT_MOVE", isConditionalBranch := true
         , slotBranches := [("first", "FLAIL_MOVE"), ("second", "BITE_MOVE"),
                            ("third", "LASH_MOVE"), ("fourth", "ENLARGE_MOVE")]
         , fallbackId := "INVALID_SLOT" },
         { id := "INVALID_SLOT" },
         { id := "BITE_MOVE", followUpId := "LASH_MOVE" },
         { id := "LASH_MOVE", followUpId := "FLAIL_MOVE" },
         { id := "FLAIL_MOVE", followUpId := "ENLARGE_MOVE" },
         { id := "ENLARGE_MOVE", followUpId := "BITE_MOVE" }]
    , moves :=
        [attackMove "BITE_MOVE" 5 5, attackMove "LASH_MOVE" 7 7, attackMove "FLAIL_MOVE" 1 1 3,
         { moveId := "ENLARGE_MOVE", effect := EffectM.applyPowerAsc .self (mkStrengthPower 2)
             { threshold := 9, baseVal := 2, ascVal := 3 } },
         { moveId := "INVALID_SLOT", effect := EffectM.fail "invalid Phantasmal Gardener slot" }]
    , afterAddedToRoom := EffectM.applyPowerAsc .self
        (mkGenPower "SKITTISH_POWER" .buff .counter .none false)
        { threshold := 8, baseVal := 6, ascVal := 7 } }
  , { id := "PUNCH_CONSTRUCT"
    , initialStateId := "READY_MOVE"
    , nodes :=
        [{ id := "READY_MOVE", followUpId := "FAST_PUNCH_MOVE" },
         { id := "FAST_PUNCH_MOVE", followUpId := "STRONG_PUNCH_MOVE" },
         { id := "STRONG_PUNCH_MOVE", followUpId := "READY_MOVE" }]
    , moves :=
        [{ moveId := "READY_MOVE", effect := EffectM.gainBlock .self (Dec.ofNat 10) BlockProps.monsterMove },
         attackMove "FAST_PUNCH_MOVE" 5 6 2 (applyToPlayers (mkFrailPower 1) 1),
         attackMove "STRONG_PUNCH_MOVE" 14 16]
    , afterAddedToRoom := EffectM.applyPower .self (mkArtifactPower 1) (Dec.ofNat 1) }
  , { id := "SEWER_CLAM"
    , initialStateId := "JET_MOVE"
    , nodes :=
        [{ id := "JET_MOVE", followUpId := "PRESSURIZE_MOVE" },
         { id := "PRESSURIZE_MOVE", followUpId := "JET_MOVE" }]
    , moves :=
        [attackMove "JET_MOVE" 10 11,
         { moveId := "PRESSURIZE_MOVE", effect := EffectM.applyPower .self (mkStrengthPower 4) (Dec.ofNat 4) }]
    , afterAddedToRoom := EffectM.applyPowerAsc .self (mkPlatingPower 8)
        { threshold := 8, baseVal := 8, ascVal := 9 } }
  , { id := "SKULKING_COLONY"
    , initialStateId := "ZOOM_MOVE"
    , nodes :=
        [{ id := "ZOOM_MOVE", followUpId := "ZOOM_MOVE_2" },
         { id := "ZOOM_MOVE_2", followUpId := "INERTIA_MOVE" },
         { id := "INERTIA_MOVE", followUpId := "PIERCING_STABS_MOVE" },
         { id := "PIERCING_STABS_MOVE", followUpId := "ZOOM_MOVE" }]
    , moves :=
        [attackMove "ZOOM_MOVE" 14 16, attackMove "ZOOM_MOVE_2" 14 16,
         attackMove "INERTIA_MOVE" 9 11 (afterAttack := EffectM.applyPowerAsc .self (mkStrengthPower 2)
           { threshold := 9, baseVal := 2, ascVal := 4 }),
         attackMove "PIERCING_STABS_MOVE" 7 8 2]
    , afterAddedToRoom := do
        EffectM.applyPower .self (mkGenPower "HARDENED_SHELL_POWER" .buff .counter .none false)
          (Dec.ofNat 20) }
  , { id := "SLUDGE_SPINNER"
    , initialStateId := "OIL_SPRAY_MOVE"
    , nodes :=
        [{ id := "OIL_SPRAY_MOVE", followUpId := "RAND" },
         { id := "SLAM_MOVE", followUpId := "RAND" },
         { id := "RAGE_MOVE", followUpId := "RAND" },
         { id := "RAND", dynamicBranches :=
            [uniformBranch "OIL_SPRAY_MOVE" .cannotRepeat, uniformBranch "SLAM_MOVE" .cannotRepeat,
             uniformBranch "RAGE_MOVE" .cannotRepeat] }]
    , moves :=
        [attackMove "OIL_SPRAY_MOVE" 8 9 (afterAttack := applyToPlayers (mkWeakPower 1) 1),
         attackMove "SLAM_MOVE" 11 12,
         attackMove "RAGE_MOVE" 6 7 (afterAttack := EffectM.applyPower .self (mkStrengthPower 3) (Dec.ofNat 3))] }
  , { id := "SNEAKY_GREMLIN"
    , initialStateId := "SPAWNED_MOVE"
    , nodes :=
        [{ id := "SPAWNED_MOVE", followUpId := "TACKLE_MOVE" },
         { id := "TACKLE_MOVE", followUpId := "TACKLE_MOVE" }]
    , moves :=
        [{ moveId := "SPAWNED_MOVE" }, attackMove "TACKLE_MOVE" 9 10] }
  , { id := "SOUL_FYSH"
    , initialStateId := "BECKON_MOVE"
    , nodes :=
        [{ id := "BECKON_MOVE", followUpId := "DE_GAS_MOVE" },
         { id := "DE_GAS_MOVE", followUpId := "GAZE_MOVE" },
         { id := "GAZE_MOVE", followUpId := "FADE_MOVE" },
         { id := "FADE_MOVE", followUpId := "SCREAM_MOVE" },
         { id := "SCREAM_MOVE", followUpId := "BECKON_MOVE" }]
    , moves :=
        [{ moveId := "BECKON_MOVE", requiresShuffleRng := true, effect := do
             let hand := if ← EffectM.isDreadMode then 1 else 0
             EffectM.addGeneratedCardsToPlayers "BECKON"
               [(.draw, .random, .const 1), (.hand, .bottom, .const hand), (.discard, .bottom, .const 1)] },
         attackMove "DE_GAS_MOVE" 16 18,
         attackMove "GAZE_MOVE" 7 8 (afterAttack :=
           EffectM.addGeneratedCardsToPlayers "BECKON" [(.discard, .bottom, .const 1)]),
         { moveId := "FADE_MOVE", effect := EffectM.applyPower .self (mkIntangiblePower 2) (Dec.ofNat 2) },
         attackMove "SCREAM_MOVE" 13 15 (afterAttack := applyToPlayers (mkVulnerablePower 3) 3)] }
  , { id := "TERROR_EEL"
    , initialStateId := "CRASH_MOVE"
    , nodes :=
        [{ id := "CRASH_MOVE", followUpId := "THRASH_MOVE" },
         { id := "THRASH_MOVE", followUpId := "CRASH_MOVE" },
         { id := "STUN_MOVE", followUpId := "TERROR_MOVE" },
         { id := "TERROR_MOVE", followUpId := "CRASH_MOVE" }]
    , moves :=
        [attackMove "CRASH_MOVE" 16 18,
         attackMove "THRASH_MOVE" 3 4 3 (EffectM.applyPower .self
           (mkGenPower "VIGOR_POWER" .buff .counter .none false) (Dec.ofNat 6)),
         { moveId := "STUN_MOVE" },
         { moveId := "TERROR_MOVE", effect := applyToPlayers (mkVulnerablePower 99) 99 }]
    , afterAddedToRoom := do
        let cs ← EffectM.getCombat
        let base := Dec.ofNat (if cs.ascensionLevel ≥ 8 then 75 else 70)
        EffectM.applyPower .self (mkGenPower "SHRIEK_POWER" .debuff .counter .none true) base }
  , { id := "TOADPOLE"
    , initialStateId := "WHIRL_MOVE"
    , nodes :=
        [{ id := "WHIRL_MOVE", followUpId := "SPIKEN_MOVE" },
         { id := "SPIKEN_MOVE", followUpId := "SPIKE_SPIT_MOVE" },
         { id := "SPIKE_SPIT_MOVE", followUpId := "WHIRL_MOVE" }]
    , moves :=
        [attackMove "WHIRL_MOVE" 7 8,
         { moveId := "SPIKEN_MOVE", effect := EffectM.applyPower .self (mkThornsPower 2) (Dec.ofInt 2) },
         { moveId := "SPIKE_SPIT_MOVE", isAttackIntent := true, effect := do
             EffectM.applyPower .self (mkThornsPower 2) (Dec.ofInt (-2))
             EffectM.attackAsc .allAllies { threshold := 9, baseVal := 3, ascVal := 4 } 3 }] }
  , { id := "TWO_TAILED_RAT"
    , initialStateId := "RAND"
    , nodes :=
        [{ id := "SCRATCH_MOVE", followUpId := "RAND" },
         { id := "DISEASE_BITE_MOVE", followUpId := "RAND" },
         { id := "SCREECH_MOVE", followUpId := "RAND" },
         { id := callForBackupId, followUpId := "RAND" },
         { id := "RAND", dynamicBranches :=
            [ratRegularBranch "SCRATCH_MOVE", ratRegularBranch "DISEASE_BITE_MOVE",
             ratRegularBranch "SCREECH_MOVE" 3,
             { target := { stateId := callForBackupId, repeatType := .useOnlyOnce }
             , conditions := ratCanSummon, weight := (3, 4) }] }]
    , moves :=
        [{ moveId := "SCRATCH_MOVE", isAttackIntent := true, effect := do
            ratCountRegularMove
            EffectM.attackAsc .allAllies { threshold := 9, baseVal := 8, ascVal := 9 } },
         { moveId := "DISEASE_BITE_MOVE", isAttackIntent := true, effect := do
            ratCountRegularMove
            EffectM.attackAsc .allAllies { threshold := 9, baseVal := 6, ascVal := 7 } },
         { moveId := "SCREECH_MOVE", effect := do
            ratCountRegularMove
            applyToPlayers (mkFrailPower 1) 1 },
         { moveId := callForBackupId, effect := ratCallForBackup }] }
  , { id := "WATERFALL_GIANT"
    , initialStateId := "PRESSURIZE_MOVE"
    , nodes :=
        [{ id := "PRESSURIZE_MOVE", followUpId := "STOMP_MOVE" },
         { id := "STOMP_MOVE", followUpId := "RAM_MOVE" },
         { id := "RAM_MOVE", followUpId := "SIPHON_MOVE" },
         { id := "SIPHON_MOVE", followUpId := "PRESSURE_GUN_MOVE" },
         { id := "PRESSURE_GUN_MOVE", followUpId := "PRESSURE_UP_MOVE" },
         { id := "PRESSURE_UP_MOVE", followUpId := "STOMP_MOVE" },
         { id := "ABOUT_TO_BLOW_MOVE", followUpId := "EXPLODE_MOVE", mustPerformOnce := true },
         { id := "EXPLODE_MOVE", followUpId := "EXPLODE_MOVE" }]
    , moves :=
        [{ moveId := "PRESSURIZE_MOVE", effect := do
             EffectM.applyPowerAsc .self steam { threshold := 9, baseVal := 15, ascVal := 20 }
             setSteamPhase true },
         attackMove "STOMP_MOVE" 15 16 (afterAttack := do
           applyToPlayers (mkWeakPower 1) 1
           boostSteam),
         attackMove "RAM_MOVE" 10 11 (afterAttack := boostSteam),
         { moveId := "SIPHON_MOVE", effect := do
             let cs ← EffectM.getCombat
             EffectM.heal .self (Dec.ofNat ((if cs.ascensionLevel ≥ 8 then 15 else 10) * cs.players.length))
             boostSteam },
         { moveId := "PRESSURE_GUN_MOVE", isAttackIntent := true, effect := do
             let bonus := Int.ofNat (5 * (← EffectM.getActorEscalation))
             EffectM.attackAsc .allAllies { threshold := 9, baseVal := 20 + bonus, ascVal := 23 + bonus }
             EffectM.incrementActorEscalation
             boostSteam },
         attackMove "PRESSURE_UP_MOVE" 13 14 (afterAttack := boostSteam),
         { moveId := "ABOUT_TO_BLOW_MOVE", effect := do
             let amount ← EffectM.getActorPowerAmount steam.modelId
             if amount ≤ 0 then EffectM.fail "missing Steam Eruption"
             EffectM.removePower .self steam.modelId
             setSteamPhase false amount.toNat },
         { moveId := "EXPLODE_MOVE", isAttackIntent := true, effect := do
             let amount ← EffectM.getActorEscalation
             if amount == 0 then EffectM.fail "missing stored Steam Eruption damage"
             EffectM.attack .allAllies (Dec.ofNat amount)
             killAfterExplosion }] } ]

end Sts2Model.Content
