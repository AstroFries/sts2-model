/-
  Unified Generic monster definitions (12 monsters).
-/
import Sts2Model.Content.Types

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Combat

def coopGuardianDef : MonsterDef :=
  { id := "COOP_GUARDIAN"
  , initialStateId := "SLAM"
  , nodes := [
      { id := "SLAM", followUpId := "FORTIFY" },
      { id := "FORTIFY", followUpId := "SLAM" } ]
  , moves := [
      { moveId := "SLAM", effect := EffectM.dealDamage .allAllies (Dec.ofNat 7) 1 DamageProps.monsterMove false },
      { moveId := "FORTIFY", effect := (do
        EffectM.gainBlock .self (Dec.ofNat 8) BlockProps.monsterMove
        EffectM.applyPower .self (mkStrengthPower 1) (Dec.ofNat 1)) } ] }

def cultistDef : MonsterDef :=
  { id := "CULTIST"
  , initialStateId := "INCANT"
  , nodes := [
      { id := "INCANT", followUpId := "DARK_STRIKE", mustPerformOnce := true },
      { id := "DARK_STRIKE", followUpId := "DARK_STRIKE" } ]
  , moves := [
      { moveId := "INCANT", effect := EffectM.applyPower .self (mkStrengthPower 1) (Dec.ofNat 3) },
      { moveId := "DARK_STRIKE", effect := EffectM.dealDamage .firstLivingPlayer (Dec.ofNat 6) 1 DamageProps.monsterMove false } ] }

def coopGuardianBlueprint : MonsterBlueprint := coopGuardianDef.toBlueprint
def cultistBlueprint : MonsterBlueprint := cultistDef.toBlueprint

private def battleFriendDef (id : String) : MonsterDef :=
  { id
  , initialStateId := "NOTHING_MOVE"
  , nodes := [
      { id := "NOTHING_MOVE", followUpId := "NOTHING_MOVE" } ]
  , moves := [
      { moveId := "NOTHING_MOVE", effect := pure () } ]
  , afterAddedToRoom :=
      EffectM.applyPower .self (mkGenPower "BATTLEWORN_DUMMY_TIME_LIMIT_POWER" .buff .counter .none false) (Dec.ofNat 3) }

def genericMonsterDefs : List MonsterDef := [
  battleFriendDef "BATTLE_FRIEND_V1",
  battleFriendDef "BATTLE_FRIEND_V2",
  battleFriendDef "BATTLE_FRIEND_V3",
  { id := "BIG_DUMMY"
  , initialStateId := "NOTHING"
  , nodes := [
      { id := "NOTHING", followUpId := "NOTHING" } ]
  , moves := [
      { moveId := "NOTHING", effect := (pure ()) } ] },
  coopGuardianDef,
  cultistDef,
  -- `FakeMerchantMonster.cs:21–111`: 165 / A8 175 HP; starts at `SWIPE_MOVE`, alternates via
  -- `RAND_MOVE` (Enrage has 3-turn cooldown) and `RAND_ATTACK_MOVE` (after `THROW_RELIC_MOVE`).
  { id := "FAKE_MERCHANT_MONSTER"
  , initialStateId := "SWIPE_MOVE"
  , nodes := [
      { id := "SWIPE_MOVE", followUpId := "RAND_MOVE" },
      { id := "SPEW_COINS_MOVE", followUpId := "RAND_MOVE" },
      { id := "THROW_RELIC_MOVE", followUpId := "RAND_ATTACK_MOVE" },
      { id := "ENRAGE_MOVE", followUpId := "RAND_MOVE" },
      { id := "RAND_MOVE", dynamicBranches := [
          { target := { stateId := "SWIPE_MOVE", repeatType := .cannotRepeat }, conditions := [], weight := (1, 1) },
          { target := { stateId := "SPEW_COINS_MOVE", repeatType := .cannotRepeat }, conditions := [], weight := (1, 1) },
          { target := { stateId := "THROW_RELIC_MOVE", repeatType := .cannotRepeat }, conditions := [], weight := (1, 1) },
          { target := { stateId := "ENRAGE_MOVE", repeatType := .cannotRepeat, cooldown := 3 }, conditions := [], weight := (1, 1) } ] },
      { id := "RAND_ATTACK_MOVE", dynamicBranches := [
          { target := { stateId := "SWIPE_MOVE", repeatType := .cannotRepeat }, conditions := [], weight := (1, 1) },
          { target := { stateId := "SPEW_COINS_MOVE", repeatType := .cannotRepeat }, conditions := [], weight := (1, 1) },
          { target := { stateId := "THROW_RELIC_MOVE", repeatType := .cannotRepeat }, conditions := [], weight := (1, 1) } ] } ]
  , moves := [
      { moveId := "SWIPE_MOVE", isAttackIntent := true
      , effect := EffectM.attackAsc .allAllies { threshold := 9, baseVal := 13, ascVal := 15 } 1 },
      { moveId := "SPEW_COINS_MOVE", isAttackIntent := true
      , effect := EffectM.attackAsc .allAllies (AscensionVal.const 2) 8 },
      { moveId := "THROW_RELIC_MOVE", isAttackIntent := true
      , effect := do
          EffectM.attackAsc .allAllies { threshold := 9, baseVal := 9, ascVal := 10 } 1
          EffectM.applyPower .allAllies (mkFrailPower 1) (Dec.ofNat 1) },
      { moveId := "ENRAGE_MOVE"
      , effect := EffectM.applyPower .self (mkStrengthPower 2) (Dec.ofNat 2) } ] },
  { id := "MULTI_ATTACK_MOVE_MONSTER"
  , initialStateId := "POKE"
  , nodes := [
      { id := "POKE", followUpId := "POKE" } ]
  , moves := [
      { moveId := "POKE", effect := (EffectM.attackAsc .allAllies (AscensionVal.const 1) 5 DamageProps.monsterMove true) } ] },
  -- `MysteriousKnight.cs:8–16` (subclass of `FlailKnight.cs:18–83`): +6 Strength and +6 Plating on entry.
  { id := "MYSTERIOUS_KNIGHT"
  , initialStateId := "RAM_MOVE"
  , nodes := [
      { id := "WAR_CHANT", followUpId := "RAND" },
      { id := "FLAIL_MOVE", followUpId := "RAND" },
      { id := "RAM_MOVE", followUpId := "RAND" },
      { id := "RAND", dynamicBranches := [
          { target := { stateId := "WAR_CHANT", repeatType := .cannotRepeat }, conditions := [], weight := (1, 1) },
          { target := { stateId := "FLAIL_MOVE", repeatType := .canRepeatXTimes 2 }, conditions := [], weight := (1, 1) },
          { target := { stateId := "RAM_MOVE", repeatType := .canRepeatXTimes 2 }, conditions := [], weight := (1, 1) } ] } ]
  , moves := [
      { moveId := "WAR_CHANT", effect := EffectM.applyPower .self (mkStrengthPower 3) (Dec.ofNat 3) },
      { moveId := "FLAIL_MOVE", isAttackIntent := true
      , effect := EffectM.attackAsc .allAllies { threshold := 9, baseVal := 9, ascVal := 10 } 2 },
      { moveId := "RAM_MOVE", isAttackIntent := true
      , effect := EffectM.attackAsc .allAllies { threshold := 9, baseVal := 15, ascVal := 17 } 1 } ]
  , afterAddedToRoom := do
      EffectM.applyPower .self (mkStrengthPower 6) (Dec.ofNat 6)
      EffectM.applyPower .self (mkPlatingPower 6) (Dec.ofNat 6) },
  { id := "ONE_HP_MONSTER"
  , initialStateId := "NOTHING"
  , nodes := [
      { id := "NOTHING", followUpId := "NOTHING" } ]
  , moves := [
      { moveId := "NOTHING", effect := (pure ()) } ] },
  { id := "SINGLE_ATTACK_MOVE_MONSTER"
  , initialStateId := "POKE"
  , nodes := [
      { id := "POKE", followUpId := "POKE" } ]
  , moves := [
      { moveId := "POKE", effect := (EffectM.attackAsc .allAllies (AscensionVal.const 1) 1 DamageProps.monsterMove true) } ] },
  { id := "TEN_HP_MONSTER"
  , initialStateId := "NOTHING"
  , nodes := [
      { id := "NOTHING", followUpId := "NOTHING" } ]
  , moves := [
      { moveId := "NOTHING", effect := (pure ()) } ] }
]

end Sts2Model.Content
