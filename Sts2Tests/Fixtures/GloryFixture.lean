import Sts2Model

namespace Sts2Tests.Fixtures.GloryFixture

open Sts2Model.Core Sts2Model.Model Sts2Model.Command Sts2Model.Combat Sts2Model.Content

def enemy (id : CreatureId) (entry : String) (hp : Nat)
    (move : String := "") (slot : String := "") : Creature :=
  let mid := ModelId.mkMonster entry
  { id, modelId := mid, side := .enemy, currentHp := hp, maxHp := hp
  , monster := some { modelId := mid, currentMoveId := move, slotName := slot } }

def combat (enemies : List Creature) (asc : Nat := 0) (seed : UInt64 := 0)
    (multiplayer : Bool := false) (dread : Bool := false) : CombatState :=
  let model := ModelId.mkCharacter "IRONCLAD"
  let ids := if multiplayer then [1, 2] else [1]
  runMonsterRoomEntry vanillaEffectEnv
    { actIndex := 2, ascensionLevel := asc, isDread := dread, enemies, monsterAiRng := some (Rng.ofSeed seed)
    , nicheRng := some (Rng.ofSeed 13), shuffleRng := some (Rng.ofSeed 27)
    , allies := ids.map fun pid =>
        { id := 100 + pid, modelId := model, side := .player, playerId := some pid
        , currentHp := 400, maxHp := 400 }
    , players := ids.map fun pid =>
        let draw := (List.range 45).filterMap fun i => instantiateCard "STRIKE_IRONCLAD" pid (50 * pid + i)
        { playerId := pid, creatureId := 100 + pid, characterId := model,
          combatState := some { phase := .play, energy := 3, piles := { draw } } } }

def turn (cs : CombatState) : Option CombatState :=
  (execEnemyTurnHeadless vanillaEffectEnv cs).toOption.map Prod.fst

def hp (cs : CombatState) (value : Nat) : Bool :=
  (cs.findCreature 101).any (·.currentHp == value)

def power (cs : CombatState) (id : CreatureId) (entry : String) (amount : Int) : Bool :=
  (cs.findCreature id).any fun c => c.getPowerAmount (ModelId.mkPower entry) == amount

def moveIs (cs : CombatState) (id : CreatureId) (move : String) : Bool :=
  ((cs.findCreature id).bind (·.monster)).any (·.currentMoveId == move)

def piles (cs : CombatState) : Option PlayerPiles :=
  ((cs.findPlayer 1).bind (·.combatState)).map (·.piles)

def hit (cs : CombatState) (amount : Nat) (target : CreatureId := 200) : CombatState :=
  (damage cs (vanillaBehaviorRegistry cs) [target] (Dec.ofNat amount) DamageProps.nonCardUnpowered (some 101)).1

def intent (cs : CombatState) (move : String) : Bool :=
  ((cs.findCreature 200).bind (·.monster)).any (·.nextMoveId == move)

end Sts2Tests.Fixtures.GloryFixture
