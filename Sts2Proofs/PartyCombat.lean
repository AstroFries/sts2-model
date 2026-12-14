import Sts2Model.Run.PartyCombat

namespace Sts2Proofs

open Sts2Model.Core Sts2Model.Model Sts2Model.Command Sts2Model.Combat
open Sts2Model.Run Sts2Model.Multiplayer

/-- Neither player block nor unpowered block depends on the multiplayer act. -/
theorem party_block_unscaled (cs : CombatState) (c : Creature) (props : ValueProp)
    (h : c.side ≠ .enemy ∨ props.isPoweredCardOrMonsterMoveBlock = false) :
    cs.blockScale c props = Dec.one := by
  rcases h with h | h <;> simp [CombatState.blockScale, h]

/-- For three or more seats the powered enemy block and HP multipliers coincide. -/
theorem party_block_matches_hp (cs : CombatState) (c : Creature) (props : ValueProp)
    (h : c.side = .enemy) (hp : props.isPoweredCardOrMonsterMoveBlock = true)
    (hn : 2 < cs.players.length) :
    cs.blockScale c props = CombatState.enemyScale cs.players.length cs.actIndex cs.roomType := by
  simp [CombatState.blockScale, h, hp, Nat.not_le.mpr hn]

/-- A non-enemy never receives multiplayer power multipliers, even if the model
    has a special scaling override. -/
theorem party_ally_power (cs : CombatState) (c : Creature) (mid : ModelId) (amt : Dec)
    (h : c.side ≠ .enemy) : initialPowerAmount cs c mid amt = amt := by
  simp [initialPowerAmount, h]

/-- If every living player is ready, no number of downed players can delay
    the enemy side. The converse applies to every survivor. -/
theorem party_waiting_iff (cs : CombatState) :
    cs.players.any (PartyBattle.waitingFor cs) = false ↔
    ∀ p ∈ cs.players, (cs.findCreature p.creatureId).any Creature.isAlive = true →
      PartyBattle.ready cs p.playerId = true := by
  simp [PartyBattle.waitingFor, List.any_eq_false]

/-- An action resumed immediately or buffered for later always gets a new ID. -/
theorem party_resume_fresh (qs : ActionQueueSet) (old : Nat) (h : old < qs.nextActionId) :
    old < (qs.resumeAction old).2 ∧
      (qs.resumeAction old).2 < (qs.resumeAction old).1.nextActionId := by
  unfold ActionQueueSet.resumeAction
  dsimp only
  split <;> simp [h]

end Sts2Proofs
