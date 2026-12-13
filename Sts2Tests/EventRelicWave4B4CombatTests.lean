import Sts2Model

namespace Sts2Tests.EventRelicWave4B4CombatTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Command

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def pickup (id : String) (gold : Nat := 0) : Except String Expedition := do
  let start : MapCoord := ⟨3,0⟩
  let route : ActMap :=
    { startPoint := start, bossPoint := ⟨3,3⟩
      points := [⟨start, .ancient, [⟨3,1⟩]⟩, ⟨⟨3,1⟩, .monster, [⟨3,2⟩]⟩, ⟨⟨3,2⟩, .monster, []⟩] }
  let deck ← (List.range 20).mapM fun i =>
    (instantiateCard "STRIKE_SILENT" 1 (i+1)).elim (.error "missing Strike") .ok
  let p : Player := { playerId := 1, creatureId := 101, characterId := ModelId.mkCharacter "SILENT", deck }
  let initial : Expedition :=
    { currentHp := 70, maxHp := 70, actCount := 3
      nav := { actMap := route, currentCoord := start
               runState := { runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43, gold, players := [p] } } }
  let room ← step initial (.enterPoint start .event)
  step (← step room (.obtainRelic (ModelId.mkRelic id))) .leaveRoom

private def fight (s : Expedition) (hp : Nat := 6) : Except String Expedition := do
  let room ← step s (.enterPoint ⟨3, s.nav.visited.length⟩ .monster)
  let dummy : Creature :=
    { id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := hp, maxHp := hp }
  step room (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [dummy] })

private def hero (s : Expedition) : Except String PlayerCombatState := do
  let some p := s.combat.bind (·.findPlayer 1) | throw "missing player"
  p.combatState.elim (.error "missing combat state") .ok

private def strike (s : Expedition) : Except String Expedition := do
  let some card := (← hero s).piles.hand.head? | throw "empty hand"
  step s (.combatInput (.playCard card.instanceId (some 2)))

private def win (s : Expedition) : Except String Expedition := do
  step (← strike s) .leaveRewards

private def next (s : Expedition) := step s (.combatInput .endTurn)

private def tears : Except String Bool := do
  let first ← fight (← pickup "PAELS_TEARS") 36
  let second ← next first
  let mut spent := second
  for _ in [:5] do spent ← strike spent
  let third ← next spent
  let fourth ← next third
  let fresh ← fight (← win fourth)
  return (← hero first).energy == 3 && (← hero second).energy == 5 && (← hero third).energy == 3 &&
    (← hero fourth).energy == 5 && (← hero fresh).energy == 3

private def sealOfGold : Except String Bool := do
  let first ← fight (← pickup "SEAL_OF_GOLD" 8)
  let second ← next first
  let third ← next second
  let done ← win third
  let exact ← fight (← pickup "SEAL_OF_GOLD" 3)
  return (← hero first).energy == 4 && (← hero second).energy == 4 && (← hero third).energy == 3 &&
    done.nav.runState.gold == 2 && (← hero exact).energy == 4 && (← win exact).nav.runState.gold == 0

private def core : Except String Bool := do
  let first ← fight (← pickup "POLLINOUS_CORE")
  let third ← next (← next first)
  let fourth ← fight (← win third)
  let fifth ← next fourth
  return (← hero third).piles.hand.length == 5 && (← hero fourth).piles.hand.length == 7 &&
    (← hero fifth).piles.hand.length == 5

private def boot : Except String Bool := do
  let room ← fight (← pickup "THE_BOOT") 30
  let some cs := room.combat | throw "missing combat"
  let hit := fun (s : CombatState) (dealer target : CreatureId) (amount : Nat) (props : ValueProp) =>
    (damageSingleTarget s (vanillaEffectEnv.behaviorReg s) target (Dec.ofNat amount) props (some dealer) none).1
  let blocked := cs.updateCreature 2 fun c => { c with block := 6 }
  let throughBlock := hit blocked 101 2 7 DamageProps.card
  let full := hit blocked 101 2 6 DamageProps.card
  let self := hit cs 101 101 2 DamageProps.card
  let (summoned, _) := summonOsty cs (vanillaEffectEnv.behaviorReg cs) 1 (Dec.ofNat 7)
  let some pet := findOsty summoned 1 | throw "missing Osty"
  let petHit := hit summoned pet.id 2 4 DamageProps.card
  let unpowered := hit cs 101 2 2 DamageProps.cardUnpowered
  let other := hit cs 2 2 3 DamageProps.monsterMove
  return (throughBlock.findCreature 2).any (·.currentHp == 25) && (full.findCreature 2).any (·.currentHp == 30) &&
    (self.findCreature 101).any (·.currentHp == 68) && (petHit.findCreature 2).any (·.currentHp == 25) &&
    (unpowered.findCreature 2).any (·.currentHp == 28) && (other.findCreature 2).any (·.currentHp == 27)

def allEventRelicWave4B4CombatTests : List (String × Bool) :=
  [ ("paels_tears_leftover_spent_and_combat_reset", tears.toOption == some true)
  , ("seal_of_gold_exact_payment_and_insufficient_funds", sealOfGold.toOption == some true)
  , ("pollinous_core_fourth_hand_across_combats", core.toOption == some true)
  , ("the_boot_post_block_owner_osty_and_exclusions", boot.toOption == some true) ]

end Sts2Tests.EventRelicWave4B4CombatTests
