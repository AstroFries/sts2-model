import Sts2Model

namespace Sts2Tests.EventRelicWave4B7CombatTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Combat Sts2Model.Multiplayer
open Sts2Model.Run Sts2Model.Replay Sts2Model.Content

private def fight (items : List String) (size : Nat := 12) (innate : Bool := false) : Except String Expedition := do
  let deck ← (List.range size).mapM fun i => do
    let some card := instantiateCard "STRIKE_IRONCLAD" 1 (i + 1) | throw "missing Strike"
    return if innate then card.addKeyword .innate else card
  let p : Player :=
    { playerId := 1, creatureId := 101, characterId := ironcladCharacterId, deck
      relics := items.map fun id => { modelId := ModelId.mkRelic id, rarity := .ancient } }
  let room : Expedition :=
    { currentHp := 80, maxHp := 80, actCount := 3, phase := .room
      nav := { actMap := {}, currentCoord := ⟨3, 2⟩
               runState := { runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43
                             currentActIndex := 2, currentRoom := .monster, players := [p] } } }
  room.step vanillaEffectEnv (.startEncounter
    { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩
      enemies := [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 80, maxHp := 80 }] })

private def state (s : Expedition) : Except String PlayerCombatState := do
  let some p := s.combat.bind (·.findPlayer 1) | throw "missing combat player"
  p.combatState.elim (.error "missing combat state") .ok

private def strength (s : Expedition) : Option Int :=
  (s.combat.bind (·.findCreature 101)).map (·.getPowerAmount (ModelId.mkPower "STRENGTH_POWER"))

private def answer (s : Expedition) (id : Nat) (result : ChoiceResult) :=
  s.step vanillaEffectEnv (.combatInput (.answerCardChoice 1 id result))

private def nextTurn (s : Expedition) := s.step vanillaEffectEnv (.combatInput .endTurn)

private def mittens : Except String Bool := do
  let first ← fight ["TOASTY_MITTENS"]
  let some a := first.pendingCard | return false
  let card :: _ := (← state first).piles.hand | return false
  let done ← answer first a.choiceId (.cards [card.instanceId])
  let second ← nextTurn done
  let some b := second.pendingCard | return false
  let other :: _ := (← state second).piles.hand | return false
  let picked := ChoiceResult.cards [other.instanceId]
  let finished ← answer second b.choiceId picked
  let replay := replayStep vanillaEffectEnv { combat := done.combat, choiceSync := done.choiceSync }
    { seqIdx := 0, kind := .endRoundAndRunEnemies }
  let resumed := replayStep vanillaEffectEnv replay
    { seqIdx := 1, kind := .combat { eventType := .playerChoice, playerId := some 1
                                     choiceId := some b.choiceId, choiceResult := some picked } }
  return a.action == .exhaustHand && a.candidates.length == 5 && strength first == some 0 &&
    !(nextTurn first).isOk && !(answer first a.choiceId (.cards [])).isOk &&
    !(answer first a.choiceId (.cards [999])).isOk && !(answer first a.choiceId (.cards a.candidates)).isOk &&
    strength second == some 1 && b.choiceId == a.choiceId + 1 &&
    !(answer second a.choiceId picked).isOk && finished.pendingCard.isNone && strength finished == some 2 &&
    (← state finished).turnNumber == 2 && (← state finished).piles.hand.length == 4 &&
    ((← state finished).piles.exhaust.map (·.instanceId)) == [card.instanceId, other.instanceId] &&
    replay.pendingTurn.isSome && resumed.pendingTurn.isNone && resumed.actionError.isNone &&
    resumed.cardChoiceError.isNone && resumed.combat == finished.combat

private def automaticMittens : Except String Bool := do
  let one ← fight ["TOASTY_MITTENS"] 1
  let empty ← nextTurn one
  return one.pendingCard.isNone && (← state one).piles.hand.isEmpty &&
    (← state one).piles.exhaust.length == 1 && strength one == some 1 &&
    empty.pendingCard.isNone && (← state empty).piles.hand.isEmpty &&
    (← state empty).piles.exhaust.length == 1 && strength empty == some 2 &&
    empty.choiceSync.getChoiceId 1 == 2

private def paradox : Except String Bool := do
  let first ← fight ["CHOICES_PARADOX"]
  let some cs := first.combat | return false
  let some p := cs.findPlayer 1 | return false
  let some a := first.pendingCard | return false
  let .chooseOfferedCard offered false false := a.action | return false
  let pool := vanillaEffectEnv.combatCardPool .character p false .all
  let (expected, advanced) := Rng.takeRandom pool 5 (RunRngSet.fromNativeSeed 43).combatCardGeneration
  let some chosen := offered[2]? | return false
  let done ← answer first a.choiceId (.index 2)
  let second ← nextTurn done
  return (← state first).piles.hand.length == 5 && offered.all (·.hasKeyword .retain) &&
    (offered.map (·.modelId.entry)) == expected && expected.eraseDups.length == 5 &&
    cs.combatCardGenerationRng == some advanced && !(answer first a.choiceId .skipped).isOk &&
    !(answer first a.choiceId (.index 5)).isOk && !(answer first a.choiceId (.cards [chosen.instanceId])).isOk &&
    (← state done).piles.hand.length == 6 && (← state done).piles.hand.contains chosen &&
    second.pendingCard.isNone && (← state second).piles.hand.any (·.instanceId == chosen.instanceId) &&
    (second.combat.bind (·.combatCardGenerationRng)) == some advanced

private def fullAndChained : Except String Bool := do
  let full ← fight ["CHOICES_PARADOX"] 10 true
  let some a := full.pendingCard | return false
  let .chooseOfferedCard (card :: _) _ _ := a.action | return false
  let sent ← answer full a.choiceId (.index 0)
  let both ← fight ["CHOICES_PARADOX", "TOASTY_MITTENS"]
  let some b := both.pendingCard | return false
  let .chooseOfferedCard (chosen :: _) _ _ := b.action | return false
  let exhaust ← answer both b.choiceId (.index 0)
  let some c := exhaust.pendingCard | return false
  let done ← answer exhaust c.choiceId (.cards [chosen.instanceId])
  return (← state sent).piles.hand.length == 10 && (← state sent).piles.discard.contains card &&
    card.hasKeyword .retain && c.action == .exhaustHand && c.candidates.length == 6 &&
    c.choiceId == b.choiceId + 1 && strength exhaust == some 0 && strength done == some 1 &&
    done.pendingCard.isNone && (← state done).piles.exhaust.any (·.instanceId == chosen.instanceId) &&
    (done.combat.bind (·.combatCardGenerationRng)) == (both.combat.bind (·.combatCardGenerationRng))

private def energy : Except String Bool := do
  let first ← fight ["PAELS_FLESH", "PRISMATIC_GEM"]
  let second ← nextTurn first
  let third ← nextTurn second
  let fourth ← nextTurn third
  return (← state first).energy == 4 && (← state second).energy == 4 &&
    (← state third).energy == 5 && (← state fourth).energy == 5

def allEventRelicWave4B7CombatTests : List (String × Bool) :=
  [ ("toasty_mittens_recurring_choice_rejection_and_replay", mittens.toOption == some true)
  , ("toasty_mittens_automatic_singleton_and_empty_hand_strength", automaticMittens.toOption == some true)
  , ("choices_paradox_distinct_mandatory_grid_retains_without_reroll", paradox.toOption == some true)
  , ("choices_paradox_full_hand_and_ordered_mittens_resume", fullAndChained.toOption == some true)
  , ("prismatic_gem_stacks_with_paels_flesh_from_turn_three", energy.toOption == some true) ]

end Sts2Tests.EventRelicWave4B7CombatTests
