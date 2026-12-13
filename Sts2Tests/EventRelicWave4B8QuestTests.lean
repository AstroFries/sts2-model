import Sts2Model

namespace Sts2Tests.EventRelicWave4B8QuestTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def deck (s : Expedition) : Except String (List CardInstance) := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p.deck

private def takeRod (relics : List RelicInstance := []) : Except String Expedition := do
  let some strike := instantiateCard "STRIKE_IRONCLAD" 1 1 | throw "missing Strike"
  let p : Player := { playerId := 1, characterId := ironcladCharacterId, creatureId := 101,
                      deck := [strike], relics }
  let route : ActMap :=
    { startPoint := ⟨3,0⟩, bossPoint := ⟨3,7⟩
      points := (List.range 7).map fun i =>
        ⟨⟨3,i⟩, if i == 0 then .ancient else if i == 2 then .shop else .unknown, [⟨3,i+1⟩]⟩ }
  let s : Expedition :=
    { currentHp := 70, maxHp := 80, actCount := 3
      nav := { actMap := route, currentCoord := route.startPoint
               runState := { currentActIndex := 0, players := [p], runSeed := 43,
                             rngSet := RunRngSet.fromNativeSeed 43 } } }
  let offers := ["ARCANE_SCROLL", "POMANDER", "DOWSING_ROD"].map ModelId.mkRelic
  let v ← s.enterResolvedAncient "NEOW" offers
  step (← step v (.chooseAncientRelic 2)) .leaveRoom

private def visit (s : Expedition) (row : Nat) (room : RoomType) : Except String Expedition := do
  step (← step s (.enterPoint ⟨3,row⟩ room)) .leaveRoom

private def questTransform : Except String Bool := do
  let start ← takeRod [{ modelId := ModelId.mkRelic "BING_BONG", rarity := .event },
                       { modelId := ModelId.mkRelic "TOXIC_EGG", rarity := .rare }]
  let [strike, a, b] ← deck start | throw "missing cloned quest"
  let first ← step start (.enterPoint ⟨3,1⟩ .event)
  let sub ← step first (.enterSubroom .monster)
  let resumed ← step (← step sub (.restoreRewards [] true)) .leaveRewards
  let known ← visit (← step resumed .leaveRoom) 2 .shop
  let third ← visit (← visit known 3 .shop) 4 .treasure
  let done ← step third (.enterPoint ⟨3,5⟩ .event)
  let original :: added ← deck done | throw "lost starting deck"
  let quest := ModelId.mkCard "DOWSING"
  let reward := ModelId.mkCard "ABUNDANCE"
  let floor := third.nav.runState.totalFloors + 1
  return a.modelId == quest && b.modelId == quest && a.instanceId != b.instanceId &&
    (← deck first) == (← deck known) && (← deck sub) == (← deck first) &&
    ((← deck third).drop 1).map (·.internalData.getNatD InternalKey.questRoomsEntered) == [3,3] &&
    original == strike && added.map (·.instanceId) == (List.range 4).map (third.nextInstanceId + ·) &&
    added.all (fun c => c.modelId == reward && c.upgradeLevel == 1 && c.ownerId == 1) &&
    done.nextInstanceId == third.nextInstanceId + 4 && done.nav.playerRngs == third.nav.playerRngs &&
    done.nav.completedQuests == List.replicate 2 (0, floor, 1, quest) &&
    done.nav.relicCardHistory == List.replicate 2 (.cardTransformation 0 floor 1 quest reward)

private def questRoomRoll : Except String Bool := do
  let start ← takeRod
  let second ← visit (← visit (← visit start 1 .treasure) 2 .shop) 3 .event
  let third ← visit second 4 .shop
  let done ← visit third 5 .treasure
  let odds : UnknownMapPointOdds := { eliteOdds := Dec.ofScaled 2 1 }
  let roll := fun (s : Expedition) (sample : Dec) =>
    rollUnknownMapPointWithRelics vanillaRunRelicRegistry s.nav.runState.players odds [] sample
  let low := Dec.ofScaled 1 2
  let high := Dec.ofScaled 2 1
  let (fourth, after) := roll third low
  return (roll second low).1 == .monster && (roll second high).1 == .elite &&
    (step second (.enterPoint ⟨3,4⟩ .elite)).isOk &&
    !(step third (.enterPoint ⟨3,5⟩ .monster)).isOk && !(step third (.enterPoint ⟨3,5⟩ .elite)).isOk &&
    fourth == .treasure && (roll third high).1 == .event &&
    after.monsterOdds == odds.monsterOdds && after.eliteOdds == odds.eliteOdds &&
    (roll done low).1 == .monster && (step done (.enterPoint ⟨3,6⟩ .elite)).isOk

def allEventRelicWave4B8QuestTests : List (String × Bool) :=
  [ ("dowsing_top_level_unknown_visits_and_cloned_transform", questTransform.toOption == some true)
  , ("dowsing_fourth_unknown_combat_exclusion_and_expiry", questRoomRoll.toOption == some true) ]

end Sts2Tests.EventRelicWave4B8QuestTests
