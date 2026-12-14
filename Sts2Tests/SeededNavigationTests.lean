import Sts2Tests.RawMapTests

namespace Sts2Tests.SeededNavigationTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Tests.RawMapTests

private def a := "05MF1ERX5VEU"
private def b := "FJCF0ZF4J1M1"
private def team := ["SILENT","FOOL","IRONCLAD"]
private def reg := vanillaRunRelicRegistry

private def walk (nav : RunNavigationState) (steps : List MapCoord) :=
  steps.foldlM (fun n dest => n.previewStep reg dest) nav

private def forkOrder : Except String Bool := do
  let run ← prepareSeededRun a .standardA10 ["FOOL"]
  let m ← run.generateMap 0
  let start ← m.nav.previewStep reg ⟨3,0⟩
  let left ← start.previewStep reg ⟨0,1⟩
  return m.act.id == "OVERGROWTH" && (← m.nav.travelable reg) == [⟨3,0⟩] &&
    (← start.travelable reg) == [⟨0,1⟩,⟨3,1⟩,⟨6,1⟩] && (← left.travelable reg) == [⟨1,2⟩,⟨0,2⟩] &&
    left.visited == [⟨3,0⟩,⟨0,1⟩] && left.runState == m.nav.runState

private def rejectSteps : Except String Bool := do
  let run ← prepareSeededRun b .dreadA10 team
  let m ← run.generateMap 0
  let n ← walk m.nav [⟨3,0⟩,⟨1,1⟩]
  let some other := n.actMap.points.find? fun p =>
    p.coord.row == 2 && !n.actMap.hasEdge n.currentCoord p.coord | throw "missing off-path node"
  return m.act.id == "UNDERDOCKS" && m.mapRng.counter == 108 &&
    (m.nav.previewStep reg ⟨1,1⟩).toOption.isNone &&
    [other.coord, ⟨1,1⟩, ⟨3,0⟩, ⟨0,3⟩, ⟨7,2⟩].all (fun c => (n.previewStep reg c).toOption.isNone)

private def crossAct : Except String Bool := do
  let r ← prepareSeededRun b .standardA10 ["REGENT","DEFECT"]
  let last ← r.generateMap 2
  let first ← r.generateMap 0
  let second ← r.generateMap 1
  let again ← r.generateMap 2
  return [first.act,second.act,last.act] == [r.first,r.second,r.third] &&
    second.act.id == "HIVE" && second.mapRng.counter == 105 && last.nav.actMap == again.nav.actMap &&
    [first,second,last].zipIdx.all (fun (m,i) =>
      m.nav.runState.currentActIndex == i && m.nav.runState.rngSet == r.rngSet &&
      m.nav.grabBag == r.sharedBag && m.nav.runState.players == r.party.map (·.player) &&
      r.party.all (fun p => (m.nav.rngsFor p.player.playerId).shops == some p.rngs.shops)) &&
    (r.generateMap 3).toOption.isNone && ({r with second := r.first}.generateMap 1).toOption.isNone

private def bosses (profile : SeededProfile) (party : List String) (double : Bool) : Except String Bool := do
  let r ← prepareSeededRun a profile party
  let m ← r.generateMap 2
  let mut n := m.nav
  for _ in [:n.actMap.mapLength+1] do
    let c :: _ ← n.travelable reg | throw "premature terminal point"
    n ← n.previewStep reg c
  unless n.currentCoord == n.actMap.bossPoint && m.act.rooms.boss.isSome do throw "missed boss"
  let choices ← n.travelable reg
  if double then
    let [second] := choices | throw "missing second boss edge"
    unless some second == n.actMap.secondBossPoint && m.act.rooms.secondBoss.isSome &&
        m.act.rooms.secondBoss != m.act.rooms.boss do throw "invalid boss pair"
    n ← n.previewStep reg second
  else
    unless choices.isEmpty && m.act.rooms.secondBoss.isNone do throw "unexpected second boss"
  return (← n.travelable reg).isEmpty && (n.previewStep reg n.actMap.bossPoint).toOption.isNone &&
    n.visited.length == n.actMap.maxRow + 1 && n.runState.isDread == (profile == .dreadA10) &&
    n.runState.totalFloors == 0 && m.act.rooms.bossEncountersVisited == 0

private def flight : Except String Bool := do
  let r ← prepareSeededRun a .standardA10 ["FOOL"]
  let n := (← r.generateMap 0).nav
  let boots := ModelId.mkRelic "WINGED_BOOTS"
  let equipped ← obtainRunRelic reg n 1 boots
  let fork ← walk equipped [⟨3,0⟩,⟨0,1⟩]
  let exhausted ← walk fork [⟨3,2⟩,⟨6,3⟩,⟨0,4⟩]
  let [owner] := exhausted.runState.players | throw "missing traveler"
  return (← fork.travelable reg) == [⟨0,2⟩,⟨1,2⟩,⟨3,2⟩,⟨6,2⟩] &&
    (fork.previewStep reg ⟨2,2⟩).toOption.isNone && owner.relics.any (fun x => x.modelId == boots && x.counter == 3) &&
    (← exhausted.travelable reg) == [⟨0,5⟩] && (exhausted.previewStep reg ⟨6,5⟩).toOption.isNone

private def withQuest (party : List String) : Except String SeededRun := do
  let r ← prepareSeededRun a .standardA10 party
  let seat :: rest := r.party | throw "missing owner"
  let some q := instantiateCard "SPOILS_MAP" seat.player.playerId r.nextInstanceId | throw "missing quest"
  let updated := { seat with player.deck := q :: seat.player.deck }
  return { r with party := updated :: rest, nextInstanceId := r.nextInstanceId + 1 }

private def hourglass (party : List String) (draws : Nat) (digest : UInt64) : Except String Bool := do
  let r ← withQuest party
  let normal ← r.generateMap 0
  let m ← r.generateMap 1
  let graph := m.nav.actMap
  let [treasure] := graph.points.filter (·.pointType == .treasure) | throw "missing unique treasure"
  let p :: _ := m.nav.runState.players | throw "missing player"
  let c :: _ := p.deck | throw "missing card"
  return normal.spoilsRng.isNone && m.spoilsRng.map (·.counter) == some draws && graphHash graph == digest &&
    treasure.coord == ⟨3,graph.mapLength - 7⟩ && graph.questsAt treasure.coord == [c.modelId] &&
    c.spoilsMapQuest == some ⟨1,600,some (3,treasure.coord.row)⟩ && m.nav.runState.rngSet == r.rngSet

private def replacePath : Except String Bool := do
  let r ← withQuest team
  let m ← r.generateMap 1
  let n ← walk m.nav [⟨3,0⟩]
  let compass ← obtainRunRelic reg n 1 (ModelId.mkRelic "GOLDEN_COMPASS")
  let spec ← standardMapSpec m.act.id 1
  let (fresh, rng) ← ({ compass with actMap := m.nav.actMap, visited := [⟨3,0⟩,⟨6,1⟩] } :
    RunNavigationState).applyGeneratedMapHooks reg spec true
  return fresh.visited == [⟨3,0⟩] && fresh.currentCoord == ⟨3,0⟩ && fresh.actMap == compass.actMap &&
    fresh.actMap.mapLength == 16 && fresh.actMap.firstTreasureCoord? == some ⟨3,7⟩ &&
    fresh.actMap.questsAt ⟨3,7⟩ == [ModelId.mkCard "SPOILS_MAP"] && rng == m.spoilsRng

private def revalidateMarks : Except String Bool := do
  let r ← prepareSeededRun b .dreadA10 team
  let m ← r.generateMap 1
  let coat := ModelId.mkRelic "FUR_COAT"
  let equipped ← obtainRunRelic reg m.nav 2 coat
  let spec ← standardMapSpec m.act.id 1
  let (repaired, _) ← ({ equipped with actMap := m.nav.actMap, markedCombats := [(2,coat,[⟨3,0⟩])] } :
    RunNavigationState).applyGeneratedMapHooks reg spec true
  let [(_,_,cs)] := repaired.markedCombats | throw "missing coat"
  return repaired.markedCombats == equipped.markedCombats && cs.length == 8 &&
    cs.all (fun c => (repaired.actMap.questsAt c).contains coat) && repaired.runState.rngSet == r.rngSet

def allSeededNavigationTests : List (String × Bool) :=
  [ ("navigation_overgrowth_ordered_fork", forkOrder)
  , ("navigation_underdocks_reject_illegal_steps", rejectSteps)
  , ("navigation_act_index_and_isolated_draws", crossAct)
  , ("navigation_glory_single_boss", bosses .soloA0 ["FOOL"] false)
  , ("navigation_glory_standard_double_boss", bosses .standardA10 (team ++ ["DEFECT"]) true)
  , ("navigation_glory_dread_double_boss", bosses .dreadA10 team true)
  , ("navigation_free_travel_charges", flight)
  , ("navigation_spoils_solo", hourglass ["FOOL"] 87 11295308135740443018)
  , ("navigation_spoils_party", hourglass team 78 17987344015048081863)
  , ("navigation_deck_then_compass_then_quest", replacePath)
  , ("navigation_repair_stale_combat_marks", revalidateMarks) ]
    |>.map fun (name, result) => (name, result.toOption == some true)

end Sts2Tests.SeededNavigationTests
