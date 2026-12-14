import Sts2Model

namespace Sts2Tests.PartyRoomTests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content

private def a := "05MF1ERX5VEU"
private def b := "FJCF0ZF4J1M1"
private def team := ["SILENT","FOOL","IRONCLAD","DEFECT"]
private def env := vanillaEffectEnv

private def start (seed : String) (n : Nat) (mode : SeededProfile) : Except String PartyRun := do
  (← prepareSeededRun seed mode (team.take n)).begin

private def offers (s : PartyRun) (i : Nat) : Except String (List String) := do
  let .ancient (.choosing "NEOW" xs _ _) := (← s.atSeat i).phase | throw "missing Neow"
  return xs.map ModelId.entry

private def firstVisit (mode : SeededProfile) (n : Nat) : Except String Bool := do
  let r ← prepareSeededRun a mode (team.take n)
  let s ← r.begin
  let rs := s.nav.runState
  let some boss := r.first.rooms.boss | throw "missing first boss"
  let dom ← bossDominion boss
  return s.nav.visited == [⟨3,0⟩] && s.rooms == r.first.rooms.markVisited .event &&
    rs.totalFloors == 1 && rs.rngSet == r.rngSet && s.mapSelection.counter == 0 &&
    rs.dominion == (if mode == .dreadA10 then some dom else none) &&
    s.seats.map (·.progress.currentHp) == [56,61,64,60].take n &&
    (← offers s 0) == (if n == 1 then ["LAVA_ROCK","PHIAL_HOLSTER","NEOWS_BONES"]
      else ["PRECISE_SCISSORS","KALEIDOSCOPE","LEAFY_POULTICE"]) &&
    (travelParty s (List.replicate n ⟨3,1⟩)).toOption.isNone

private def chosen : Except String PartyRun := do
  let s ← start b 2 .dreadA10
  let s ← s.choose env 1 (.chooseAncientRelic 0)
  let s ← s.choose env 1 .leaveRoom
  let s ← s.choose env 0 (.chooseAncientRelic 0)
  s.choose env 0 .leaveRoom

private def nativeTravel : Except String Bool := do
  let s ← chosen
  let [one,two] := s.seats | throw "missing seats"
  let choices ← s.nav.travelable vanillaRunRelicRegistry
  let c :: d :: _ := choices | throw "missing fork"
  let t ← travelParty s [c,d]
  return one.progress.maxHp == 70 && two.progress.maxHp == 88 &&
    (travelParty s [c]).toOption.isNone && (travelParty s [c,⟨0,8⟩]).toOption.isNone &&
    t.encounter == some "TOADPOLES_WEAK" && t.rooms == s.rooms.markVisited .monster &&
    t.nav.runState.totalFloors == 2 && t.mapSelection.counter == 1 && t.nav.visited.length == 2 &&
    (t.choose env 0 .leaveRoom).toOption.isNone

private def scroll : Except String Bool := do
  let s ← start "1" 3 .standardA10
  let first ← s.atSeat 0
  let pending ← s.choose env 2 (.chooseAncientRelic 1)
  let .relicCardChoice cards none _ := (← pending.atSeat 2).phase | throw "missing scroll choice"
  let added ← pending.choose env 2 (.chooseRelicCard (some 1))
  let some p := added.nav.runState.players[2]? | throw "missing recipient"
  let some card := cards[1]? | throw "missing chosen card"
  return cards.length == 3 && p.deck.getLast?.map (·.modelId) == some card.modelId &&
    p.deck.all (·.ownerId == p.playerId) && (← added.atSeat 0).phase == first.phase &&
    (added.nav.rngsFor 1) == (s.nav.rngsFor 1) && (added.nav.rngsFor 3) != (s.nav.rngsFor 3) &&
    (added.choose env 3 .leaveRoom).toOption.isNone

private def unknownCombat : Except String Bool := do
  let s ← chosen
  let m := linearActMap [.unknown,.shop]
  let next ← travelParty { s with nav.actMap := m } [⟨3,1⟩,⟨3,1⟩]
  return next.encounter == some "TOADPOLES_WEAK" && next.nav.runState.rngSet.unknownMap.counter == 1 &&
    next.nav.unknownOdds.shopOdds == s.nav.unknownOdds.shopOdds &&
    next.nav.unknownOdds.treasureOdds == Dec.ofScaled 4 2 && next.rooms.eventsVisited == 1

/-- Controlled event queue and geometry isolate the native event and vote streams. -/
private def eventFixture (id : String) : Except String PartyRun := do
  let s ← chosen
  let other ← start a 2 .standardA10
  let updated := { s with
    nav.actMap := linearActMap [.unknown], rooms.events := ["BRAIN_LEECH",id]
    nav.runState.rngSet.unknownMap := other.nav.runState.rngSet.unknownMap }
  travelParty updated [⟨3,1⟩,⟨3,1⟩]

private def shared : Except String Bool := do
  let s ← eventFixture "DENSE_VEGETATION"
  let x ← s.atSeat 0
  let y ← s.atSeat 1
  let t ← s.sharedEvent env [(0,none),(0,none)]
  let x' ← t.atSeat 0
  let y' ← t.atSeat 1
  return x.phase == y.phase && s.rooms.eventsVisited == 2 && s.nav.runState.rngSet.unknownMap.counter == 1 &&
    (s.choose env 0 (.chooseEventOption 0)).toOption.isNone && (s.sharedEvent env [(0,none)]).toOption.isNone &&
    x'.currentHp + 8 == x.currentHp && y'.currentHp + 8 == y.currentHp &&
    x'.nav.runState.gold == y'.nav.runState.gold && x'.nav.runState.gold > x.nav.runState.gold &&
    t.eventSelection.counter == 1 && t.nav.runState.rngSet == s.nav.runState.rngSet

private def personal : Except String Bool := do
  let s ← eventFixture "AROMA_OF_CHAOS"
  let x ← s.atSeat 0
  let y ← s.atSeat 1
  let .event (.active id _ r _) := y.phase | throw "missing event"
  let [p] := y.nav.runState.players | throw "missing owner"
  let some card := p.deck.head? | throw "empty deck"
  let t ← s.choose env 1 (.chooseEventOption 1 (some [card.instanceId]))
  return r == ActRoomSet.eventRng s.nav.runState.runSeed false 1 id && x.phase != y.phase &&
    (← t.atSeat 0).phase == x.phase && (← t.atSeat 1).phase == .event (.settled id) &&
    t.eventSelection.counter == 0 && (s.sharedEvent env [(1,none),(1,none)]).toOption.isNone

private def laterAct (s : PartyRun) : Except String PartyRun := do
  let seats := s.seats.map fun seat => { seat with progress.phase := .nextAct }
  advancePartyAct { s with seats, nav.runState.dominion := none }

private def transition (profile : SeededProfile) : Except String Bool := do
  let s ← start b 4 profile
  let second ← laterAct s
  let third ← laterAct second
  let some boss := third.rooms.secondBoss | throw "missing double boss"
  let dom ← bossDominion boss
  let dread := profile == .dreadA10
  let delta := if dread then 8 else 0
  return second.actId == "HIVE" && second.nav.visited.isEmpty && second.rooms.eventsVisited == 0 &&
    third.actId == "GLORY" && third.nav.runState.dominion == (if dread then some dom else none) &&
    third.nextInstanceId == s.nextInstanceId + delta &&
    third.nav.runState.players.all (fun p =>
      p.deck.countP (·.modelId.entry == "ASCENDERS_BANE") == (if dread then 3 else 1) &&
      p.deck.all (·.ownerId == p.playerId)) && third.nav.runState.rngSet == s.nav.runState.rngSet &&
    third.nav.grabBag == s.nav.grabBag && (laterAct third).toOption.isNone

private def removeBoss : Except String Bool := do
  let s ← laterAct (← laterAct (← start a 3 .dreadA10))
  let m := s.nav.actMap
  let some p := m.points.find? (·.children.contains m.bossPoint) | throw "missing pre-boss node"
  let first ← travelParty { s with nav.currentCoord := p.coord, nav.visited := [p.coord] }
    (List.replicate 3 m.bossPoint)
  let some last := m.secondBossPoint | throw "missing second boss"
  let ready := { first with seats := first.seats.map fun seat => { seat with progress.phase := .map } }
  let second ← travelParty ready (List.replicate 3 last)
  return s.nav.runState.dominion.isSome && first.nav.runState.dominion.isNone &&
    first.encounter == s.rooms.boss && second.encounter == s.rooms.secondBoss &&
    second.rooms.bossEncountersVisited == 2 && second.nav.runState.dominion.isNone

def allPartyRoomTests : List (String × Bool) :=
  [ ("party_neow_standard_solo", firstVisit .standardA10 1)
  , ("party_neow_dread_solo", firstVisit .dreadA10 1)
  , ("party_neow_standard_team", firstVisit .standardA10 3)
  , ("party_neow_dread_team", firstVisit .dreadA10 4)
  , ("party_votes_and_ancient_order", nativeTravel)
  , ("party_multiplayer_scroll", scroll)
  , ("party_unknown_combat_and_shop_exclusion", unknownCombat)
  , ("party_shared_event_one_ballot", shared)
  , ("party_personal_event_slot_rng", personal)
  , ("party_dread_adds_curses_and_last_dominion", transition .dreadA10)
  , ("party_standard_advances_without_dread", transition .standardA10)
  , ("party_double_boss_clears_dominion", removeBoss) ]
    |>.map fun (name,result) => (name,result.toOption == some true)

end Sts2Tests.PartyRoomTests
