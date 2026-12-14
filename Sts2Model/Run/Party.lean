import Sts2Model.Run.Expedition

namespace Sts2Model.Run

open Core Model Combat Hook Mechanics

/-- Personal room state is indexed by native seat, not by network ID. -/
structure PartySeat where
  progress : ExpeditionProgress
  rarityOdds : CardRarityOddsF32 := {}
  potionOdds : PotionRewardOdds := {}
  deriving Repr, BEq

/-- One authoritative map, deck per player, act queue and shared allocator.
    Only the current act's cursors are mutable. -/
structure PartyRun where
  nav : RunNavigationState
  seats : List PartySeat
  nextInstanceId : CardInstanceId
  rooms : ActRoomSet
  actId : String
  remainingActs : List (String × ActRoomSet)
  mapSelection : Rng
  eventSelection : Rng
  previousRoom : Option RoomType := none
  encounter : Option String := none
  eventEnemies : Option (List Creature) := none
  nextActionId : Nat := 0
  nextHookId : Nat := 0
  choiceSync : Multiplayer.PlayerChoiceSynchronizer := {}
  deriving Repr, BEq

namespace PartyRun

def atSeat (run : PartyRun) (slot : Nat) : Except String Expedition := do
  let some seat := run.seats[slot]? | throw "invalid player slot"
  let rs := run.nav.runState
  let some p := rs.players[slot]? | throw "missing player at slot"
  let nav := { run.nav with
    runState := { rs with players := [p], gold := p.gold }
    rarityOdds := seat.rarityOdds, potionOdds := seat.potionOdds }
  return { toExpeditionProgress := seat.progress, nav, actCount := 3
           partyControlled := true, playerSlot := slot, companions := rs.players.eraseIdx slot, nextInstanceId := run.nextInstanceId }

/-- Commit one player's effects to the party. Shared RNG and relic bag changes
    are visible to the next slot. Never copy another player's HP or deck. -/
def updateSeat (run : PartyRun) (slot : Nat) (s : Expedition) : Except String PartyRun := do
  let some old := run.nav.runState.players[slot]? | throw "unknown player slot"
  let [p] := s.nav.runState.players | throw "expected one room effect recipient"
  unless slot < run.seats.length && p.playerId == old.playerId && s.playerSlot == slot do
    throw "room effect recipient changed"
  let players := run.nav.runState.players.set slot { p with gold := s.nav.runState.gold }
  let rs := { s.nav.runState with players, gold := if slot == 0 then s.nav.runState.gold else run.nav.runState.gold }
  let nav := { s.nav with runState := rs, rarityOdds := run.nav.rarityOdds, potionOdds := run.nav.potionOdds }
  let seat : PartySeat := ⟨s.toExpeditionProgress,s.nav.rarityOdds,s.nav.potionOdds⟩
  return { run with nav, seats := run.seats.set slot seat, nextInstanceId := s.nextInstanceId }

def allAt (run : PartyRun) (phase : ExpeditionPhase) : Bool :=
  !run.seats.isEmpty && run.seats.all (·.progress.phase == phase)

/-- MapSelectionSynchronizer.cs:89–147. Votes below are the complete ballot
    in slot order. Even a unanimous vote uses the dedicated RNG. -/
def resolveMapVote (run : PartyRun) (reg : RunRelicRegistry) (votes : List MapCoord) :
    Except String (MapCoord × PartyRun) := do
  unless run.allAt .map do throw "party is not ready to travel"
  unless votes.length == run.seats.length do throw "expected one map vote per seat"
  let choices ← run.nav.travelable reg
  unless votes.all choices.contains do throw "illegal map vote"
  let (some coord, rng) := run.mapSelection.nextItem votes | throw "empty map ballot"
  return (coord, { run with mapSelection := rng })

/-- Reconstruct each native float accumulator by repeated addition of the
    base odds. Multiplication rounds differently. Standard/Dread have no
    modifier changing the increment (UnknownMapPointOdds.cs:122–182). -/
private def accumulated (v : Dec) (pct : Nat) (base : Float32) : Float32 :=
  let increments := (v.mul (Dec.ofNat 100)).truncate.toNat / pct
  (List.range increments).foldl (fun x _ => x + base) 0

def rollUnknown (run : PartyRun) (reg : RunRelicRegistry) (point : MapPoint) :
    Except String (RoomType × PartyRun) := do
  let allShops := !point.children.isEmpty && point.children.all fun c =>
    (run.nav.actMap.getPoint c).any (·.pointType == .shop)
  let base := if run.previousRoom == some .shop || allShops then [RoomType.shop] else []
  let blocked := run.nav.unknownExclusions reg base
  let allowed := fun t => !blocked.contains t
  let u := run.nav.unknownOdds
  let some initial := ([RoomType.event] ++ UnknownMapPointOdds.trackedTypes).find? allowed
    | throw "unknown map point has no eligible room"
  let (sample, rng) := run.nav.runState.rngSet.unknownMap.nextFloat32
  let mut chosen := initial
  let mut sum : Float32 := 0
  for (kind, value) in [(RoomType.monster, accumulated u.monsterOdds 10 0.1),
      (.treasure, accumulated u.treasureOdds 2 0.02), (.shop, accumulated u.shopOdds 3 0.03)] do
    if allowed kind then
      sum := sum + value
      if sample ≤ sum then
        chosen := kind
        break
  let odds := UnknownMapPointOdds.trackedTypes.foldl (fun acc t =>
    if chosen == t then acc.setOdds t (u.getBaseOdds t)
    else if allowed t then acc.setOdds t ((u.getOdds t).add (u.getBaseOdds t)) else acc) u
  return (chosen, { run with nav.unknownOdds := odds, nav.runState.rngSet.unknownMap := rng })

private def nextEvent (run : PartyRun) (env : EffectEnv) : Except String (String × ActRoomSet) := do
  let mut rooms := run.rooms
  for _ in [:rooms.events.length] do
    let some id := rooms.nextEvent? | throw "empty event queue"
    let some spec := env.eventSpec id | throw s!"unknown event: {id}"
    let mut allowed := !run.nav.runState.visitedEventIds.contains (ModelId.mkEvent id)
    for i in [:run.seats.length] do
      let s ← run.atSeat i
      let some bag := s.personalRelicBag | throw "missing personal relic bag"
      allowed := allowed && spec.isAllowed s.eventContext s.currentHp s.maxHp bag.hasAvailableRelics &&
        spec.isAllowedWithEnv env.unlockedClasses env.isRelicTradable s.eventContext
          s.currentHp s.maxHp bag.hasAvailableRelics
    if allowed then break
    rooms := rooms.markVisited .event
  let some id := rooms.nextEvent? | throw "empty event queue"
  let rs := run.nav.runState
  let ev := ActRoomSet.modifyNextEvent rs.players rs.currentActIndex (ModelId.mkEvent id)
  return (ev.entry, rooms)

/-- RunManager.cs:952–1010,1045–1085,1298–1309. Draw the room once, then
    enter it for each owner from the same previous coordinate and floor. -/
def enter (run : PartyRun) (env : EffectEnv) (coord : MapCoord)
    (ancient : Expedition → ActRoomSet → Except String Expedition) : Except String PartyRun := do
  unless run.allAt .map && (← run.nav.travelable env.runRelic).contains coord do throw "illegal party move"
  let some pt := run.nav.actMap.getPoint coord | throw "missing room coordinate"
  let (room, start) ← match pt.pointType with
    | .unknown => run.rollUnknown env.runRelic pt
    | .ancient => pure (.event,run)
    | .shop => pure (.shop,run)
    | .monster => pure (.monster,run)
    | .elite => pure (.elite,run)
    | .treasure => pure (.treasure,run)
    | .boss => pure (.boss,run)
    | .restSite => pure (.restSite,run)
    | .unassigned => throw "unassigned map point"
  let mut cur := start
  let mut event := none
  let mut encounter := none
  if room == .event && pt.pointType != .ancient then
    let (id, rooms) ← cur.nextEvent env
    cur := { cur with rooms }
    event := some id
  if [.monster,.elite,.boss].contains room then
    let (some id, _) := cur.rooms.pullNextEncounter room | throw "missing encounter in act queue"
    encounter := some id
    if room == .boss && cur.nav.runState.isDread then
      cur := { cur with nav.runState.dominion := none }
  for slot in [:cur.seats.length] do
    let s ← cur.atSeat slot
    let before := { s with
      nav.currentCoord := run.nav.currentCoord, nav.visited := run.nav.visited
      nav.runState.totalFloors := run.nav.runState.totalFloors }
    let entered ← if pt.pointType == .ancient then ancient before cur.rooms
      else before.step env (.enterPoint coord room)
    let result ← match event with
      | some id => entered.step env (.enterEvent id)
      | none => pure entered
    cur ← cur.updateSeat slot result
  return { cur with rooms := cur.rooms.markVisited room, encounter, eventEnemies := none, previousRoom := some room }

private def eventChoice (env : EffectEnv) (s : Expedition) (slot : Nat) :
    Except String (String × String × Bool) := do
  let .event (.active id page _ vars) := s.phase | throw "no active event"
  let some spec := env.eventSpec id | throw s!"unknown event: {id}"
  let some opt := (spec.options page s.eventContext s.currentHp s.maxHp vars)[slot]?
    | throw "event option index out of range"
  if opt.isLocked then throw "event option is locked"
  return (id,page,spec.isShared)

/-- EventSynchronizer.cs:146–187. Resolve a shared page only after every
    player has voted. Each player's card selections remain their own. -/
def sharedEvent (run : PartyRun) (env : EffectEnv)
    (votes : List (Nat × Option (List CardInstanceId))) : Except String PartyRun := do
  unless votes.length == run.seats.length do throw "expected one event vote per seat"
  let mut current := none
  for ((choice,_),slot) in votes.zipIdx do
    let (id,page,shared) ← eventChoice env (← run.atSeat slot) choice
    unless shared && (current.isNone || current == some (id,page)) do throw "not a shared event page"
    current := some (id,page)
  let (some winner, next) := run.eventSelection.nextItem (votes.map Prod.fst) | throw "empty event ballot"
  let mut cur := { run with eventSelection := next }
  for ((_,selected),slot) in votes.zipIdx do
    let s ← cur.atSeat slot
    let next ← { s with eventEnemies := cur.eventEnemies, nav.runState.currentRoom := .event }.step env
      (.chooseEventOption winner selected)
    cur ← cur.updateSeat slot next
    if let some enemies := next.eventEnemies then
      let some id := next.encounter | throw "event did not supply a combat ID"
      if cur.encounter.any (· != id.entry) then throw "event combat mismatch"
      cur := { cur with encounter := some id.entry, eventEnemies := some enemies }
  return cur

/-- Only actions that resolve an existing offer may be submitted by a seat.
    Room, encounter, item and reward injection belong to the resolved API. -/
def choose (run : PartyRun) (env : EffectEnv) (slot : Nat) (action : ExpeditionAction) :
    Except String PartyRun := do
  let s ← run.atSeat slot
  match action with
  | .chooseEventOption i _ =>
    let (_,_,shared) ← eventChoice env s i
    if shared then throw "shared event requires a ballot"
  | .chooseAncientRelic .. | .chooseRelicCard .. | .chooseRelicBundle .. | .chooseRelicCards ..
  | .leaveRoom | .crystalSphereSetTool .. | .crystalSphereClick .. | .claimGold .. | .chooseCard ..
  | .rerollCardReward .. | .sacrificeCardReward .. | .claimPotion .. | .claimRelic ..
  | .claimCardRemoval .. | .discardPotion .. | .skipReward .. | .leaveRewards => pure ()
  | _ => throw "not a personal room choice"
  let updated ← run.updateSeat slot (← s.step env action)
  let updated := if updated.nav.eventOnlyAct != run.nav.eventOnlyAct then
      let (players, m) := attachSpoilsMapToActMap updated.nav.runState.players updated.nav.actMap
        updated.nav.runState.currentActIndex
      { updated with nav.runState.players := players, nav.actMap := m }
    else updated
  -- One player finishing early does not close the room for their teammates.
  if updated.allAt .map || updated.allAt .nextAct then return updated
  return { updated with nav.runState.currentRoom := run.nav.runState.currentRoom }

end PartyRun
end Sts2Model.Run
