import Sts2Model.Mechanics.Dread
import Sts2Model.Content.Registry
import Sts2Model.Content.Encounters.Underdocks
import Sts2Model.Content.Encounters.Hive
import Sts2Model.Content.Encounters.Glory
import Sts2Model.Content.Encounters.StandardMaps
import Sts2Model.Run.Party
import Sts2Model.Content.Encounters.Ancients

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Run

/-- Dread is a separate mode with mandatory ascension 10 (NDreadScreen.cs:584,632). -/
inductive SeededProfile where
  | soloA0 | standardA10 | dreadA10
  deriving Repr, DecidableEq

def SeededProfile.ascension : SeededProfile → Nat
  | .soloA0 => 0
  | .standardA10 | .dreadA10 => 10

structure SeededAct where
  id : String
  rooms : ActRoomSet
  deriving Repr, DecidableEq

structure SeededPlayer where
  player : Player
  startingHp : Nat
  rngs : PlayerRngSet
  personalBag : RelicGrabBag
  deriving Repr, DecidableEq

/-- After RunManager.GenerateRooms, before AfterActEntered or map generation.
    Party order is the native RNG slot order. All epochs, acts and bosses are discovered. -/
structure SeededRun where
  stringSeed : String
  profile : SeededProfile
  rngSet : RunRngSet
  party : List SeededPlayer
  nextInstanceId : CardInstanceId
  sharedBag : RelicGrabBag
  first : SeededAct
  second : SeededAct
  third : SeededAct
  deriving Repr, DecidableEq

private def fullUnlocks : CharacterNativeUnlocks :=
  { rewards := ⟨true, true, true, true, true, true⟩
    colorless := ⟨true, true, true, true, true⟩
    relics := ⟨true, true, true, true, true, true, true⟩ }

private def actUnlocks : ActUnlockContext :=
  { revealedEpochs := ["UNDERDOCKS_EPOCH", "NEOW_EPOCH", "OROBAS_EPOCH", "EVENT1_EPOCH",
                       "EVENT2_EPOCH", "EVENT3_EPOCH"] }

/-- RunManager.cs:808–817. Both subset sizes are drawn before generating any rooms.
    The second draw still consumes NextInt(1) when the first took the whole pool. -/
def allocateSharedAncients (shared : List String) (rng : Rng) : List String × List String × Rng :=
  let (shuffled, rng) := Rng.unstableShuffle shared rng
  let (n, rng) := rng.nextInt (shuffled.length + 1)
  let remaining := shuffled.drop n
  let (m, rng) := rng.nextInt (remaining.length + 1)
  (shuffled.take n, remaining.take m, rng)

private def drawAct (multiplayer : Bool) (act : ActRosterSpec) (shared : List String) (rng : Rng)
    (doubleBoss : Bool) : SeededAct × Rng :=
  let unlock := { actUnlocks with seenEncounters := act.bossDiscoveryOrder, sharedAncientSubset := shared }
  let (rooms, rng) := generateActRooms act unlock rng multiplayer (isDoubleBoss := doubleBoss)
  (⟨act.actId, rooms⟩, rng)

/-- StartRunLobby.cs:544–548,877 and SeedHelper.cs:36–43. The lobby's act_selection
    stream is independent of UpFront. The two later acts have no alternatives. -/
def prepareSeededRun (seed : String) (profile : SeededProfile) (characters : List String) :
    Except String SeededRun := do
  let count := characters.length
  unless 1 ≤ count && count ≤ 4 do throw "expected 1–4 characters in slot order"
  let multiplayer : Bool := count > 1
  if multiplayer && profile == .soloA0 then throw "A0 startup supports one player only"
  let text := seed.trimAscii.toString
  if text.isEmpty || !text.toList.all (·.toNat < 128) then throw "expected a nonempty ASCII seed"
  let stringSeed := text.toUpper.replace "O" "0" |>.replace "I" "1"
  let seed64 := xxh64String stringSeed
  let selection := Rng.ofSeed (seed64 + xxh64String "act_selection")
  let (firstSpec, _) := selectFirstAct actUnlocks [overgrowthActSpec.actId, underdocksActSpec.actId]
    selection multiplayer
  let streams := RunRngSet.fromNativeSeed seed64
  let (sharedBag, initial) ← initializeSharedRelicBag fullUnlocks.relics streams.upfront
  let mut upfront := initial
  let mut nextInstanceId := 1
  let mut seats : Array SeededPlayer := #[]
  for character in characters do
    let some data := lookupCharacterPoolData character.toUpper | throw s!"unknown character: {character}"
    let slot := seats.size
    let some (player, nextId) := data.toTemplate.mkStarterPlayer vanillaEffectEnv (slot + 1) (slot + 101) nextInstanceId
      | throw s!"cannot instantiate {data.label} starter deck"
    let (personalBag, next) ← data.initializePersonalRelicBag fullUnlocks.relics upfront
    seats := seats.push ({ player, startingHp := data.startingHp, personalBag
                           rngs := PlayerRngSet.fromNativeSeed seed64 slot } : SeededPlayer)
    upfront := next
    nextInstanceId := nextId
  -- RunManager.cs:592–595: after creating all starter decks, in player order.
  if profile.ascension == 10 then
    seats := seats.mapIdx fun i seat =>
      let p := seat.player
      let curse := Sts2Model.Mechanics.mkAscendersBane (nextInstanceId + i) p.playerId
      { seat with player := { p with potions := p.potions.drop 1, deck := p.deck ++ [curse] } }
    nextInstanceId := nextInstanceId + seats.size
  let (secondShared, thirdShared, rng) := allocateSharedAncients ["DARV"] upfront
  let draw := drawAct multiplayer
  let (first, rng) := draw firstSpec [] rng false
  let (second, rng) := draw hiveActSpec secondShared rng false
  let (third, rng) := draw gloryActSpec thirdShared rng (profile.ascension == 10)
  return { stringSeed, profile, rngSet := { streams with upfront := rng }, party := seats.toList
           nextInstanceId, sharedBag, first, second, third }

private def navigationRngs (seeded : PlayerRngSet) : PlayerRunRngs :=
  { rewards := some seeded.rewards, shops := some seeded.shops, transformations := some seeded.transformations
    nonCombatGeneration := some seeded.nonCombatGeneration }

/-- The existing expedition driver handles solo A0 only. Never drop additional seats
    or silently run a high-ascension profile with its solo A0 reward rules. -/
def SeededRun.toExpedition (run : SeededRun) (map : ActMap) : Except String Expedition := do
  unless run.profile == .soloA0 do throw "expedition requires standard solo A0"
  let [seat] := run.party | throw "expedition requires a single player"
  let p := seat.player
  let some data := lookupCharacterPoolData p.characterId.entry | throw s!"unknown character: {p.characterId.entry}"
  let pools ← data.poolSpec fullUnlocks
  let state : RunState :=
    { runSeed := run.rngSet.seed, rngSet := run.rngSet, players := [p], gold := p.gold }
  return { nav := { runState := state, actMap := map, currentCoord := map.startPoint, grabBag := run.sharedBag
                    playerRngs := [(p.playerId, navigationRngs seat.rngs)] }
           currentHp := seat.startingHp, maxHp := seat.startingHp, actCount := 3, nextInstanceId := run.nextInstanceId
           nativeCharacterPools := some pools, standardRewardPools := some pools.combatRewardPools
           personalRelicBag := some seat.personalBag }

/-- A map preview from the immutable post-draw snapshot. The act index selects
    a queue, without entering that act or consuming any rooms. -/
structure SeededMap where
  act : SeededAct
  nav : RunNavigationState
  mapRng : Rng
  spoilsRng : Option Rng

def SeededRun.generateMap (run : SeededRun) (index : Nat) : Except String SeededMap := do
  let some act := [run.first, run.second, run.third][index]? | throw "map act index must be 0, 1 or 2"
  let spec ← standardMapSpec act.id index
  let first :: _ := run.party | throw "map requires a party"
  let moreElites := run.profile.ascension == 10
  let raw ← StandardMap.generateRaw run.rngSet.seed index spec (run.party.length > 1) moreElites
    act.rooms.secondBoss.isSome
  let (m, mapRng) ← StandardMap.finish raw false
  let playerRngs := run.party.map fun seat => (seat.player.playerId, navigationRngs seat.rngs)
  let state : RunState :=
    { runSeed := run.rngSet.seed, rngSet := run.rngSet, players := run.party.map (·.player),
      currentActIndex := index, ascensionLevel := run.profile.ascension, isDread := run.profile == .dreadA10,
      gold := first.player.gold }
  let nav : RunNavigationState :=
    { runState := state, actMap := m, currentCoord := m.startPoint, grabBag := run.sharedBag, playerRngs }
  let (nav, spoilsRng) ← nav.applyGeneratedMapHooks vanillaRunRelicRegistry spec moreElites
  return { act, nav, mapRng, spoilsRng }

/-- EncounterModel.GetDominion overrides. Two of the native encounter IDs
    have a THE_ prefix absent from their associated dominion IDs. -/
def bossDominion (boss : String) : Except String ModelId := do
  let id ← match boss with
    | "THE_KIN_BOSS" => pure "KIN_DOMINION"
    | "THE_INSATIABLE_BOSS" => pure "INSATIABLE_DOMINION"
    | "AEONGLASS_BOSS" => pure "AEONGLASS_DOMINION"
    | "CEREMONIAL_BEAST_BOSS" => pure "CEREMONIAL_BEAST_DOMINION"
    | "KAISER_CRAB_BOSS" => pure "KAISER_CRAB_DOMINION"
    | "KNOWLEDGE_DEMON_BOSS" => pure "KNOWLEDGE_DEMON_DOMINION"
    | "LAGAVULIN_MATRIARCH_BOSS" => pure "LAGAVULIN_MATRIARCH_DOMINION"
    | "QUEEN_BOSS" => pure "QUEEN_DOMINION"
    | "SOUL_FYSH_BOSS" => pure "SOUL_FYSH_DOMINION"
    | "TEST_SUBJECT_BOSS" => pure "TEST_SUBJECT_DOMINION"
    | "VANTOM_BOSS" => pure "VANTOM_DOMINION"
    | "WATERFALL_GIANT_BOSS" => pure "WATERFALL_GIANT_DOMINION"
    | _ => throw s!"missing dominion for boss: {boss}"
  return ModelId.mkDominion id

theorem allActBosses_haveDominions :
    [overgrowthActSpec,underdocksActSpec,hiveActSpec,gloryActSpec].all (fun act =>
      act.bossEncounters.all fun e => (bossDominion e.id).toOption.isSome) = true := by decide

private def afterActEntered (run : PartyRun) : Except String PartyRun := do
  let rs := run.nav.runState
  if !rs.isDread then return run
  let some boss := run.rooms.boss | throw "act has no boss"
  let dominion ← bossDominion (run.rooms.secondBoss.getD boss)
  let cfg : Mechanics.DreadActConfig :=
    ⟨rs.currentActIndex, ModelId.mkEncounter boss, run.rooms.secondBoss.map ModelId.mkEncounter, dominion⟩
  let (state, next) := Mechanics.dreadAfterActEntered rs cfg run.nextInstanceId
  return { run with nav.runState := state, nextInstanceId := next }

/-- RunManager.EnterAct enters Neow before AfterActEntered. Later acts open
    on the map and the party must vote to enter the ancient. -/
def SeededRun.begin (run : SeededRun) : Except String PartyRun := do
  let map ← run.generateMap 0
  let seats ← run.party.mapM fun seat => do
    let id := seat.player.characterId.entry
    let some data := lookupCharacterPoolData id | throw s!"unknown character: {id}"
    let pools ← data.poolSpec fullUnlocks
    let progress : ExpeditionProgress :=
      { currentHp := seat.startingHp, maxHp := seat.startingHp, personalRelicBag := some seat.personalBag
        nativeCharacterPools := some pools, standardRewardPools := some pools.combatRewardPools }
    pure ({ progress } : PartySeat)
  let stream := fun label => Rng.ofSeed (run.rngSet.seed + xxh64String label)
  let party : PartyRun :=
    { nav := map.nav, seats, rooms := run.first.rooms, actId := run.first.id
      remainingActs := [(run.second.id,run.second.rooms),(run.third.id,run.third.rooms)]
      nextInstanceId := run.nextInstanceId, mapSelection := stream "map_point_selection"
      eventSelection := stream "event_synchronizer" }
  afterActEntered (← party.enter vanillaEffectEnv map.nav.actMap.startPoint Expedition.enterNativeAncient)

/-- Consume the already allocated next act without drawing new room queues or bags. -/
def advancePartyAct (run : PartyRun) : Except String PartyRun := do
  unless run.allAt .nextAct do throw "party has not finished the current act"
  let (id, rooms) :: rest := run.remainingActs | throw "no further acts"
  let rs := run.nav.runState
  let index := rs.currentActIndex + 1
  let spec ← standardMapSpec id index
  let elites := rs.ascensionLevel == 10
  let raw ← StandardMap.generateRaw rs.rngSet.seed index spec (rs.players.length > 1) elites rooms.secondBoss.isSome
  let (m,_) ← StandardMap.finish raw false
  let nav := { run.nav with
    actMap := m, currentCoord := m.startPoint, visited := [], markedCombats := []
    runState.currentActIndex := index, runState.currentActAncient := none, runState.currentRoom := .map
    unknownOdds := run.nav.unknownOdds.resetToBase }
  let (nav,_) ← nav.applyGeneratedMapHooks vanillaRunRelicRegistry spec elites
  let seats := run.seats.map fun seat => { seat with progress.phase := .map }
  afterActEntered { run with nav, seats, rooms, actId := id, remainingActs := rest
                             previousRoom := none, encounter := none }

def travelParty (run : PartyRun) (votes : List MapCoord) : Except String PartyRun := do
  let (coord, next) ← run.resolveMapVote vanillaRunRelicRegistry votes
  let entered ← next.enter vanillaEffectEnv coord Expedition.enterNativeAncient
  if let some id := entered.encounter then
    let some act := [overgrowthActSpec,underdocksActSpec,hiveActSpec,gloryActSpec].find? (·.actId == run.actId)
      | throw s!"unknown act: {run.actId}"
    unless act.encounters.any (fun e => e.id == id && e.roomType == entered.nav.runState.currentRoom) do
      throw s!"invalid encounter for {run.actId}: {id}"
  return entered

end Sts2Model.Content
