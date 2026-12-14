import Sts2Model.Content.Registry
import Sts2Model.Content.Encounters.Underdocks
import Sts2Model.Content.Encounters.Hive
import Sts2Model.Content.Encounters.Glory

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Run

/-- A standard solo A0 run after RunManager.GenerateRooms, before GenerateMap.
    All epochs, acts and bosses are already discovered. -/
structure SeededAct where
  id : String
  rooms : ActRoomSet
  deriving Repr, DecidableEq

structure SeededRun where
  stringSeed : String
  rngSet : RunRngSet
  player : Player
  startingHp : Nat
  nextInstanceId : Nat
  pools : CharacterPoolSpec
  sharedBag : RelicGrabBag
  personalBag : RelicGrabBag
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

private def drawAct (act : ActRosterSpec) (shared : List String) (rng : Rng) : SeededAct × Rng :=
  let unlock := { actUnlocks with seenEncounters := act.bossDiscoveryOrder, sharedAncientSubset := shared }
  let (rooms, rng) := generateActRooms act unlock rng
  (⟨act.actId, rooms⟩, rng)

/-- StartRunLobby.cs:544–548,877 and SeedHelper.cs:36–43. The lobby's act_selection
    stream is independent of UpFront. The two later acts have no alternatives. -/
def prepareSeededRun (seed character : String) : Except String SeededRun := do
  let text := seed.trimAscii.toString
  if text.isEmpty || !text.toList.all (·.toNat < 128) then throw "expected a nonempty ASCII seed"
  let stringSeed := text.toUpper.replace "O" "0" |>.replace "I" "1"
  let some data := lookupCharacterPoolData character.toUpper | throw s!"unknown character: {character}"
  let some (player, nextInstanceId) := data.toTemplate.mkStarterPlayer vanillaEffectEnv
    | throw s!"cannot instantiate {data.label} starter deck"
  let pools ← data.poolSpec fullUnlocks
  let seed64 := xxh64String stringSeed
  let selection := Rng.ofSeed (seed64 + xxh64String "act_selection")
  let (firstSpec, _) := selectFirstAct actUnlocks [overgrowthActSpec.actId, underdocksActSpec.actId] selection
  let streams := RunRngSet.fromNativeSeed seed64
  let bags ← data.initializeRelicBags fullUnlocks.relics streams.upfront
  let (secondShared, thirdShared, rng) := allocateSharedAncients ["DARV"] bags.upfront
  let (first, rng) := drawAct firstSpec [] rng
  let (second, rng) := drawAct hiveActSpec secondShared rng
  let (third, upfront) := drawAct gloryActSpec thirdShared rng
  return { stringSeed, rngSet := { streams with upfront }, player, startingHp := data.startingHp
           nextInstanceId, pools, sharedBag := bags.shared, personalBag := bags.personal
           first, second, third }

/-- Attach a separately supplied first map without rolling either bag or any room again. -/
def SeededRun.toExpedition (run : SeededRun) (map : ActMap) : Expedition :=
  let seeded := PlayerRngSet.fromNativeSeed run.rngSet.seed
  let streams : PlayerRunRngs :=
    { rewards := some seeded.rewards, shops := some seeded.shops, transformations := some seeded.transformations
      nonCombatGeneration := some seeded.nonCombatGeneration }
  let state : RunState :=
    { runSeed := run.rngSet.seed, rngSet := run.rngSet, players := [run.player], gold := run.player.gold }
  { nav := { runState := state, actMap := map, currentCoord := map.startPoint, grabBag := run.sharedBag
             playerRngs := [(run.player.playerId, streams)] }
    currentHp := run.startingHp, maxHp := run.startingHp, actCount := 3, nextInstanceId := run.nextInstanceId
    nativeCharacterPools := some run.pools, standardRewardPools := some run.pools.combatRewardPools
    personalRelicBag := some run.personalBag }

end Sts2Model.Content
