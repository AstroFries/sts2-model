/-
  CombatState, PendingLossState, CombatHistoryEntry, and RunState models.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Combat/CombatState.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Combat/PendingLossState.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Runs/RunState.cs`
-/
import Sts2Model.Core.Dec
import Sts2Model.Core.Ids
import Sts2Model.Core.Enums
import Sts2Model.Core.Rng
import Sts2Model.Model.Creature
import Sts2Model.Model.Player

namespace Sts2Model.Model

open Sts2Model.Core

/-- `CombatHistoryEntry.HappenedThisTurn` also checks each player's turn number.
    Round and side alone do not distinguish extra turns. -/
structure CombatTurnStamp where
  round : Nat
  side : CombatSide
  playerTurns : List (PlayerId × Nat)
  deriving Repr, DecidableEq

/-- `HappenedLastPlayerTurn` compares only the specified owner's turn number. -/
def CombatTurnStamp.happenedLastPlayerTurn (stamp : CombatTurnStamp) (pid : PlayerId)
    (currentTurn : Nat) : Bool :=
  stamp.playerTurns.any fun (owner, turn) => owner == pid && turn + 1 == currentTurn

/-- Entries recorded in combat history (used by MelodyCmd, card counters, etc.).
    Ref: `Core.Combat.History/CombatHistory.cs` & `Entries/*.cs`. -/
inductive CombatHistoryEntry where
  | cardPlayStarted (turn : CombatTurnStamp) (play : CardPlay) (tags : List CardTag)
  | cardPlayFinished (turn : CombatTurnStamp) (play : CardPlay) (tags : List CardTag)
      (kind : CardType) (wasEthereal : Bool)
  | energySpent (turn : CombatTurnStamp) (playerId : PlayerId) (amount : Nat)
  | starsModified (turn : CombatTurnStamp) (playerId : PlayerId) (delta : Int)
  | powerReceived (turn : CombatTurnStamp) (powerId : ModelId) (targetId : CreatureId)
      (applierId : Option CreatureId) (amount : Dec)
  | creatureAttacked (turn : CombatTurnStamp) (attackerId : CreatureId)
  | damageDealt (turn : CombatTurnStamp) (dealerId : Option CreatureId) (result : DamageResult)
  | arrowShot (turn : CombatTurnStamp) (playerId : PlayerId) (slot : Nat)
  | orbChanneled (round : Nat) (side : CombatSide) (playerId : PlayerId) (kind : OrbKind)
  | cardGenerated (round : Nat) (side : CombatSide) (model : ModelId) (creator : Option PlayerId)
  | cardDrawn (turn : CombatTurnStamp) (playerId : PlayerId) (cardId : CardInstanceId)
      (fromHandDraw : Bool) (cardType : CardType := .none)
  | blockGained (turn : CombatTurnStamp) (receiverId : CreatureId) (amount : Dec)
      (props : ValueProp) (playOwner : Option PlayerId) (playId : Option Nat)
  | cardDiscarded (turn : CombatTurnStamp) (playerId : PlayerId) (cardId : CardInstanceId)
  | cardExhausted (turn : CombatTurnStamp) (owner : CreatureId) (cardId : CardInstanceId)
  deriving Repr, DecidableEq

/-- Deferred gameplay reaction emitted by `Hook.AfterPowerAmountChanged` (e.g. Shroud, Sleight of Flesh, Vicious)
    so `PowerCmd` stays strictly below `CreatureCmd` and `CardCmd` in the acyclic command DAG. -/
inductive PowerAmountReaction where
  | gainBlock (targetId : CreatureId) (amount : Dec) (props : ValueProp)
  | dealDamage (dealerId : Option CreatureId) (targetId : CreatureId) (amount : Dec) (props : ValueProp)
  | drawCards (player : PlayerId) (count : Nat)
  deriving Repr, DecidableEq

/-- Pending loss waiting to be processed at the next safe point.
    Ref: `Core.Combat/PendingLossState.cs`. -/
structure PendingLossState where
  roomId : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Readiness tracking per player for ending turn (supports multiplayer undo).
    Ref: `Core.Combat/CombatManager.cs`. -/
structure PlayerTurnReadyState where
  playerId   : PlayerId
  readyToEnd : Bool := false
  canBackOut : Bool := true
  readyForEnemyTurn : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Complete mutable combat state. Ref: `Core.Combat/CombatState.cs`. -/
structure CombatState where
  combatId         : CombatId := 1
  roundNumber      : Nat := 1
  currentSide      : CombatSide := .player
  isInProgress     : Bool := true
  isEnding         : Bool := false
  allies           : List Creature := []
  enemies          : List Creature := []
  /-- Detached living creatures, in escape order; not combat targets or hook listeners. -/
  escapedCreatures : List Creature := []
  players          : List Player := []
  modifiers        : List ModelId := []
  badges           : List ModelId := []
  runModels        : List ModelId := []
  dominion         : Option ModelId := none
  pendingLoss      : Option PendingLossState := none
  history          : Array CombatHistoryEntry := #[]
  /-- False when the state restored without the combat's previous action history. -/
  historyComplete   : Bool := true
  /-- The observed suffix starts partway through these owner turns in a restored combat. -/
  historyLoadedDuringTurns : List (PlayerId × Nat) := []
  rng              : Rng := Rng.ofSeed 0
  nextInstanceId   : Nat := 1000
  turnReady        : List PlayerTurnReadyState := []
  ascensionLevel   : Nat := 0
  isDread          : Bool := false
  isBlitz : Bool := false
  deathEffectError : Option String := none
  returnedGold : List (PlayerId × Nat) := []
  extraGoldRewards : List (PlayerId × Nat) := []
  extraCardRewards : List PlayerId := []
  extraCardRemovalRewards : List PlayerId := []
  pendingPowerReactions : List PowerAmountReaction := []
  /-- Independent run streams; legacy v1 traces may omit them. -/
  shuffleRng        : Option Rng := none
  monsterAiRng      : Option Rng := none
  combatEnergyCostsRng : Option Rng := none
  combatCardSelectionRng    : Option Rng := none
  combatOrbsRng             : Option Rng := none
  combatCardGenerationRng   : Option Rng := none
  combatPotionGenerationRng : Option Rng := none
  nicheRng                  : Option Rng := none
  totalFloors               : Nat := 0
  roomType                  : RoomType := .monster
  actIndex                  : Fin 3 := 0
  encounterSize             : Nat := 0
  encounterIsWeak           : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace CombatState

/-- MultiplayerScalingModel.cs:29–48. The act index is zero-based. -/
def multiplayerFactor (act : Fin 3) (room : RoomType) : Dec :=
  Dec.ofScaled (if act == 0 then 11 else if act == 2 && room == .boss then 13 else 12) 1

def enemyScale (count : Nat) (act : Fin 3) (room : RoomType) : Dec :=
  if count ≤ 1 then Dec.one else (Dec.ofNat count).mul (multiplayerFactor act room)

def blockScale (cs : CombatState) (target : Creature) (props : ValueProp) : Dec :=
  if target.side != .enemy || !props.isPoweredCardOrMonsterMoveBlock then Dec.one
  else if cs.players.length ≤ 2 then Dec.ofNat cs.players.length
  else enemyScale cs.players.length cs.actIndex cs.roomType

def recordReturnedGold (cs : CombatState) (pid : PlayerId) (amount : Nat) : CombatState :=
  { cs with returnedGold := cs.returnedGold ++ [(pid, amount)] }

def returnedGoldFor (cs : CombatState) (pid : PlayerId) : List Nat :=
  cs.returnedGold.filterMap fun (owner, amount) => if owner == pid then some amount else none

def recordExtraGoldReward (cs : CombatState) (pid : PlayerId) (amount : Nat) : CombatState :=
  { cs with extraGoldRewards := cs.extraGoldRewards ++ [(pid, amount)] }

def extraGoldRewardsFor (cs : CombatState) (pid : PlayerId) : List Nat :=
  cs.extraGoldRewards.filterMap fun (owner, amount) => if owner == pid then some amount else none

def recordExtraCardRemovalReward (cs : CombatState) (pid : PlayerId) (count : Nat) : CombatState :=
  { cs with extraCardRemovalRewards := cs.extraCardRemovalRewards ++ List.replicate count pid }

def extraCardRemovalCountFor (cs : CombatState) (pid : PlayerId) : Nat :=
  cs.extraCardRemovalRewards.countP (· == pid)

def allCreatures (cs : CombatState) : List Creature :=
  cs.allies ++ cs.enemies

def findCreature (cs : CombatState) (cid : CreatureId) : Option Creature :=
  cs.allCreatures.find? (·.id == cid)

def containsCreature (cs : CombatState) (cid : CreatureId) : Bool :=
  cs.allCreatures.any (·.id == cid)

def updateCreature (cs : CombatState) (cid : CreatureId) (f : Creature → Creature) : CombatState :=
  { cs with
    allies  := cs.allies.map fun c => if c.id == cid then f c else c
    enemies := cs.enemies.map fun c => if c.id == cid then f c else c }

def findPlayer (cs : CombatState) (pid : PlayerId) : Option Player :=
  cs.players.find? (·.playerId == pid)

def updatePlayer (cs : CombatState) (pid : PlayerId) (f : Player → Player) : CombatState :=
  { cs with players := cs.players.map fun p => if p.playerId == pid then f p else p }

/-- Observable orb queue capacities, in combat player order. -/
def playerOrbCapacities (cs : CombatState) : List (PlayerId × Option Nat) :=
  cs.players.map fun p => (p.playerId, p.combatState.map (·.orbQueue.capacity))

def setRelicCounter (cs : CombatState) (pid : PlayerId) (mid : ModelId) (value : Int) : CombatState :=
  cs.updatePlayer pid fun p =>
    { p with relics := p.relics.map fun r =>
        if !r.isMelted && r.modelId == mid && r.counter != value then { r with counter := value } else r }

def patchPowerData (cs : CombatState) (owner : CreatureId) (instId : PowerInstanceId)
    (patches : List (String × Option InternalVal)) : CombatState :=
  if patches.isEmpty then cs else
  cs.updateCreature owner fun c =>
    { c with powers := c.powers.map fun p =>
        if p.instanceId == instId then { p with internalData := p.internalData.patch patches } else p }

def patchRelicData (cs : CombatState) (pid : PlayerId) (relicMid : ModelId)
    (patches : List (String × Option InternalVal)) : CombatState :=
  if patches.isEmpty then cs else
  cs.updatePlayer pid fun p =>
    { p with relics := p.relics.map fun r =>
        if !r.isMelted && r.modelId == relicMid then
          { r with internalData := r.internalData.patch patches }
        else r }

def getOpponentsOf (cs : CombatState) (side : CombatSide) : List Creature :=
  match side with
  | .player => cs.enemies
  | .enemy  => cs.allies
  | .none   => []

def getTeammatesOf (cs : CombatState) (side : CombatSide) : List Creature :=
  match side with
  | .player => cs.allies
  | .enemy  => cs.enemies
  | .none   => []

def hittableEnemies (cs : CombatState) : List Creature :=
  cs.enemies.filter fun c => c.isAlive && c.isHittableFlag

def allocInstanceId (cs : CombatState) : Nat × CombatState :=
  (cs.nextInstanceId, { cs with nextInstanceId := cs.nextInstanceId + 1 })

def recordHistory (cs : CombatState) (entry : CombatHistoryEntry) : CombatState :=
  { cs with history := cs.history.push entry }

/-- `CardGeneratedEntry.Creator` is independent of the card that received the new instance. -/
def countGeneratedCards (cs : CombatState) (creator : PlayerId) (model : Option ModelId := none) : Nat :=
  cs.history.countP fun
    | .cardGenerated _ _ mid pid => pid == some creator && (model.isNone || model == some mid)
    | _ => false

def turnStamp (cs : CombatState) : CombatTurnStamp :=
  { round := cs.roundNumber
    side := cs.currentSide
    playerTurns := cs.players.filterMap fun p => p.combatState.map (fun pcs => (p.playerId, pcs.turnNumber)) }

def matchesTurnStamp (cs : CombatState) (stamp : CombatTurnStamp) : Bool :=
  cs.roundNumber == stamp.round && cs.currentSide == stamp.side &&
    stamp.playerTurns.all (fun (pid, turn) =>
      ((cs.findPlayer pid).bind (·.combatState)).any (·.turnNumber == turn))

/-- A receipt need not have positive HP loss: the source checks `!WasFullyBlocked`.
    `none` means an omitted part of the relevant owner turn could still contain a qualifying receipt. -/
def receivedNonFullyBlockedDamageLastTurn (cs : CombatState) (owner : Player) : Option Bool := do
  let turn := (← owner.combatState).turnNumber
  if turn ≤ 1 then return false
  if cs.history.any (fun
      | .damageDealt stamp _ receipt =>
          receipt.receiverId == owner.creatureId && !receipt.wasFullyBlocked &&
            stamp.happenedLastPlayerTurn owner.playerId turn
      | _ => false) then return true
  if cs.historyComplete || cs.historyLoadedDuringTurns.any (fun (pid, loaded) =>
      pid == owner.playerId && loaded + 1 < turn) then return false
  none

def cardFinishedThisTurn (cs : CombatState) (player : PlayerId) (card : CardInstanceId) : Bool :=
  cs.history.any fun
    | .cardPlayFinished turn played _ _ _ =>
        played.playerId == player && played.cardId == card && cs.matchesTurnStamp turn
    | _ => false

/-- A started play retains its type after the card is transformed or removed. -/
def startedCardTypeThisTurn (cs : CombatState) (player : PlayerId) (kind : CardType) : Bool :=
  cs.history.any fun
    | .cardPlayStarted turn played _ =>
        played.playerId == player && played.kind == kind && cs.matchesTurnStamp turn
    | _ => false

/-- A completed play of the given type, including actual auto-plays. -/
def finishedCardTypeThisTurn (cs : CombatState) (player : PlayerId) (kind : CardType) : Bool :=
  cs.history.any fun
    | .cardPlayFinished turn played _ recorded _ =>
        played.playerId == player && recorded == kind && cs.matchesTurnStamp turn
    | _ => false

/-- Prefer the playing instance: native records Ethereal when the play finishes, not on selection. -/
def cardAtPlayFinish (cs : CombatState) (play : CardPlay) (source : CardInstance) : CardInstance :=
  (((cs.findPlayer play.playerId).bind (·.combatState)).bind fun pcs =>
    pcs.piles.play.find? (·.instanceId == play.cardId)).getD source

def recordCardPlayFinished (cs : CombatState) (play : CardPlay) (card : CardInstance) : CombatState :=
  cs.recordHistory (.cardPlayFinished cs.turnStamp { play with cardSnapshot := some card }
    card.tags card.cardType (card.hasKeyword .ethereal))

def countBlockGainedFromCardPlaysThisTurn (cs : CombatState) (ownerPid : PlayerId)
    (excludePlayId : Option Nat) : Nat :=
  cs.history.countP fun
    | .blockGained turn _ _ props playOwner playId =>
        cs.matchesTurnStamp turn && playOwner == some ownerPid &&
          props.isCardOrMonsterMove && playId.isSome && playId != excludePlayId
    | _ => false

def countStatusCardsDrawnThisTurn (cs : CombatState) (pid : PlayerId) : Nat :=
  cs.history.countP fun
    | .cardDrawn turn owner _ _ kind =>
        cs.matchesTurnStamp turn && owner == pid && kind == .status
    | _ => false

def countStartedAttacksThisTurn (cs : CombatState) (pid : PlayerId) : Nat :=
  cs.history.countP fun
    | .cardPlayStarted turn played _ =>
        cs.matchesTurnStamp turn && played.playerId == pid && played.kind == .attack
    | _ => false

def countStartedZeroCostAttacksThisTurn (cs : CombatState) (pid : PlayerId) : Nat :=
  cs.history.countP fun
    | .cardPlayStarted turn played _ =>
        cs.matchesTurnStamp turn && played.playerId == pid && played.kind == .attack &&
          played.energySpent == 0
    | _ => false

def countStartedTagThisTurn (cs : CombatState) (pid : PlayerId) (tag : CardTag) : Nat :=
  cs.history.countP fun
    | .cardPlayStarted turn played tags =>
        cs.matchesTurnStamp turn && played.playerId == pid && tags.contains tag
    | _ => false

def countStartedAttackOrSkillThisTurn (cs : CombatState) (pid : PlayerId) : Nat :=
  cs.history.countP fun
    | .cardPlayStarted turn played _ =>
        cs.matchesTurnStamp turn && played.playerId == pid &&
          (played.kind == .attack || played.kind == .skill)
    | _ => false

def countFinishedPlaysThisTurn (cs : CombatState) (pid : PlayerId) : Nat :=
  cs.history.countP fun
    | .cardPlayFinished turn played _ _ _ =>
        cs.matchesTurnStamp turn && played.playerId == pid
    | _ => false

end CombatState

/-- Out-of-combat run state. Ref: `Core.Runs/RunState.cs`. -/
structure RunState where
  runSeed          : UInt64 := 0
  currentActIndex  : Nat := 0
  ascensionLevel   : Nat := 0
  isDread          : Bool := false
  players          : List Player := []
  modifiers        : List ModelId := []
  badges           : List ModelId := []
  runModels        : List ModelId := []
  dominion         : Option ModelId := none
  currentRoom      : RoomType := .unassigned
  rngSet           : RunRngSet := RunRngSet.ofSeed 0
  rarityOddsOffset : Dec := Dec.ofScaled (-5) 2
  gold             : Nat := 99
  totalFloors      : Nat := 0
  visitedEventIds   : List ModelId := []
  extraFlags        : List String := []
  currentActAncient : Option ModelId := none
  wongoPoints       : Nat := 0
  earnedWongoPoints : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def RunState.addVisitedEvent (rs : RunState) (id : ModelId) : RunState :=
  if rs.visitedEventIds.contains id then rs else { rs with visitedEventIds := rs.visitedEventIds ++ [id] }

def RunState.setExtraFlag (rs : RunState) (flag : String) : RunState :=
  if rs.extraFlags.contains flag then rs else { rs with extraFlags := rs.extraFlags ++ [flag] }

end Sts2Model.Model
