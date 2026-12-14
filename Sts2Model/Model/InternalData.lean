/-
  Canonical key-sorted entity-private storage (`InternalData`) replacing ad-hoc
  per-model fields on `PowerInstance`, `RelicInstance`, and `CardInstance`.
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models/PowerModel.cs` (`_internalData`).
-/
import Sts2Model.Core.Ids
import Sts2Model.Core.Dec

namespace Sts2Model.Model

open Sts2Model.Core

/-- Typed primitive values storable in entity `internalData`. -/
inductive InternalVal where
  | bool (v : Bool)
  | nat (v : Nat)
  | int (v : Int)
  | dec (v : Dec)
  | str (v : String)
  | optNat (v : Option Nat)
  | natList (v : List Nat)
  | strList (v : List String)
  deriving Repr, DecidableEq, Inhabited

/-- Canonical key-sorted dictionary so equal states have identical list representation
    for `DecidableEq`, `Repr`, and FNV-1a checksums. -/
structure InternalData where
  entries : List (String × InternalVal) := []
  deriving Repr, DecidableEq, Inhabited

namespace InternalData

def empty : InternalData := ⟨[]⟩

private def insertSorted (k : String) (v : InternalVal) :
    List (String × InternalVal) → List (String × InternalVal)
  | [] => [(k, v)]
  | (k', v') :: rest =>
      match String.compare k k' with
      | .eq => (k, v) :: rest
      | .lt => (k, v) :: (k', v') :: rest
      | .gt => (k', v') :: insertSorted k v rest

private def eraseSorted (k : String) :
    List (String × InternalVal) → List (String × InternalVal)
  | [] => []
  | (k', v') :: rest =>
      match String.compare k k' with
      | .eq => rest
      | .lt => (k', v') :: rest
      | .gt => (k', v') :: eraseSorted k rest

def get? (d : InternalData) (k : String) : Option InternalVal :=
  d.entries.lookup k

def set (d : InternalData) (k : String) (v : InternalVal) : InternalData :=
  ⟨insertSorted k v d.entries⟩

def erase (d : InternalData) (k : String) : InternalData :=
  ⟨eraseSorted k d.entries⟩

def patch (d : InternalData) (updates : List (String × Option InternalVal)) : InternalData :=
  updates.foldl (fun acc (k, mv) =>
    match mv with
    | some v => acc.set k v
    | none => acc.erase k) d

def getBoolD (d : InternalData) (k : String) (default : Bool := false) : Bool :=
  match d.get? k with
  | some (.bool v) => v
  | _ => default

def setBool (d : InternalData) (k : String) (v : Bool) : InternalData :=
  if v then d.set k (.bool true) else d.erase k

def getDec? (d : InternalData) (k : String) : Option Dec :=
  match d.get? k with
  | some (.dec v) => some v
  | _ => none

def getNat? (d : InternalData) (k : String) : Option Nat :=
  match d.get? k with
  | some (.nat v) => some v
  | _ => none

def getStr? (d : InternalData) (k : String) : Option String :=
  match d.get? k with
  | some (.str v) => some v
  | _ => none

def getNatD (d : InternalData) (k : String) (default : Nat := 0) : Nat :=
  (d.getNat? k).getD default

def setNatNonZero (d : InternalData) (k : String) (v : Nat) : InternalData :=
  if v == 0 then d.erase k else d.set k (.nat v)

def setOptNat (d : InternalData) (k : String) (v : Option Nat) : InternalData :=
  match v with
  | none => d.erase k
  | some n => d.set k (.nat n)

def getInt? (d : InternalData) (k : String) : Option Int :=
  match d.get? k with
  | some (.int v) => some v
  | _ => none

def getIntD (d : InternalData) (k : String) (default : Int := 0) : Int :=
  (d.getInt? k).getD default

def setInt (d : InternalData) (k : String) (v : Int) : InternalData :=
  d.set k (.int v)

def getOptOptNat (d : InternalData) (k : String) : Option (Option Nat) :=
  match d.get? k with
  | some (.optNat v) => some v
  | _ => none

def setOptOptNat (d : InternalData) (k : String) (v : Option (Option Nat)) : InternalData :=
  match v with
  | none => d.erase k
  | some inner => d.set k (.optNat inner)

def getNatListD (d : InternalData) (k : String) (default : List Nat := []) : List Nat :=
  match d.get? k with
  | some (.natList v) => v
  | _ => default

def setNatList (d : InternalData) (k : String) (v : List Nat) : InternalData :=
  if v.isEmpty then d.erase k else d.set k (.natList v)

def getStrListD (d : InternalData) (k : String) (default : List String := []) : List String :=
  match d.get? k with
  | some (.strList v) => v
  | _ => default

def setStrList (d : InternalData) (k : String) (v : List String) : InternalData :=
  if v.isEmpty then d.erase k else d.set k (.strList v)

end InternalData

/- Canonical `InternalData` keys for migrated entity-private state. -/
namespace InternalKey

def impaledSlots : String := "impaled.slots"
def impaledHitCounter : String := "impaled.hitCounter"
def stretchCardId : String := "stretch.cardId"
def stretchPlayIndex : String := "stretch.playIndex"
def stretchStartedAmount : String := "stretch.startedAmount"
def stretchUsed : String := "stretch.used"
def boundAttackSource : String := "boundAttackSource"
def yahTriggered : String := "yah.triggered"
def skittishTriggered : String := "skittish.triggered"
def lullabyTriggered : String := "lullaby.triggered"
def darkEmbraceEtherealCount : String := "darkEmbrace.etherealCount"
def drawsUntilTrigger : String := "drawsUntilTrigger"
def playsUntilTrigger : String := "playsUntilTrigger"
def treasureRoomsEntered : String := "silverCrucible.treasureRooms"
def jossPaperEtherealCount : String := "jossPaper.etherealCount"
def pocketwatchPlayedLastTurn : String := "pocketwatch.playedLastTurn"
def attackToDoubleCardId : String := "penNib.attackToDouble"
def redSkullStrengthApplied : String := "redSkull.strengthApplied"
def ruinedHelmetUsed : String := "ruinedHelmet.used"
def conductorsBatonTriggered : String := "conductorsBaton.triggered"
def florescenceExhausted : String := "florescence.exhausted"
def transformAfterPlay : String := "card.transformAfterPlay"
def regretHandCount : String := "regret.handCount"
def crimsonMantleSelfDamage : String := "crimsonMantle.selfDamage"
def infernoSelfDamage : String := "inferno.selfDamage"
def theBombDamage : String := "theBomb.damage"
def toricToughnessBlock : String := "toricToughness.block"
def monologueStrengthPerCard : String := "monologue.strengthPerCard"
def monologueStrengthApplied : String := "monologue.strengthApplied"
def voidFormCardsPlayed : String := "voidForm.cardsPlayed"
def ennuiSadnessAmount : String := "ennui.sadnessAmount"
def mythicFormUpgraded : String := "mythicForm.upgraded"
def showOffCardId : String := "showOff.cardId"
def showOffDeckVersionId : String := "showOff.deckVersionId"
def showOffIncreasedAim : String := "showOff.increasedAim"
def imitationTargetPlayer : String := "imitation.targetPlayer"
def imitationPendingCardIds : String := "imitation.pendingCardIds"
def madScienceRider : String := "madScience.rider"
def lizardTailUsed : String := "lizardTail.used"
def artOfWarAttacksLastTurn : String := "artOfWar.attacksLastTurn"
def artOfWarAttacksThisTurn : String := "artOfWar.attacksThisTurn"
def centennialPuzzleUsed : String := "centennialPuzzle.used"
def rainbowRingAttack : String := "rainbowRing.attack"
def rainbowRingSkill : String := "rainbowRing.skill"
def rainbowRingPower : String := "rainbowRing.power"
def rainbowRingActivated : String := "rainbowRing.activated"
def unsettlingLampCardId : String := "unsettlingLamp.cardId"
def unsettlingLampDoubledPowers : String := "unsettlingLamp.doubledPowers"
def unsettlingLampFinished : String := "unsettlingLamp.finished"
def vambraceCardId : String := "vambrace.cardId"
def vambraceUsed : String := "vambrace.used"
def beltBuckleApplied : String := "beltBuckle.applied"
def venerableTeaSetArmed : String := "venerableTeaSet.armed"
def bookOfFiveRingsCardsAdded : String := "bookOfFiveRings.cardsAdded"
def giryaLifts : String := "girya.lifts"
def lastingCandyRewardsSeen : String := "lastingCandy.rewardsSeen"
def slowCardsPlayed : String := "slow.cardsPlayed"
def illusionReviving : String := "illusion.reviving"
def illusionFollowUp : String := "illusion.followUp"
def clearAfflictionOnRemove : String := "power.clearAfflictionOnRemove"
def tenderCardsPlayed : String := "tender.cardsPlayed"
def curlUpCardId : String := "curlUp.cardId"
def imbalancedOffBalance : String := "imbalanced.offBalance"
def surroundedFacingLeft : String := "surrounded.facingLeft"
def reattachReviving : String := "reattach.reviving"
def slothCardsPlayed : String := "sloth.cardsPlayed"
def adaptableReviving : String := "adaptableReviving"
def nemesisIntangible : String := "nemesisIntangible"
def dampenCasters : String := "dampen.casters"
def mawBankBought : String := "mawBank.bought"
def musicBoxCardId : String := "musicBox.cardId"
def musicBoxUsed : String := "musicBox.used"
def guiltyCombats : String := "guilty.combatsSeen"
def waxCombats : String := "wax.combatsSeen"
def questRoomsEntered : String := "quest.roomsEntered"
def paelsEyeUsed : String := "paelsEye.used"
def paelsEyeNotPartOfLastTurn : String := "paelsEye.notPartOfLastTurn"
def paelsLegionCooldown : String := "paelsLegion.cooldown"
def paelsLegionPlayId : String := "paelsLegion.playId"
def wuppyMaxHp : String := "wuppy.maxHp"
def beaconOfHopeGiven : String := "beaconOfHope.given"
def encoreBeingPlayed : String := "encore.beingPlayed"
def encoreCardsPlayed : String := "encore.cardsPlayed"
def feralZeroAttacks : String := "feral.zeroAttacks"
def hellraiserInfinitePlays : String := "hellraiser.infinitePlays"
def interceptCovered : String := "intercept.covered"
def jugglingAttacks : String := "juggling.attacks"
def jugglingCardToClone : String := "juggling.cardToClone"
def orbitEnergySpent : String := "orbit.energySpent"
def orbitTriggerCount : String := "orbit.triggerCount"
def paleBlueDotActivated : String := "paleBlueDot.activated"
def rupturePlayedCardPrefix : String := "rupture.card."
def soulboundAdding : String := "soulbound.adding"

end InternalKey

end Sts2Model.Model
