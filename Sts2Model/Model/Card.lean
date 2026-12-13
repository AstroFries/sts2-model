/-
  Card, Enchantment, Affliction, CardPlay, CardPile, and PlayerPiles models.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models/CardModel.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models/EnchantmentModel.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models/AfflictionModel.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Entities.Cards/CardPile.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Entities.Cards/CardPlay.cs`
-/
import Sts2Model.Core.Dec
import Sts2Model.Core.Ids
import Sts2Model.Core.Enums
import Sts2Model.Model.Cost
import Sts2Model.Model.InternalData

namespace Sts2Model.Model

open Sts2Model.Core

/-- Source-derived writes to modeled card instance fields, in `OnUpgrade` order.
    Dynamic values not stored on the instance belong to the level-specific play rules. -/
inductive UpgradeInstruction where
  | energy (delta : Int)
  | stars (delta : Int)
  | damage (delta : Dec)
  | block (delta : Dec)
  | addKeyword (keyword : CardKeyword)
  | removeKeyword (keyword : CardKeyword)
  deriving Repr, DecidableEq

/-- Card enchantment instance. Ref: `Core.Models/EnchantmentModel.cs`. -/
structure EnchantmentInstance where
  modelId  : ModelId
  amount   : Int := 0
  disabled : Bool := false
  momentumDamage : Int := 0
  damageAdd : Dec := Dec.zero
  damageMul : Dec := Dec.one
  blockAdd  : Dec := Dec.zero
  blockMul  : Dec := Dec.one
  deriving Repr, DecidableEq, Inhabited

namespace EnchantmentInstance

def damageBonus (e : EnchantmentInstance) (props : ValueProp) : Dec :=
  if e.modelId == ModelId.mkEnchantment "SHARP" then
    if props.isPoweredAttack then Dec.ofInt e.amount else Dec.zero
  else if e.modelId == ModelId.mkEnchantment "MOMENTUM" then
    if props.isPoweredAttack then Dec.ofInt e.momentumDamage else Dec.zero
  else if e.modelId == ModelId.mkEnchantment "VIGOROUS" then
    if props.isPoweredAttack && !e.disabled then Dec.ofInt e.amount else Dec.zero
  else if e.modelId == ModelId.mkEnchantment "TEZCATARAS_EMBER" then
    if props.isPoweredAttack then Dec.ofNat 3 else Dec.zero
  else e.damageAdd

def damageFactor (e : EnchantmentInstance) (props : ValueProp) : Dec :=
  if e.modelId == ModelId.mkEnchantment "INSTINCT" then
    if props.isPoweredAttack then Dec.ofNat 2 else Dec.one
  else if e.modelId == ModelId.mkEnchantment "CORRUPTED" then
    if props.isPoweredAttack then Dec.ofScaled 15 1 else Dec.one
  else e.damageMul

def blockBonus (e : EnchantmentInstance) : Dec :=
  if e.modelId == ModelId.mkEnchantment "NIMBLE" then Dec.ofInt e.amount
  else if e.modelId == ModelId.mkEnchantment "GOOPY" then Dec.ofInt (e.amount - 1)
  else e.blockAdd

/-- Some enchantments create a separate Block command after the card body. -/
def onPlayBlock (e : EnchantmentInstance) : Option Dec :=
  if e.modelId == ModelId.mkEnchantment "ADROIT" then some (Dec.ofInt e.amount) else none

end EnchantmentInstance

/-- Card affliction instance (Bound, Entangled, Galvanized, Hexed, Ringing, Smog, Tainted).
    Ref: `Core.Models/AfflictionModel.cs`. -/
structure AfflictionInstance where
  modelId     : ModelId
  preventsPlay : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Permanent-deck quest discharged on the specified visit to an unknown map point.
    Room exclusions apply to the roll immediately before completion. -/
structure UnknownPointQuest where
  visits : Nat
  reward : String
  finalBlacklist : List RoomType
  deriving Repr, DecidableEq

/-- Permanent-deck quest forcing unknown map points in a target act to be events and overriding
    `Hook.ModifyNextEvent` to a specific event (`LanternKey.cs:21–37`). -/
structure ForcedEventQuest where
  actIndex : Nat
  eventId  : ModelId
  deriving Repr, DecidableEq

/-- Permanent-deck quest attaching a gold payout to the target act's treasure node
    (`SpoilsMap.cs:13–157`, `OneOffSynchronizer.cs:104–123`). -/
structure SpoilsMapQuest where
  actIndex   : Nat
  goldAmount : Nat
  coord      : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- Mutable card instance in deck or combat piles.
    Ref: `Core.Models/CardModel.cs`. -/
structure CardInstance where
  instanceId       : CardInstanceId
  modelId          : ModelId
  ownerId          : PlayerId
  /-- Original permanent card, set only when populated from the run deck. -/
  deckVersionId    : Option CardInstanceId := none
  cardType         : CardType
  rarity           : CardRarity
  targetType       : TargetType
  keywords         : List CardKeyword := []
  tags             : List CardTag := []
  energyCost       : CardEnergyCost
  baseStarCost     : Int := 0
  hasStarCostX     : Bool := false
  lastStarsSpent   : Nat := 0
  temporaryStarCosts : List TemporaryCardCost := []  -- newest first
  upgradeLevel     : Nat := 0
  baseReplayCount   : Int := 0
  extraReplayThisTurn : Int := 0
  baseDamage       : Dec := Dec.zero
  baseBlock        : Dec := Dec.zero
  gainsBlock       : Bool := false
  exhaustOnNextPlay : Bool := false
  singleTurnSly   : Bool := false
  isDupe           : Bool := false
  isCanonical      : Bool := false
  enchantment      : Option EnchantmentInstance := none
  affliction       : Option AfflictionInstance := none
  unknownPointQuest : Option UnknownPointQuest := none
  restSiteHatchRelic : Option ModelId := none
  forcedEventQuest  : Option ForcedEventQuest := none
  spoilsMapQuest    : Option SpoilsMapQuest := none
  internalData     : InternalData := {}
  deriving Repr, DecidableEq, Inhabited

namespace CardInstance

def hasKeyword (c : CardInstance) (kw : CardKeyword) : Bool :=
  c.keywords.contains kw

def isSlyThisTurn (c : CardInstance) : Bool :=
  c.singleTurnSly || c.hasKeyword .sly

/-- Additional executions before powers and relics change the play count. -/
def enchantedReplayCount (c : CardInstance) : Int :=
  let bonus := c.enchantment.any fun e =>
    e.modelId == ModelId.mkEnchantment "SPIRAL" ||
      (e.modelId == ModelId.mkEnchantment "GLAM" && !e.disabled)
  c.baseReplayCount + c.extraReplayThisTurn + (if bonus then 1 else 0)

def hasTag (c : CardInstance) (t : CardTag) : Bool :=
  c.tags.contains t

/-- `CardModel.IsRemovable`: Eternal cards may not be removed from the permanent deck. -/
def isRemovable (c : CardInstance) : Bool :=
  !c.hasKeyword .eternal

def addKeyword (c : CardInstance) (kw : CardKeyword) : CardInstance :=
  if c.hasKeyword kw then c else { c with keywords := c.keywords ++ [kw] }

def removeKeyword (c : CardInstance) (kw : CardKeyword) : CardInstance :=
  { c with keywords := c.keywords.filter (· != kw) }

def applyUpgradeOp (c : CardInstance) : UpgradeInstruction → CardInstance
  | .energy delta => { c with energyCost := c.energyCost.upgradeBy delta }
  | .stars delta =>
      let cost := c.baseStarCost + delta
      { c with
        baseStarCost := cost
        temporaryStarCosts := if delta < 0 then
          c.temporaryStarCosts.filter (fun m => (m.cost : Int) ≤ cost) else c.temporaryStarCosts }
  | .damage delta => { c with baseDamage := c.baseDamage.add delta }
  | .block delta => { c with baseBlock := c.baseBlock.add delta }
  | .addKeyword kw => c.addKeyword kw
  | .removeKeyword kw => c.removeKeyword kw

/-- `CardCmd.Upgrade` finalizes immediately; the preview-only energy flag never persists. -/
def applyUpgradeProgram (c : CardInstance) (ops : List UpgradeInstruction) : CardInstance :=
  let upgraded := ops.foldl applyUpgradeOp { c with upgradeLevel := c.upgradeLevel + 1 }
  { upgraded with energyCost := { upgraded.energyCost with wasJustUpgraded := false } }

/-- Ref: `CardModel.GetResultLocationForCardPlay()`. -/
def defaultResultPile (c : CardInstance) : PileType :=
  if c.isDupe || c.cardType == .power then
    .none
  else if c.exhaustOnNextPlay || c.hasKeyword .exhaust then
    .exhaust
  else
    .discard

/-- `SpendEnergy`/`SpendStars` capture the amount actually paid before any X-value bonuses. -/
def capturePayments (c : CardInstance) (energy stars : Nat) : CardInstance :=
  let c := if c.lastStarsSpent == stars then c else { c with lastStarsSpent := stars }
  if c.energyCost.costsX then { c with energyCost := { c.energyCost with capturedXValue := energy } }
  else c

/-- `CardModel.CurrentStarCost`: a temporary zero preserves the no-star-cost sentinel. -/
def currentStarCost (c : CardInstance) : Int :=
  match c.temporaryStarCosts with
  | [] => c.baseStarCost
  | tc :: _ => if tc.cost == 0 && c.baseStarCost < 0 then c.baseStarCost else (tc.cost : Int)

/-- Ref: `CardModel.SetToFreeThisTurn()`. Both modifiers expire on play or at turn end. -/
def setToFreeThisTurn (c : CardInstance) : CardInstance :=
  { c with
    energyCost := c.energyCost.setThisTurnOrUntilPlayed 0
    temporaryStarCosts := TemporaryCardCost.thisTurn 0 :: c.temporaryStarCosts }

/-- Ref: `CardModel.SetToFreeThisCombat()`. Persists for the rest of combat. -/
def setToFreeThisCombat (c : CardInstance) : CardInstance :=
  { c with
    energyCost := c.energyCost.setThisCombat 0
    temporaryStarCosts := TemporaryCardCost.thisCombat 0 :: c.temporaryStarCosts }

def addEnergyCostThisTurnOrUntilPlayed (c : CardInstance) (delta : Int) : CardInstance :=
  { c with energyCost := c.energyCost.addThisTurnOrUntilPlayed delta }

/-- Ref: `CardModel.EndOfTurnCleanup()`. -/
def endOfTurnCleanup (c : CardInstance) : CardInstance :=
  let (ecost', _) := c.energyCost.endOfTurnCleanup
  { c with
    energyCost := ecost'
    exhaustOnNextPlay := false
    singleTurnSly := false
    extraReplayThisTurn := 0
    temporaryStarCosts := c.temporaryStarCosts.filter (!·.clearsWhenTurnEnds) }

def afterCardPlayedCleanup (c : CardInstance) : CardInstance :=
  let (ecost', _) := c.energyCost.afterCardPlayedCleanup
  { c with
    energyCost := ecost'
    exhaustOnNextPlay := false
    temporaryStarCosts := c.temporaryStarCosts.filter (!·.clearsWhenCardIsPlayed) }

/-- Change the live damage variable without performing a normal card upgrade. -/
def addCombatBaseDamage (c : CardInstance) (delta : Dec) : CardInstance :=
  { c with baseDamage := c.baseDamage.add delta }

/-- Change the live block variable without performing a normal card upgrade. -/
def addCombatBaseBlock (c : CardInstance) (delta : Dec) : CardInstance :=
  { c with baseBlock := c.baseBlock.add delta }

end CardInstance

abbrev CardFactory := String → PlayerId → CardInstanceId → Option CardInstance
abbrev CardUpgradeLookup := String → Option (Nat × Option (List UpgradeInstruction))

/-- Metadata for an active card play. Ref: `Core.Entities.Cards/CardPlay.cs`. -/
structure CardPlay where
  cardId      : CardInstanceId
  playerId    : PlayerId
  targetId    : Option CreatureId := none
  resultPlayer : Option PlayerId := none
  resultPile  : PileType := .discard
  resultPosition : CardPilePosition := .bottom
  energySpent : Nat := 0
  starsSpent  : Nat := 0
  /-- Captured cost when it differs from payment, e.g. an auto-play. -/
  energyValue : Option Nat := none
  isAutoPlay  : Bool := false
  playIndex   : Nat := 0
  playCount   : Nat := 1
  capturedPowerAmounts : List (PowerInstanceId × Int) := []
  /-- Combat-local identity of this invocation, independent of the card instance. -/
  playId      : Option Nat := none
  /-- Card type at the start of the recorded play segment. -/
  kind        : CardType := .none
  /-- Snapshot of the played card at finish (for dupe replay such as `HistoryCourse`). -/
  cardSnapshot : Option CardInstance := none
  deriving Repr, DecidableEq, Inhabited

/-- Five combat card piles belonging to a `PlayerCombatState`.
    Ref: `Core.Entities.Players/PlayerCombatState.cs` & `Core.Entities.Cards/CardPile.cs`. -/
structure PlayerPiles where
  draw    : List CardInstance := []
  hand    : List CardInstance := []
  discard : List CardInstance := []
  exhaust : List CardInstance := []
  play    : List CardInstance := []
  deriving Repr, DecidableEq, Inhabited

namespace PlayerPiles

def maxCardsInHand : Nat := 10

def getPile (p : PlayerPiles) : PileType → List CardInstance
  | .draw    => p.draw
  | .hand    => p.hand
  | .discard => p.discard
  | .exhaust => p.exhaust
  | .play    => p.play
  | .none    => []
  | .deck    => []

def setPile (p : PlayerPiles) (pt : PileType) (cs : List CardInstance) : PlayerPiles :=
  match pt with
  | .draw    => { p with draw := cs }
  | .hand    => { p with hand := cs }
  | .discard => { p with discard := cs }
  | .exhaust => { p with exhaust := cs }
  | .play    => { p with play := cs }
  | .none    => p
  | .deck    => p

def allCards (p : PlayerPiles) : List CardInstance :=
  p.hand ++ p.draw ++ p.discard ++ p.exhaust ++ p.play

def mapCards (p : PlayerPiles) (f : CardInstance → CardInstance) : PlayerPiles :=
  { hand := p.hand.map f, draw := p.draw.map f, discard := p.discard.map f,
    exhaust := p.exhaust.map f, play := p.play.map f }

def countMatching (p : PlayerPiles) (pred : CardInstance → Bool) : Nat :=
  p.hand.countP pred + p.draw.countP pred + p.discard.countP pred +
    p.exhaust.countP pred + p.play.countP pred

/-- Snapshot matching IDs in `PlayerCombatState.AllCards` order, excluding its Exhaust pile. -/
def unexhaustedCardIds (p : PlayerPiles) (pred : CardInstance → Bool) : List CardInstanceId :=
  let collect := fun (pile : List CardInstance) (tail : List CardInstanceId) =>
    pile.foldr (fun card ids => if pred card then card.instanceId :: ids else ids) tail
  collect p.hand (collect p.draw (collect p.discard (collect p.play [])))

def totalCount (p : PlayerPiles) : Nat :=
  p.hand.length + p.draw.length + p.discard.length + p.exhaust.length + p.play.length

def findPileOf (p : PlayerPiles) (cid : CardInstanceId) : Option PileType :=
  if p.hand.any (·.instanceId == cid) then some .hand
  else if p.draw.any (·.instanceId == cid) then some .draw
  else if p.discard.any (·.instanceId == cid) then some .discard
  else if p.exhaust.any (·.instanceId == cid) then some .exhaust
  else if p.play.any (·.instanceId == cid) then some .play
  else none

def findCard (p : PlayerPiles) (cid : CardInstanceId) : Option CardInstance :=
  p.allCards.find? (·.instanceId == cid)

end PlayerPiles
end Sts2Model.Model
