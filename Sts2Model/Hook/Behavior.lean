/-
  Unified `HookBehavior` interface, pure hook effect values, and `ListenerCtx`
  for both vanilla models and user-authored mods (zero vanilla hardcoding).
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models/AbstractModel.cs`
-/
import Sts2Model.Core.Dec
import Sts2Model.Core.Ids
import Sts2Model.Core.Enums
import Sts2Model.Model.State
import Sts2Model.Hook.Registry

namespace Sts2Model.Hook

open Sts2Model.Core
open Sts2Model.Model

-- ============================================================================
-- Listener Context & Unified HookBehavior Interface
-- ============================================================================

/-- Context bound to a specific listener snapshot item when evaluating hooks. -/
structure ListenerCtx where
  ref               : ListenerRef
  ownerId           : Option CreatureId := none
  applierId         : Option CreatureId := none
  targetId          : Option CreatureId := none
  playerId          : Option PlayerId := none
  potionSlot        : Option Nat := none
  amount            : Int := 0
  amountOnTurnStart : Int := 0
  escalation        : Nat := 0
  storedCard        : Option CardInstance := none
  internalData      : InternalData := {}
  deriving Repr, DecidableEq, Inhabited

def resolveListenerCtx (cs : CombatState) (ref : ListenerRef) : ListenerCtx :=
  match ref with
  | .power ownerId instId _ =>
      let power := (cs.findCreature ownerId).bind fun c => c.powers.find? (·.instanceId == instId)
      { ref := ref, ownerId := some ownerId,
        applierId := power.bind (·.applierId),
        targetId := power.bind (·.targetId),
        amount := power.elim 0 (·.amount),
        amountOnTurnStart := power.elim 0 (·.amountOnTurnStart),
        storedCard := power.bind (·.storedCard),
        internalData := power.elim {} (·.internalData) }
  | .monster cid _ =>
      { ref := ref, ownerId := some cid, escalation := ((cs.findCreature cid).bind (·.monster)).elim 0 (·.escalation) }
  | .relic pid _ =>
      let player := cs.findPlayer pid
      let relic := player.bind fun p => p.relics.find? (fun r => !r.isMelted && r.modelId == ref.modelId)
      { ref := ref, ownerId := player.map (·.creatureId), playerId := some pid,
        amount := relic.elim 0 (·.counter),
        internalData := relic.elim {} (·.internalData) }
  | .potion pid slotIdx _ =>
      let player := cs.findPlayer pid
      { ref := ref, ownerId := player.map (·.creatureId), playerId := some pid, potionSlot := some slotIdx }
  | .orb pid _ _ =>
      let player := cs.findPlayer pid
      { ref := ref, ownerId := player.map (·.creatureId), playerId := some pid }
  | .card pid cardId _ =>
      let player := cs.findPlayer pid
      let card := (player.bind (·.combatState)).bind fun pcs => pcs.piles.allCards.find? (·.instanceId == cardId)
      { ref := ref, ownerId := player.map (·.creatureId), playerId := some pid,
        internalData := card.elim {} (·.internalData) }
  | .affliction pid _ _ =>
      let player := cs.findPlayer pid
      { ref := ref, ownerId := player.map (·.creatureId), playerId := some pid }
  | .enchantment pid _ _ =>
      let player := cs.findPlayer pid
      { ref := ref, ownerId := player.map (·.creatureId), playerId := some pid }
  | _ => { ref := ref }

/-- Pure effect values emitted by `HookBehavior` turn-lifecycle & reactive damage callbacks. -/
inductive HookEffect where
  | setHpToOne (target : CreatureId)
  | tickDownDuration (ownerId : CreatureId) (instId : PowerInstanceId)
  | clearSkipDurationTick (ownerId : CreatureId) (instId : PowerInstanceId)
  | decrementPower (ownerId : CreatureId) (instId : PowerInstanceId)
  | triggerPoison (ownerId : CreatureId) (instId : PowerInstanceId)
  | modifyPowerAmount (ownerId : CreatureId) (instId : PowerInstanceId) (delta : Int)
  | updatePowerData (ownerId : CreatureId) (instId : PowerInstanceId) (patches : List (String × Option InternalVal))
  | applyPowerById (targetId : CreatureId) (powerId : ModelId) (amount : Int)
      (powerType : PowerType := .buff) (allowNegative : Bool := false)
      (applier : Option CreatureId := some targetId) (skipNewDurationTick : Bool := false)
      (stackType : PowerStackType := .counter)
  | dealDamage (dealerId : Option CreatureId) (targetId : CreatureId) (amount : Dec) (props : ValueProp)
  | gainBlock (targetId : CreatureId) (amount : Dec) (props : ValueProp)
  | doomKillSide (side : CombatSide)
  | channelOrb (player : PlayerId) (kind : OrbKind) (count : Nat)
  | activateFirstOrbPassives (player : PlayerId) (count : Nat)
  | activateCountedOrbQueue (player : PlayerId)
  | addOrbSlots (player : PlayerId) (count : Nat)
  | gainEnergy (player : PlayerId) (amount : Nat)
  | loseEnergy (player : PlayerId) (amount : Nat)
  | removePower (ownerId : CreatureId) (instId : PowerInstanceId)
  | summonOsty (player : PlayerId) (amount : Dec)
  | gainStars (player : PlayerId) (amount : Nat)
  | damageEnemies (dealer : CreatureId) (amount : Dec) (props : ValueProp)
  | damageRandomEnemy (dealer : Option CreatureId) (amount : Dec) (props : ValueProp)
  | setRelicCounter (owner : PlayerId) (relic : ModelId) (value : Int)
  | updateRelicData (owner : PlayerId) (relic : ModelId) (patches : List (String × Option InternalVal))
  | randomizeDrawnCardCost (owner : PlayerId) (card : CardInstanceId)
  | addCombatCardDamage (player : PlayerId) (card : CardInstanceId) (delta : Dec)
  | modifyCardEnergyCost (player : PlayerId) (card : CardInstanceId) (modifier : LocalCostModifier)
  | addCardKeyword (player : PlayerId) (card : CardInstanceId) (keyword : CardKeyword)
  | disableCardEnchantment (player : PlayerId) (card : CardInstanceId)
  | advanceMomentum (player : PlayerId) (card : CardInstanceId) (amount : Int)
  | advanceGoopy (player : PlayerId) (card : CardInstanceId) (deckVersion : Option CardInstanceId)
  | moveDiscardCardToHand (player : PlayerId) (card : CardInstanceId)
  | moveCombatCardToHand (player : PlayerId) (card : CardInstanceId)
  | discardHandCards (player : PlayerId) (cards : List CardInstanceId)
  | markArrowForDestruction (owner : PlayerId) (slot : Nat)
  | heal (target : CreatureId) (amount : Dec)
  | loseGold (player : PlayerId) (amount : Nat)
  | patchCardData (player : PlayerId) (card : CardInstanceId) (patches : List (String × Option InternalVal))
  | tickDeckCard (player : PlayerId) (card : CardInstanceId) (key : String) (limit : Nat)
  | upgradeRandomDeckCards (player : PlayerId) (count : Nat)
  | upgradeHandCards (player : PlayerId)
  | makeRandomHandCardFreeThisTurn (player : PlayerId)
  | procurePotion (player : PlayerId) (potionId : ModelId)
  | upgradeRandomDrawCards (player : PlayerId) (count : Nat)
  | gainMaxHp (target : CreatureId) (amount : Dec)
  | afflictCard (player : PlayerId) (card : CardInstanceId) (affliction : AfflictionInstance)
  | clearPlayerAffliction (player : PlayerId) (afflictionId : ModelId)
  | removePowerById (ownerId : CreatureId) (powerId : ModelId)
  | summonPet (player : PlayerId) (monsterId : ModelId) (currentHp maxHp : Nat)
      (isHittable : Bool := false)
      (initialPower : Option (ModelId × Int × PowerType × PowerStackType) := none)
  | escapeCreature (target : CreatureId)
  | evokeLastOrb (player : PlayerId) (count : Nat)
  | channelRandomOrb (player : PlayerId) (count : Nat)
  | applyPowerToRandomEnemy (dealer : CreatureId) (powerId : ModelId) (amount : Int)
      (powerType : PowerType := .debuff)
  | setPowerAmount (ownerId : CreatureId) (instId : PowerInstanceId) (newAmount : Int)
  | addExtraGoldReward (player : PlayerId) (amount : Nat)
  | addExtraCardRemovalReward (player : PlayerId) (count : Nat)
  | killCreature (target : CreatureId) (force : Bool := false)
  deriving Repr, DecidableEq

/-- One edit per combat card in an `AfterApplied` / `AfterRemoved` snapshot. -/
inductive CardUpgradeEffect where
  | downgrade (card : CardInstance)
  | upgrade (card : CardInstance) (levels : Nat)

/-- Hooks that can re-enter card-pile commands run these steps at their listener's position. -/
inductive CardPileHookStep where
  | draw (player : PlayerId) (count : Nat)
  | run (effect : HookEffect)
  | generateInHand (player : PlayerId) (entry : String)
  | generateCards (player : PlayerId) (entry : String) (pile : PileType)
      (pos : CardPilePosition) (count : Nat) (creator : Option PlayerId := none)
  | cloneToHand (card : CardInstance) (extraKeywords : List CardKeyword := [])
  | gainEnergyByPlayCount (player : PlayerId) (card : CardInstanceId) (amount : Nat)
  | moveZeroCostDrawToHand (player : PlayerId) (count : Nat)
  | generateDistinctFromList (player : PlayerId) (entries : List String) (count : Nat)
      (pile : PileType := .hand) (position : CardPilePosition := .bottom)
      (freeThisTurn : Bool := false) (withReplacement : Bool := false)
  | pullAndUpgradeRandomDiscardAttacks (player : PlayerId) (count : Nat)
  | transformRandomHandCards (player : PlayerId) (fromEntry toEntry : String) (count : Nat)
  deriving Repr, DecidableEq

/-- Effects at a completed shuffle, before a pending draw or autoplay reserves a card. -/
inductive ShuffleHookEffect where
  | run (effect : HookEffect)
  | generateInDraw (entry : String) (position : CardPilePosition)
  | chooseDrawToHand (player : PlayerId) (count : Nat)
  deriving Repr, DecidableEq

/-- State changes that run after a damage result has been resolved. -/
inductive DamageReceivedEffect where
  | removePower (id : PowerInstanceId)
  | applyBuff (id : ModelId) (amount : Dec)
  | decrementPower (id : PowerInstanceId)
  | impaledHit (power : PowerInstanceId)
  | setRelicCounter (owner : PlayerId) (relic : ModelId) (value : Int)
  | healReceiver (amount : Nat)
  | damageEnemies (dealer : CreatureId) (amount : Dec) (props : ValueProp)
  | updateRelicData (owner : PlayerId) (relic : ModelId) (patches : List (String × Option InternalVal))
  | drawCards (player : PlayerId) (count : Nat)
  | stunAndStripStrength (powerId : PowerInstanceId) (followUp : Option String := none)
  | updatePowerData (ownerId : CreatureId) (instId : PowerInstanceId) (patches : List (String × Option InternalVal))
  | stunWithMove (stunMoveId : Option String) (followUp : Option String := none)
  | addGeneratedCards (pid : PlayerId) (entry : String) (pile : PileType) (pos : CardPilePosition) (count : Nat)
  | dealDamage (dealerId : Option CreatureId) (targetId : CreatureId) (amount : Dec) (props : ValueProp)
  | removeAndKill (ownerId : CreatureId) (powerId : PowerInstanceId)
  | applyPowerById (targetId : CreatureId) (powerId : ModelId) (amount : Int)
      (powerType : PowerType := .buff) (allowNegative : Bool := false)
      (applier : Option CreatureId := none)

inductive ArrowDislodgeEffect where
  | gainBlock (owner : CreatureId) (amount : Dec)
  | gainEnergy (owner : PlayerId) (amount : Dec)
  | triggerYah (owner : CreatureId) (power : PowerInstanceId) (player : PlayerId) (amount : Dec)

inductive DamageGivenEffect where
  | applyPower (target : CreatureId) (power : PowerInstance) (amount : Dec)
  | loseMaxHp (amount : Nat)
  | summonExistingPet (pet : CreatureId) (amount : Dec)
  | applyDebuff (id : ModelId) (amount : Dec) (applier : CreatureId)
  | updatePowerData (ownerId : CreatureId) (instId : PowerInstanceId) (patches : List (String × Option InternalVal))
  | stunCreature (target : CreatureId) (followUp : Option String := none)

inductive BlockBrokenEffect where
  | applyDebuff (id : ModelId) (amount : Dec) (applier : CreatureId)
  | stunAndRemovePower (followUp : String) (power : PowerInstanceId)

inductive BeforeHandDrawEffect where
  /-- Fixed choice screen. The chosen card applies a power without entering a pile. -/
  | choosePower (offers : List (String × PowerInstance × Nat))
  | generate (model : String) (count : Nat) (pile : PileType := .hand) (position : CardPilePosition := .bottom)
      (noCreator : Bool := false)
  | generateBatch (models : List (String × Nat)) (pile : PileType := .hand)
      (position : CardPilePosition := .bottom) (requireOngoing : Bool := false)
  | generateRandomFromList (entries : List String) (count : Nat) (upgradedCount : Nat := 0)
      (pile : PileType := .hand) (position : CardPilePosition := .bottom)
  | generateDistinctFromList (entries : List String) (count : Nat)
      (pile : PileType := .hand) (position : CardPilePosition := .bottom)
  | cloneStoredCard (template : CardInstance) (count : Nat) (pile : PileType := .hand)
      (position : CardPilePosition := .bottom)
  | moveCardToHand (player : PlayerId) (card : CardInstanceId)
  | removePower (ownerId : CreatureId) (instId : PowerInstanceId)
  | run (effect : HookEffect)
  | drawFreePower (player : PlayerId)
  | chooseDistinctFromListToHand (entries : List String) (count : Nat) (canSkip : Bool := false)
  | generateRepeatedDistinctFromList (entries : List String) (count : Nat)
      (keyword : Option CardKeyword := none)
      (pile : PileType := .hand) (position : CardPilePosition := .bottom)
  | chooseDrawToHandAndRemovePower (player : PlayerId) (count : Nat)
      (powerOwner : CreatureId) (powerId : PowerInstanceId)

inductive TurnStartChoiceEffect where
  | discardAndDrawAny (player : PlayerId)
  | exhaustHandThen (player : PlayerId) (count : Nat) (effect : HookEffect)
  | chooseDistinctCharacterCard (player : PlayerId) (count : Nat) (keyword : CardKeyword)
  | transformHandRandom (player : PlayerId) (count : Nat)
  deriving Repr, DecidableEq

/-- Reactions emitted by `Hook.AfterBlockGained` (`BeaconOfHopePower`, `JuggernautPower`). -/
inductive BlockGainedEffect where
  | damageRandomEnemy (dealer : CreatureId) (amount : Dec) (props : ValueProp)
  | giveTeammatesBlock (ownerId : CreatureId) (powerId : PowerInstanceId) (flagKey : String) (amount : Dec)
  deriving Repr, DecidableEq

/-- Pure power/card lifecycle operations executed directly in `PowerCmd` on `AfterApplied` / `AfterRemoved`. -/
inductive PowerLifecycleEffect where
  | afflictMatchingCards (player : PlayerId) (cardType : CardType) (affliction : AfflictionInstance)
  | applyPowerToLivingTeammates (applier : CreatureId) (powerId : ModelId) (amount : Int)
      (powerType : PowerType) (stackType : PowerStackType) (instanceType : PowerInstanceType)
  | removeTeammatePowersByApplier (applier : CreatureId) (powerId : ModelId)
  | ensureInterceptAndAddCovered (applier covered : CreatureId)
  | removeCoveredAndPruneIntercept (applier covered : CreatureId)
  deriving Repr, DecidableEq

/-- Pile-reentrant generation reaction for `AfterCardGeneratedForCombat` (`SoulboundPower`). -/
inductive CardGeneratedPileStep where
  | generateGuarded (ownerId : CreatureId) (powerId : PowerInstanceId) (flagKey : String)
      (recipient : PlayerId) (entry : String) (pile : PileType) (pos : CardPilePosition)
      (count : Nat) (creator : Option PlayerId)
  deriving Repr, DecidableEq

/-- Spawn specification for monsters added dynamically mid-combat (e.g., `INFESTED_POWER`). -/
structure SpawnMonsterSpec where
  modelId       : ModelId
  minHpBase     : Nat
  maxHpBase     : Nat
  minHpAsc      : Nat
  maxHpAsc      : Nat
  initialMoveId : String
  slotName                : String := ""
  shouldDisappearFromDoom : Bool := true
  deriving Repr, DecidableEq

inductive AfterDeathEffect where
  | spawnRolled (spec : SpawnMonsterSpec) (multiplayerFactor : Dec)
      (initialPower : Option (PowerInstance × Nat))
  | setMaxAndCurrentHp (target : CreatureId) (amount : Nat)
  | spawnPair (first second : SpawnMonsterSpec) (firstPowers : List (PowerInstance × Nat))
      (applier : CreatureId) (multiplayerFactor : Dec)
  | returnGold (player : PlayerId) (amount : Nat)
  | modifyCardEnergyCost (player : PlayerId) (card : CardInstanceId) (modifier : LocalCostModifier)
  | increaseCardDataNatAndRemovePower (player : PlayerId) (card : CardInstanceId)
      (deckVersion : Option CardInstanceId) (key : String) (delta : Nat)
      (powerOwner : CreatureId) (powerId : PowerInstanceId)
  | gainEnergy (player : PlayerId) (amount : Nat)
  | drawCards (player : PlayerId) (count : Nat)
  | enterReviveState (ownerId : CreatureId) (powerId : PowerInstanceId)
      (revivingKey : String) (followUp : Option String := none)
  | spawnMonsters (side : CombatSide) (specs : List SpawnMonsterSpec)
  | stunMonster (target : CreatureId) (followUp : Option String := none)
  | applyPower (target : CreatureId) (power : PowerInstance) (amount : Dec)
      (applier : Option CreatureId)
  | gainBlock (targetId : CreatureId) (amount : Dec) (props : ValueProp)
  | removePower (ownerId : CreatureId) (instId : PowerInstanceId)
  | updatePowerData (ownerId : CreatureId) (instId : PowerInstanceId) (patches : List (String × Option InternalVal))
  | setMonsterMove (ownerId : CreatureId) (moveId : String) (followUp : Option String := none)
  | returnStolenDeckCard (targetCid : CreatureId) (card : CardInstance)
  | damageLivingPlayers (amount : Dec) (props : ValueProp)
  deriving Repr, DecidableEq

inductive PreventDeathEffect where
  | consumePotionAndHealMaxHpPercent (pid : PlayerId) (slotIdx : Nat) (potionId : ModelId)
      (percent : Dec) (minHeal : Dec)
  | markRelicUsedAndHealMaxHpPercent (pid : PlayerId) (relic : ModelId) (usedKey : String)
      (percent : Dec) (minHeal : Dec)
  deriving Repr, DecidableEq

inductive ModifyPowerReceivedPostEffect where
  | decrementPower (ownerId : CreatureId) (instId : PowerInstanceId)
  | updateRelicData (owner : PlayerId) (relic : ModelId) (patches : List (String × Option InternalVal))
  deriving Repr, DecidableEq

inductive CurrentHpChangedEffect where
  | applyPowerById (targetId : CreatureId) (powerId : ModelId) (amount : Int)
      (powerType : PowerType := .buff) (allowNegative : Bool := false)
      (applier : Option CreatureId := some targetId)
      (stackType : PowerStackType := .counter)
  | updateRelicData (owner : PlayerId) (relic : ModelId) (patches : List (String × Option InternalVal))
  | setRelicCounter (owner : PlayerId) (relic : ModelId) (value : Int)
  deriving Repr, DecidableEq

inductive AfterDiedToDoomEffect where
  | heal (target : CreatureId) (amount : Dec)
  deriving Repr, DecidableEq

inductive CreatureAddedEffect where
  | setHpToOne (target : CreatureId)
  | applyPower (target : CreatureId) (power : PowerInstance) (amount : Dec) (applier : Option CreatureId := none)
  deriving Repr, DecidableEq

inductive AutoPhaseAction where
  | autoPlayCard (player : PlayerId) (card : CardInstanceId)
  | autoPlayDrawTop (player : PlayerId) (count : Nat)
  | autoPlayRandomHandAttack (player : PlayerId) (count : Nat)
  | autoPlayLowestCostHand (player : PlayerId) (count : Nat)
  | autoPlayLastTurnAttackDupe (player : PlayerId)
  | autoPlayWhisperingEarring (player : PlayerId) (maxCards : Nat)
  deriving Repr, DecidableEq

inductive AfterCardPlayedAutoPlay where
  | none
  | drawTop (count : Nat)
  | cloneForOwner (powerOwner : CreatureId) (powerId : PowerInstanceId) (recipient : PlayerId)
      (template : CardInstance) (pendingKey : String)

/-- One receipt group per damage call, ordered as in `AttackCommand.Results`. -/
structure AttackResolution where
  attacker : CreatureId
  props : ValueProp
  source : Option CardInstance
  targetSide : Option CombatSide
  receiptGroups : List (List DamageResult)

def AttackResolution.results (attack : AttackResolution) : List DamageResult :=
  attack.receiptGroups.flatten

def AttackResolution.firstUnblocked (attack : AttackResolution) (receiver : CreatureId) : Bool :=
  (attack.receiptGroups.findSome? fun group => group.find? (·.receiverId == receiver)).any
    (·.unblockedDamage != 0)

inductive AfterAttackEffect where
  | run (effect : HookEffect)
  | replaceReceiptGroups (groups : List (List DamageResult))
  | generate (recipient : PlayerId) (model : String) (count : Nat) (pile : PileType)

/-- Abstract model hook implementation matching virtual methods on `AbstractModel`. -/
structure HookBehavior where
  initPowerData : CombatState → Creature → InternalData → InternalData := fun _ _ d => d
  onModifyPowerData : PowerInstance → Int → InternalData := fun p _ => p.internalData
  onPowerAppliedAfflictAll : Option AfflictionInstance := none
  onPowerAppliedEnsurePower : Option (ModelId × Int × PowerType × PowerStackType × Bool) := none
  /-- `PowerModel.AfterApplied` card edits, run for a freshly installed instance. -/
  afterPowerApplied : ListenerCtx → CombatState → List CardUpgradeEffect := fun _ _ => []
  /-- `PowerModel.AfterApplied` power/card lifecycle edits, run inside `PowerCmd`. -/
  afterPowerAppliedEffects : ListenerCtx → CombatState → List PowerLifecycleEffect := fun _ _ => []
  /-- `PowerModel.AfterRemoved` card edits; the instance is already detached. -/
  afterPowerRemoved : ListenerCtx → CombatState → List CardUpgradeEffect := fun _ _ => []
  /-- `PowerModel.AfterRemoved` power/card lifecycle edits; the instance is already detached. -/
  afterPowerRemovedEffects : ListenerCtx → CombatState → List PowerLifecycleEffect := fun _ _ => []
  afterModifyBlockForPlay : ListenerCtx → CardPlay → List (String × Option InternalVal) := fun _ _ => []
  modifyAttackHitCount : ListenerCtx → Option CardInstance → Nat → Nat := fun _ _ count => count
  afterAttack : ListenerCtx → CombatState → AttackResolution → List AfterAttackEffect := fun _ _ _ => []
  modifyDamageAdditive :
    ListenerCtx → Option Creature → Dec → ValueProp → Option Creature → Option CardInstance → Option CardPlay → Dec :=
    fun _ _ _ _ _ _ _ => Dec.zero
  modifyDamageMultiplicative :
    ListenerCtx → Option Creature → Dec → ValueProp → Option Creature → Option CardInstance → Dec :=
    fun _ _ _ _ _ _ => Dec.one
  modifyDamageMultiplicativeForPlay :
    ListenerCtx → Option Creature → Dec → ValueProp → Option Creature → Option CardInstance → Option CardPlay → Dec :=
    fun _ _ _ _ _ _ _ => Dec.one
  modifyDamageMultiplicativeLate :
    ListenerCtx → Option Creature → Dec → ValueProp → Option Creature → Option CardInstance → Dec :=
    fun _ _ _ _ _ _ => Dec.one
  modifyDamageCap :
    ListenerCtx → Option Creature → ValueProp → Option Creature → Option CardInstance → Dec :=
    fun _ _ _ _ _ => Dec.maxDecimal
  modifyBlockAdditive :
    ListenerCtx → Creature → Dec → ValueProp → Option CardInstance → Option CardPlay → Dec :=
    fun _ _ _ _ _ _ => Dec.zero
  modifyBlockMultiplicative :
    ListenerCtx → Creature → Dec → ValueProp → Option CardInstance → Option CardPlay → Dec :=
    fun _ _ _ _ _ _ => Dec.one
  afterModifyingBlockAmount :
    ListenerCtx → Dec → Option CardInstance → Option CardPlay → List (String × Option InternalVal) :=
    fun _ _ _ _ => []
  modifyHpLostBeforeOsty :
    ListenerCtx → Creature → Dec → ValueProp → Option Creature → Option CardInstance → Dec :=
    fun _ _ amt _ _ _ => amt
  modifyHpLostBeforeOstyLate :
    ListenerCtx → Creature → Dec → ValueProp → Option Creature → Option CardInstance → Dec :=
    fun _ _ amt _ _ _ => amt
  modifyHpLostAfterOsty :
    ListenerCtx → CombatState → Creature → Dec → ValueProp → Option Creature → Option CardInstance → Dec :=
    fun _ _ _ amt _ _ _ => amt
  modifyHpLostAfterOstyLate :
    ListenerCtx → Creature → Dec → ValueProp → Option Creature → Option CardInstance → Dec :=
    fun _ _ amt _ _ _ => amt
  /-- A post-modifier `PowerCmd.Decrement`, executed only when this listener changes integer HP loss. -/
  afterModifyingHpLostAfterOsty : ListenerCtx → Option (CreatureId × PowerInstanceId) := fun _ => none
  modifyPreBlockDamageTarget :
    ListenerCtx → Creature → Option CreatureId → Dec → ValueProp → Option Creature → Option CreatureId :=
    fun _ _ cur _ _ _ => cur
  modifyUnblockedDamageTarget :
    ListenerCtx → CreatureId → Dec → ValueProp → Option Creature → CreatureId :=
    fun _ cur _ _ _ => cur
  modifyEnergyCostInCombat :
    ListenerCtx → CardInstance → Dec → Dec :=
    fun _ _ c => c
  modifyEnergyCostInCombatLate :
    ListenerCtx → CardInstance → Dec → Dec :=
    fun _ _ c => c
  modifyStarCost :
    ListenerCtx → CardInstance → Dec → Dec :=
    fun _ _ c => c
  modifyXValue : ListenerCtx → CardInstance → Nat → Nat := fun _ _ value => value
  modifyEnergyGain : ListenerCtx → Player → Dec → Dec := fun _ _ amount => amount
  modifyGoldGained : ListenerCtx → Player → Dec → Dec := fun _ _ amount => amount
  afterGoldGained : ListenerCtx → CombatState → Player → List HookEffect := fun _ _ _ => []
  shouldGainStars : ListenerCtx → Player → Nat → Bool := fun _ _ _ => true
  afterStarsGainedDamage : ListenerCtx → Player → Nat → Option (CreatureId × Dec) := fun _ _ _ => none
  afterStarsSpent : ListenerCtx → Player → Nat → List HookEffect := fun _ _ _ => []
  afterEnergySpent : ListenerCtx → CombatState → CardInstance → Nat → List HookEffect := fun _ _ _ _ => []
  modifyCardPlayCount : ListenerCtx → CombatState → CardInstance → TargetType → CardPlay → Int → Int :=
    fun _ _ _ _ _ count => count
  afterModifyingCardPlayCount : ListenerCtx → CardInstance → List HookEffect := fun _ _ => []
  captureBeforeCardPlayed : ListenerCtx → CombatState → CardInstance → Option Int := fun _ _ _ => none
  beforeCardPlayed : ListenerCtx → CombatState → CardInstance → CardPlay → List HookEffect := fun _ _ _ _ => []
  afterCardPlayed : ListenerCtx → CombatState → CardInstance → CardPlay → List HookEffect := fun _ _ _ _ => []
  afterCardPlayedPile : ListenerCtx → CombatState → CardInstance → CardPlay → List CardPileHookStep :=
    fun _ _ _ _ => []
  /-- Requests the source-derived Upgrade command on the actual played instance. -/
  afterCardPlayedUpgrade : ListenerCtx → CardInstance → Bool := fun _ _ => false
  /-- Ordinary after-play listener that awaits a nested batch from the top of the draw pile.
      Evaluated by the resumable card executor before advancing to the next listener. -/
  afterCardPlayedAutoPlayTop : ListenerCtx → CombatState → CardInstance → CardPlay → Except String Nat :=
    fun _ _ _ _ => .ok 0
  afterCardPlayedAutoPlay : ListenerCtx → CombatState → CardInstance → CardPlay → Except String AfterCardPlayedAutoPlay :=
    fun _ _ _ _ => .ok .none
  afterCardPlayedLate : ListenerCtx → CombatState → CardInstance → CardPlay → List HookEffect := fun _ _ _ _ => []
  beforePotionUsed : ListenerCtx → CombatState → PlayerId → PotionInstance → Option CreatureId → List HookEffect :=
    fun _ _ _ _ _ => []
  afterPotionUsed : ListenerCtx → CombatState → PlayerId → PotionInstance → Option CreatureId → List HookEffect :=
    fun _ _ _ _ _ => []
  shouldProcurePotion : ListenerCtx → CombatState → PotionInstance → Player → Bool := fun _ _ _ _ => true
  afterPotionProcured : ListenerCtx → CombatState → PlayerId → PotionInstance → List HookEffect :=
    fun _ _ _ _ => []
  afterPotionDiscarded : ListenerCtx → CombatState → PlayerId → PotionInstance → List HookEffect :=
    fun _ _ _ _ => []
  cardIsPlayable : CombatState → CardInstance → Bool := fun _ _ => true
  cardTargetType : CombatState → CardInstance → TargetType := fun _ c => c.targetType
  tryModifyKeywordsInCombat : ListenerCtx → CombatState → CardInstance → List CardKeyword := fun _ _ _ => []
  getCardPlayResultLocation : CombatState → CardPlay → CombatState × CardPlay := fun cs play => (cs, play)
  modifyCardPlayResultLocation : ListenerCtx → Player → CardInstance → CardPlay →
    PileType × CardPilePosition := fun _ _ _ play => (play.resultPile, play.resultPosition)
  afterModifyingCardPlayResultLocation : ListenerCtx → List HookEffect := fun _ => []
  modifyOrbValue : ListenerCtx → Player → OrbKind → Dec → Dec := fun _ _ _ amount => amount
  modifyOrbPassiveTriggerCount : ListenerCtx → Player → OrbInstance → Int → Int := fun _ _ _ count => count
  afterOrbEvokedDamage : ListenerCtx → CombatState → Player → OrbInstance → List CreatureId →
    Option (CreatureId × List CreatureId × Dec) := fun _ _ _ _ _ => none
  /-- `AfterOrbChanneled` effects supported at the orb command boundary: update
      the listening relic's counter, then optionally deal unpowered enemy damage. -/
  afterOrbChanneledRelic : ListenerCtx → CombatState → PlayerId → OrbInstance →
    Option (Int × Dec) := fun _ _ _ _ => none
  modifyHandDraw : ListenerCtx → Player → Dec → Dec := fun _ _ count => count
  modifyHandDrawLate : ListenerCtx → Player → Dec → Dec := fun _ _ count => count
  afterModifyingHandDraw : ListenerCtx → CombatState → List HookEffect := fun _ _ => []
  modifyMaxEnergy : ListenerCtx → Player → Dec → Dec := fun _ _ amount => amount
  afterEnergyReset : ListenerCtx → Player → List HookEffect := fun _ _ => []
  afterEnergyResetLate : ListenerCtx → Player → List HookEffect := fun _ _ => []
  beforeHandDraw : ListenerCtx → CombatState → Player → List BeforeHandDrawEffect := fun _ _ _ => []
  afterPlayerTurnStart : ListenerCtx → CombatState → Player → Except String (List HookEffect) :=
    fun _ _ _ => pure []
  afterPlayerTurnStartPile : ListenerCtx → CombatState → Player → List CardPileHookStep :=
    fun _ _ _ => []
  afterPlayerTurnStartChoice : ListenerCtx → CombatState → Player → List TurnStartChoiceEffect :=
    fun _ _ _ => []
  afterPlayerTurnStartLate : ListenerCtx → CombatState → Player → Except String (List HookEffect) :=
    fun _ _ _ => pure []
  afterAutoPrePlayEarly : ListenerCtx → CombatState → Player → List AutoPhaseAction := fun _ _ _ => []
  afterAutoPrePlay : ListenerCtx → CombatState → Player → List AutoPhaseAction := fun _ _ _ => []
  afterAutoPrePlayLate : ListenerCtx → CombatState → Player → List AutoPhaseAction := fun _ _ _ => []
  afterAutoPostPlay : ListenerCtx → CombatState → Player → List AutoPhaseAction := fun _ _ _ => []
  afterCardEnteredCombat : ListenerCtx → CombatState → CardInstance → Bool → List HookEffect := fun _ _ _ _ => []
  afterCardGenerated : ListenerCtx → CardInstance → Option Player → List HookEffect := fun _ _ _ => []
  afterCardGeneratedPile : ListenerCtx → CombatState → CardInstance → Option Player → List CardGeneratedPileStep :=
    fun _ _ _ _ => []
  afterShuffle : ListenerCtx → Player → List ShuffleHookEffect := fun _ _ => []
  afterCardDrawn : ListenerCtx → CombatState → CardInstance → Bool → List HookEffect := fun _ _ _ _ => []
  afterCardDrawnPile : ListenerCtx → CombatState → CardInstance → Bool → List CardPileHookStep :=
    fun _ _ _ _ => []
  /-- `Hook.AfterCardDrawnEarly` autoplay decision (`HellraiserPower`): returns
      `(powerOwner, powerId, dataPatches, shouldAutoPlay)` when matching. -/
  afterCardDrawnEarlyAutoPlay :
    ListenerCtx → CombatState → CardInstance → Bool →
      Option (CreatureId × PowerInstanceId × List (String × Option InternalVal) × Bool) :=
    fun _ _ _ _ => none
  hasInteractiveDrawHook : Bool := false
  hasInteractiveShuffleHook : Bool := false
  afterHandEmptied : ListenerCtx → CombatState → Player → List CardPileHookStep := fun _ _ _ => []
  afterCardDiscarded : ListenerCtx → CombatState → CardInstance → List HookEffect := fun _ _ _ => []
  afterCardExhausted : ListenerCtx → CombatState → CardInstance → Bool → List HookEffect := fun _ _ _ _ => []
  afterCardExhaustedPile : ListenerCtx → CombatState → CardInstance → Bool → List CardPileHookStep :=
    fun _ _ _ _ => []
  hasTurnEndInHandEffect : Bool := false
  onTurnEndInHand : CombatState → CardInstance → List HookEffect := fun _ _ => []
  beforePowerAmountChanged :
    ListenerCtx → PowerInstance → Dec → Creature → Option Creature → Option CardInstance →
      List (String × Option InternalVal) :=
    fun _ _ _ _ _ _ => []
  afterPowerAmountChanged :
    ListenerCtx → PowerInstance → Dec → Creature → Option Creature → Option CardInstance →
      List (String × Option InternalVal) :=
    fun _ _ _ _ _ _ => []
  afterPowerAmountChangedReactions :
    ListenerCtx → CombatState → PowerInstance → Dec → Creature → Option Creature →
      List PowerAmountReaction :=
    fun _ _ _ _ _ _ => []
  afterBlockGained :
    ListenerCtx → CombatState → Creature → Dec → ValueProp → Option CardInstance →
      List BlockGainedEffect :=
    fun _ _ _ _ _ _ => []
  modifyPowerAmountGivenAdditive :
    ListenerCtx → PowerInstance → Option Creature → Dec → Creature → Dec :=
    fun _ _ _ _ _ => Dec.zero
  modifyPowerAmountGivenMultiplicative :
    ListenerCtx → PowerInstance → Option Creature → Dec → Creature → Option CardInstance → Dec :=
    fun _ _ _ _ _ _ => Dec.one
  tryModifyPowerAmountReceived :
    ListenerCtx → PowerInstance → Creature → Dec → Option Creature → Bool × Dec :=
    fun _ _ _ amt _ => (false, amt)
  afterModifyingPowerAmountReceived :
    ListenerCtx → PowerInstance → Option ModifyPowerReceivedPostEffect :=
    fun _ _ => none
  shouldPlay : ListenerCtx → CombatState → CardInstance → AutoPlayType → Bool := fun _ _ _ _ => true
  shouldDie : ListenerCtx → Creature → Bool := fun _ _ => true
  shouldDieLate : ListenerCtx → Creature → Bool := fun _ _ => true
  shouldClearBlock : ListenerCtx → Creature → Bool := fun _ _ => true
  afterPreventingBlockClear : ListenerCtx → Creature → Option Nat := fun _ _ => none
  shouldDraw : ListenerCtx → Player → Bool → Bool := fun _ _ _ => true
  shouldEtherealTrigger : ListenerCtx → CardInstance → Bool := fun _ _ => true
  shouldFlush : ListenerCtx → Player → Bool := fun _ _ => true
  shouldStopCombatFromEnding : ListenerCtx → Bool := fun _ => false
  shouldTakeExtraTurnEarly : ListenerCtx → CombatState → Player → Bool := fun _ _ _ => false
  shouldTakeExtraTurn : ListenerCtx → Player → Bool := fun _ _ => false
  shouldPayExcessEnergyCostWithStars : ListenerCtx → Player → Bool := fun _ _ => false
  shouldAllowHitting : ListenerCtx → Creature → Bool := fun _ _ => true
  shouldPlayerResetEnergy : ListenerCtx → Player → Bool := fun _ _ => true
  shouldCreatureBeRemovedFromCombatAfterDeath : ListenerCtx → Creature → Bool := fun _ _ => true
  shouldPowerBeRemovedOnDeath : ListenerCtx → PowerInstance → Bool := fun _ _ => true
  shouldOtherPowerBeRemovedOnDeath : ListenerCtx → PowerInstance → Bool := fun _ _ => true
  shouldOwnerDeathTriggerFatal : ListenerCtx → CombatState → Bool := fun _ _ => true
  afterCombatRoomEntered : ListenerCtx → CombatState → List HookEffect := fun _ _ => []
  beforeCombatStart : ListenerCtx → CombatState → List HookEffect := fun _ _ => []
  beforeCombatStartPile : ListenerCtx → CombatState → List CardPileHookStep := fun _ _ => []
  beforeCombatStartLate : ListenerCtx → CombatState → List HookEffect := fun _ _ => []
  afterCreatureAddedToCombat : ListenerCtx → CombatState → Creature → List CreatureAddedEffect := fun _ _ _ => []
  afterCombatEnd : ListenerCtx → CombatState → List HookEffect := fun _ _ => []
  afterCombatVictoryEarly : ListenerCtx → CombatState → List HookEffect := fun _ _ => []
  afterCombatVictory : ListenerCtx → CombatState → List HookEffect := fun _ _ => []
  beforeSideTurnStart : ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect :=
    fun _ _ _ _ => []
  beforeSideTurnStartPile : ListenerCtx → CombatState → CombatSide → List CreatureId → List CardPileHookStep :=
    fun _ _ _ _ => []
  afterBlockCleared : ListenerCtx → CombatState → Creature → List HookEffect := fun _ _ _ => []
  afterSideTurnStart : ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect :=
    fun _ _ _ _ => []
  afterSideTurnStartPile : ListenerCtx → CombatState → CombatSide → List CreatureId → List CardPileHookStep :=
    fun _ _ _ _ => []
  afterSideTurnStartLate : ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect :=
    fun _ _ _ _ => []
  beforeSideTurnEndVeryEarly : ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect :=
    fun _ _ _ _ => []
  beforeSideTurnEndEarly : ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect :=
    fun _ _ _ _ => []
  beforeSideTurnEndEarlyExhaustHand : ListenerCtx → CombatState → CombatSide → List CreatureId → List PlayerId :=
    fun _ _ _ _ => []
  beforeSideTurnEnd : ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect :=
    fun _ _ _ _ => []
  beforeFlush : ListenerCtx → CombatState → Player → List HookEffect := fun _ _ _ => []
  afterSideTurnEnd : ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect :=
    fun _ _ _ _ => []
  afterSideTurnEndPile : ListenerCtx → CombatState → CombatSide → List CreatureId → List CardPileHookStep :=
    fun _ _ _ _ => []
  afterSideTurnEndLate : ListenerCtx → CombatState → CombatSide → List CreatureId → List HookEffect :=
    fun _ _ _ _ => []
  beforeDamageReceived : ListenerCtx → CombatState → Creature → Dec → ValueProp → Option Creature → List HookEffect :=
    fun _ _ _ _ _ _ => []
  /-- Negative `AfterCurrentHpChanged` reaction: dealer and amount of an unpowered hit that bypasses block. -/
  afterHpLostDamageEnemies : ListenerCtx → CombatState → Creature → Nat → Option (CreatureId × Dec) :=
    fun _ _ _ _ => none
  afterDamageReceived : ListenerCtx → CombatState → DamageResult → Option CreatureId →
    Option CardInstance → List DamageReceivedEffect := fun _ _ _ _ _ => []
  afterDamageGiven : ListenerCtx → CombatState → DamageResult → Option CreatureId →
    Option CardInstance → Option DamageGivenEffect := fun _ _ _ _ _ => none
  afterDeath : ListenerCtx → CombatState → Creature → Bool → Bool → List AfterDeathEffect := fun _ _ _ _ _ => []
  afterDiedToDoom : ListenerCtx → CombatState → List (Creature × Bool) → List AfterDiedToDoomEffect :=
    fun _ _ _ => []
  afterCurrentHpChanged : ListenerCtx → CombatState → Creature → Dec → List CurrentHpChangedEffect :=
    fun _ _ _ _ => []
  afterPreventingDeath : ListenerCtx → CombatState → Creature → Option PreventDeathEffect := fun _ _ _ => none
  afterTakingExtraTurn : ListenerCtx → Player → List HookEffect := fun _ _ => []
  afterBlockBroken : ListenerCtx → Creature → Option Creature → Option BlockBrokenEffect :=
    fun _ _ _ => none
  afterArrowShot : ListenerCtx → CombatState → Player → Option Nat → Option CardInstance →
    List HookEffect := fun _ _ _ _ _ => []
  afterArrowImpaled : ListenerCtx → Player → List HookEffect := fun _ _ => []
  afterArrowDislodged : ListenerCtx → Player → Option CreatureId → Option CardInstance →
    Option ArrowDislodgeEffect := fun _ _ _ _ => none
  /-- Optional card constructor for `ModelCategory.card` entries (`ownerId → instanceId → CardInstance`). -/
  instantiateCard : Option (PlayerId → CardInstanceId → CardInstance) := none
  /-- Optional upgrade table entry `(maxUpgradeLevel, upgradeOps)` for `ModelCategory.card` entries. -/
  cardUpgradeSpec : Option (Nat × Option (List UpgradeInstruction)) := none
  /-- True iff the card's `VisualCardPool.IsColorless` is true. -/
  isColorlessCard : Bool := false

def HookBehavior.neutral : HookBehavior := {}

abbrev BehaviorRegistry := ModelId → HookBehavior

def makeCardFromReg (reg : BehaviorRegistry) (entry : String) (owner : PlayerId)
    (id : CardInstanceId) : Option CardInstance :=
  (reg (ModelId.mkCard entry)).instantiateCard.map (· owner id)

def upgradeSpecFromReg (reg : BehaviorRegistry) : CardUpgradeLookup :=
  fun entry => (reg (ModelId.mkCard entry)).cardUpgradeSpec

end Sts2Model.Hook
