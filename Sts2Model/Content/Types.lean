/-
  Unified declarative content definitions for Cards (`CardDef`), Potions (`PotionDef`),
  and Monsters (`MonsterDef`), plus reusable `EffectM` builders and power templates.
-/
import Sts2Model.Combat.CardExec

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Combat
open Sts2Model.Mechanics

/-- Unified card definition: static metadata, constructor defaults, upgrade spec,
    resumable `onPlay` effect, and card-instance hooks. -/
structure CardDef where
  id                  : String
  className           : String
  baseCost            : Int
  costsX              : Bool := false
  baseStarCost        : Int := -1
  hasStarCostX        : Bool := false
  cardType            : CardType
  rarity              : CardRarity
  targetType          : TargetType
  keywords            : List CardKeyword := []
  tags                : List CardTag := []
  baseDamage          : Dec := Dec.zero
  baseBlock           : Dec := Dec.zero
  gainsBlock          : Bool := false
  maxUpgradeLevel     : Nat := 1
  upgradeOps          : Option (List UpgradeInstruction) := some []
  inheritsEmptyOnPlay : Bool := false
  unknownPointQuest   : Option UnknownPointQuest := none
  restSiteHatchRelic  : Option ModelId := none
  forcedEventQuest    : Option ForcedEventQuest := none
  spoilsMapQuest      : Option SpoilsMapQuest := none
  onPlay              : Option (Bool → CardPlaySpec) := none
  hooks               : Option (CombatState → HookBehavior) := none

/-- Construct a canonical runtime `CardInstance` from a unified `CardDef`. -/
def CardDef.instantiate (d : CardDef) (owner : PlayerId) (id : CardInstanceId) : CardInstance :=
  { instanceId := id
  , modelId := ModelId.mkCard d.id
  , ownerId := owner
  , cardType := d.cardType
  , rarity := d.rarity
  , targetType := d.targetType
  , keywords := d.keywords
  , tags := d.tags
  , energyCost := CardEnergyCost.mkCanonical d.baseCost d.costsX
  , baseStarCost := d.baseStarCost
  , hasStarCostX := d.hasStarCostX
  , baseDamage := d.baseDamage
  , baseBlock := d.baseBlock
  , gainsBlock := d.gainsBlock
  , unknownPointQuest := d.unknownPointQuest
  , restSiteHatchRelic := d.restSiteHatchRelic
  , forcedEventQuest := d.forcedEventQuest
  , spoilsMapQuest := d.spoilsMapQuest }

/-- Unified potion definition combining model ID and executable `PotionProgram`. -/
structure PotionDef where
  id      : String
  program : PotionProgram

/-- Kernel-decidable branch conditions for declarative `MonsterNodeDef` state machines. -/
inductive MonsterBranchCond where
  | dreadMode
  | slotEq (slot : String)
  | hasPower (powerEntry : String)
  | powerDataBool (powerEntry : String) (key : String)
  | livingTeammatesLe (maxCount : Nat)
  | hpBelowHalf
  | movesPerformedGe (count : Nat)
  | escalationLt (count : Nat)
  | freeEnemySlot (slots : List String)
  | noTeammateNextMove (moveId : String)
  deriving Repr, DecidableEq

def MonsterBranchCond.eval (cs : CombatState) (owner : Creature) : MonsterBranchCond → Bool
  | .dreadMode => cs.isDread
  | .slotEq slot => owner.monster.any (·.slotName == slot)
  | .hasPower entry => owner.hasPower (ModelId.mkPower entry)
  | .powerDataBool entry key => (owner.getPower (ModelId.mkPower entry)).any (·.internalData.getBoolD key false)
  | .hpBelowHalf => owner.currentHp < owner.maxHp / 2
  | .livingTeammatesLe maxCount => ((cs.getTeammatesOf owner.side).filter Creature.isAlive).length ≤ maxCount
  | .movesPerformedGe count => owner.monster.any (fun m => m.movesPerformed ≥ count)
  | .escalationLt count => owner.monster.any (fun m => m.escalation < count)
  | .freeEnemySlot slots => slots.any fun slot =>
      !cs.enemies.any (fun c => c.isAlive && c.monster.any (·.slotName == slot))
  | .noTeammateNextMove moveId =>
      !(cs.getTeammatesOf owner.side).any fun c =>
        c.id != owner.id && c.isAlive && c.monster.any fun m =>
          (if m.nextMoveId == "" then m.currentMoveId else m.nextMoveId) == moveId

/-- A declarative pair of non-negative rational weights compiled to single precision. -/
structure DynamicMonsterBranch where
  target : RandomBranchTarget
  conditions : List MonsterBranchCond
  weight : Nat × Nat
  otherwiseWeight : Nat × Nat := (0, 1)
  deriving Repr, DecidableEq

def DynamicMonsterBranch.weightFor (branch : DynamicMonsterBranch)
    (cs : CombatState) (owner : Creature) : Float32 :=
  let (num, den) := if branch.conditions.all (MonsterBranchCond.eval cs owner)
    then branch.weight else branch.otherwiseWeight
  num.toFloat32 / den.toFloat32

/-- Structural node definition for a monster AI state machine. -/
structure MonsterNodeDef where
  id                  : String
  followUpId          : String := ""
  isRandomBranch      : Bool := false
  randomTargets       : List (String × Nat) := []
  randomBranches      : List RandomBranchTarget := []
  dynamicBranches     : List DynamicMonsterBranch := []
  isConditionalBranch : Bool := false
  slotBranches        : List (String × String) := []
  condBranches        : List (MonsterBranchCond × String) := []
  fallbackId          : String := ""
  mustPerformOnce     : Bool := false
  deriving Repr, DecidableEq

/-- Unified monster definition combining AI state machine, moves, and room-entry setup. -/
structure MonsterDef where
  id                      : String
  initialStateId          : String
  startEmpty              : Bool := false
  shouldDisappearFromDoom : Bool := true
  nodes                   : List MonsterNodeDef
  moves                   : List MonsterMove
  afterAddedToRoom        : EffectM Unit := pure ()
  preRollMoves            : Bool := false

def MonsterDef.toBlueprint (m : MonsterDef) : MonsterBlueprint :=
  let initId := if m.startEmpty then "" else m.initialStateId
  { modelId := ModelId.mkMonster m.id
  , stateMachine :=
      { initialStateId := initId
      , currentStateId := initId
      , nodes := fun sid =>
          match m.nodes.find? (·.id == sid) with
          | none => none
          | some n =>
              let kind : MonsterStateKind :=
                if n.isConditionalBranch then
                  let branches :=
                    (n.slotBranches.map fun (slot, tid) => fun _ owner => (owner.monster.any (·.slotName == slot), tid)) ++
                    (n.condBranches.map fun (cond, tid) => fun cs owner => (cond.eval cs owner, tid))
                  .conditionalBranch branches n.fallbackId
                else if !n.dynamicBranches.isEmpty then
                  .dynamicRandomBranch (n.dynamicBranches.map fun branch => (branch.target, branch.weightFor))
                else if n.isRandomBranch then
                  let targets :=
                    if !n.randomBranches.isEmpty then n.randomBranches
                    else n.randomTargets.map fun (tid, w) => { stateId := tid, weight := w }
                  .randomBranch targets
                else .move n.followUpId true n.mustPerformOnce
              some { id := n.id, kind := kind, shouldAppearInLogs :=
                !n.isRandomBranch && !n.isConditionalBranch && n.dynamicBranches.isEmpty } }
  , moveEffects := fun mid => m.moves.find? (·.moveId == mid)
  , afterAddedToRoom := m.afterAddedToRoom
  , shouldDisappearFromDoom := m.shouldDisappearFromDoom
  , preRollMoves := m.preRollMoves || m.nodes.any (!·.dynamicBranches.isEmpty) }

/-- Pure kernel-decidable structural well-formedness check for `MonsterDef`. -/
def monsterDefWellFormed (m : MonsterDef) : Bool :=
  let hasNode (sid : String) : Bool := m.nodes.any (·.id == sid)
  let hasMove (mid : String) : Bool := m.moves.any (·.moveId == mid)
  !m.id.isEmpty && !m.initialStateId.isEmpty && hasNode m.initialStateId &&
  m.nodes.all fun n =>
    if n.isConditionalBranch then
      let targets := n.slotBranches.map Prod.snd ++ n.condBranches.map Prod.snd
      !targets.isEmpty && targets.all hasNode && hasNode n.fallbackId
    else if !n.dynamicBranches.isEmpty then
      n.dynamicBranches.all fun b =>
        hasNode b.target.stateId && b.weight.2 > 0 && b.otherwiseWeight.2 > 0
    else if n.isRandomBranch then
      let targets :=
        if !n.randomBranches.isEmpty then n.randomBranches.map (fun t => (t.stateId, t.weight))
        else n.randomTargets
      !targets.isEmpty && targets.all (fun (tid, w) => hasNode tid && w > 0)
    else
      hasMove n.id && (n.followUpId.isEmpty || hasNode n.followUpId)

-- ============================================================================
-- Canonical Power Templates
-- ============================================================================

@[inline] def mkGenPower (entry : String) (pType : PowerType) (sType : PowerStackType)
    (iType : PowerInstanceType) (allowNeg : Bool) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower entry, ownerId := 0
  , powerType := pType, stackType := sType, instanceType := iType
  , allowNegative := allowNeg, amount := 1 }

def mkStrengthPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "STRENGTH_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .counter, allowNegative := true, amount := amt }

def mkDexterityPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "DEXTERITY_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .counter, allowNegative := true, amount := amt }

def mkVulnerablePower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "VULNERABLE_POWER", ownerId := ownerId
  , powerType := .debuff, stackType := .counter, allowNegative := false, amount := amt }

def mkWeakPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "WEAK_POWER", ownerId := ownerId
  , powerType := .debuff, stackType := .counter, allowNegative := false, amount := amt }

def mkFrailPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "FRAIL_POWER", ownerId := ownerId
  , powerType := .debuff, stackType := .counter, allowNegative := false, amount := amt }

def mkArtifactPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "ARTIFACT_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .counter, allowNegative := false, amount := amt }

def mkIntangiblePower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "INTANGIBLE_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .counter, allowNegative := false, amount := amt }

def mkBarricadePower (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "BARRICADE_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .single, allowNegative := false, amount := 1 }

def mkPoisonPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "POISON_POWER", ownerId := ownerId
  , powerType := .debuff, stackType := .counter, allowNegative := false, amount := amt }

def mkFocusPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "FOCUS_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .counter, allowNegative := true, amount := amt }

def mkDoomPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "DOOM_POWER", ownerId := ownerId
  , powerType := .debuff, stackType := .counter, allowNegative := false, amount := amt }

def mkThornsPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "THORNS_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .counter, allowNegative := false, amount := amt }

def mkPlatingPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "PLATING_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .counter, allowNegative := false, amount := amt }

def mkRitualPower (amt : Int) (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "RITUAL_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .counter, allowNegative := false, amount := amt }

def mkMinionPower (ownerId : CreatureId := 0) : PowerInstance :=
  { instanceId := 0, modelId := ModelId.mkPower "MINION_POWER", ownerId := ownerId
  , powerType := .buff, stackType := .single, allowNegative := false
  , ownerIsSecondaryEnemy := true, amount := 1 }

-- ============================================================================
-- Concise EffectM Builders for Content Tables
-- ============================================================================

def emptyPlaySpec : Bool → CardPlaySpec := fun _ => { effect := pure () }

def effSpec (mk : Bool → EffectM Unit) : Bool → CardPlaySpec :=
  fun up => { effect := mk up }

def constSpec (eff : EffectM Unit) : Bool → CardPlaySpec :=
  fun _ => { effect := eff }

def histSpec (req : CombatState → PlayerId → Bool) (mk : Bool → EffectM Unit) :
    Bool → CardPlaySpec :=
  fun up => { effect := mk up, requiresHistory := req }

@[inline] def simplePlay (mk : Nat → EffectM Unit) (base upgraded : Nat) : Bool → CardPlaySpec :=
  fun up => { effect := mk (if up then upgraded else base) }

def simpleAttack (tgt : EffectTarget) (base upgraded : Nat) (hits : Nat := 1) :
    Bool → CardPlaySpec :=
  simplePlay (fun n => EffectM.attack tgt (Dec.ofNat n) hits) base upgraded

def simpleBlock (base upgraded : Nat) : Bool → CardPlaySpec :=
  simplePlay (fun n => EffectM.gainBlock .self (Dec.ofNat n)) base upgraded

def simpleShot (base upgraded : Nat) : Bool → CardPlaySpec :=
  simplePlay (fun n => EffectM.shootArrow .chosenTarget (Dec.ofNat n)) base upgraded

def energyXAttack (tgt : EffectTarget) (base upgraded : Nat)
    (doubleAt : Option Nat := none) : Bool → CardPlaySpec :=
  simplePlay (fun n => do
    let hits ← EffectM.evalEnergyX 0 doubleAt
    EffectM.attack tgt (Dec.ofNat n) hits) base upgraded

def repeatFromHistorySpec (tgt : EffectTarget) (query : HistoryCount)
    (base upgraded : Nat) (offset : Nat := 0) : Bool → CardPlaySpec :=
  histSpec (fun _ _ => true) (fun up => do
    let n := if up then upgraded else base
    let hits := (← EffectM.getHistoryCount query) + offset
    EffectM.attack tgt (Dec.ofNat n) hits)

def historyAttackSpec (query : HistoryCount) (base extra upBase upExtra : Nat) :
    Bool → CardPlaySpec :=
  histSpec (fun _ _ => true) (fun up => do
    let b := if up then upBase else base
    let e := if up then upExtra else extra
    let c ← EffectM.getHistoryCount query
    EffectM.attack .chosenTarget (Dec.ofNat (b + e * c)) 1)

def attackFollowUpSpec (base upgraded : Nat)
    (onHit : Bool → List DamageResult → EffectM Unit)
    (req : CombatState → PlayerId → Bool := fun _ _ => false) :
    Bool → CardPlaySpec :=
  histSpec req (fun up => do
    let n := if up then upgraded else base
    if let some results ← EffectM.attackWithResults .chosenTarget (Dec.ofNat n) then
      onHit up results)

def findInDrawSpec (filter : CardChoiceFilter) : Bool → CardPlaySpec :=
  constSpec (EffectM.moveFromCombatPile .draw .hand filter)

def ostyAttackFixedSpec (tgt : EffectTarget) (base upgraded : Nat) : Bool → CardPlaySpec :=
  simplePlay (fun n => do
    let _ ← EffectM.attackFromOsty tgt (Dec.ofNat n)
    pure ()) base upgraded

end Sts2Model.Content
