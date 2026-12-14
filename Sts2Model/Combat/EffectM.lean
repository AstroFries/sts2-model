/-
  First-class EffectM resumption monad and headless combat primitives
  (zero Content imports, zero UI/animation dependencies).
-/
import Sts2Model.Catalog.TemporaryPowers
import Sts2Model.Multiplayer.ActionQueueSet
import Sts2Model.Model.History
import Sts2Model.Command.AttackCommand
import Sts2Model.Command.PowerCmd
import Sts2Model.Command.OrbCmd
import Sts2Model.Mechanics.Regent
import Sts2Model.Mechanics.Necrobinder
import Sts2Model.Mechanics.Fool
import Sts2Model.Mechanics.Melody
import Sts2Model.Combat.MonsterAI
import Sts2Model.Combat.TurnLoop

namespace Sts2Model.Combat

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Mechanics
open Sts2Model.Multiplayer

/-- Abstract target selector evaluated at effect execution time. -/
inductive EffectTarget where
  | self
  | chosenTarget
  | ownOsty
  | livingChosenTarget
  | allEnemies
  | randomEnemy
  | lowestHpEnemy
  | allAllies
  | livingTeammates
  | livingTeammatePlayers
  | firstLivingPlayer
  | allNonPetCreatures
  | player (pid : PlayerId)
  | creature (cid : CreatureId)
  deriving Repr, DecidableEq, Inhabited

/-- Explicit state-delta fallback for unmodeled/long-tail cards, relics, or events
    during counterfactual partial replay. -/
structure OpaqueStateDelta where
  label        : String := "opaque"
  hpDeltas     : List (CreatureId × Int) := []
  blockDeltas  : List (CreatureId × Int) := []
  powerDeltas  : List (CreatureId × ModelId × Int) := []
  energyDeltas : List (PlayerId × Int) := []
  starsDeltas  : List (PlayerId × Int) := []
  deriving Repr, DecidableEq, Inhabited

inductive HistoryCount where
  | generated (model : Option ModelId := none)
  | draws
  | extraDrawsThisTurn
  | finishedPlays
  | orbChannels (kind : OrbKind)
  | ownFinishedThisTurn (kind : Option CardType := none)
  | ownEtherealFinishes
  | melodiesThisTurn
  | priorEnergySpentThisTurn
  | starsGainedThisTurn
  | ownUnblockedDamageHits
  | ostyAttacksThisTurn
  deriving Repr, DecidableEq

def HistoryCount.eval (cs : CombatState) (pid : Option PlayerId) (query : HistoryCount)
    (source : Option CardInstance := none) : Nat :=
  match query with
  | .generated model => pid.elim 0 (fun owner => cs.countGeneratedCards owner model)
  | .draws =>
      cs.history.countP fun
        | .cardDrawn _ owner _ _ _ => pid == some owner
        | _ => false
  | .extraDrawsThisTurn =>
      cs.history.countP fun
        | .cardDrawn turn owner _ opening _ => !opening && pid == some owner && cs.matchesTurnStamp turn
        | _ => false
  | .finishedPlays =>
      cs.history.countP fun
        | .cardPlayFinished .. => true
        | _ => false
  | .orbChannels kind =>
      cs.history.countP fun
        | .orbChanneled _ _ owner recorded => pid == some owner && recorded == kind
        | _ => false
  | .ownFinishedThisTurn kind =>
      cs.history.countP fun
        | .cardPlayFinished turn play _ recorded _ =>
            pid == some play.playerId && kind.all (· == recorded) && cs.matchesTurnStamp turn
        | _ => false
  | .ownEtherealFinishes =>
      cs.history.countP fun
        | .cardPlayFinished _ play _ _ ethereal => ethereal && pid == some play.playerId
        | _ => false
  | .melodiesThisTurn => pid.elim 0 (Sts2Model.Mechanics.melodiesThisTurn cs)
  | .priorEnergySpentThisTurn =>
      source.elim 0 fun card =>
        let (total, current) := cs.history.foldl (fun (total, openPayment) entry =>
          match entry with
          | .energySpent turn owner amount =>
              (if pid == some owner && cs.matchesTurnStamp turn then total + amount else total, openPayment)
          | .cardPlayStarted turn play _ =>
              if pid == some play.playerId && play.cardId == card.instanceId && cs.matchesTurnStamp turn
              then (total, play.energySpent) else (total, openPayment)
          | .cardPlayFinished turn play _ _ _ =>
              if pid == some play.playerId && play.cardId == card.instanceId && cs.matchesTurnStamp turn
              then (total, 0) else (total, openPayment)
          | _ => (total, openPayment)) (0, 0)
        total - current
  | .starsGainedThisTurn =>
      cs.history.foldl (fun total entry =>
        match entry with
        | .starsModified turn owner delta =>
            if delta > 0 && pid == some owner && cs.matchesTurnStamp turn then total + delta.toNat else total
        | _ => total) 0
  | .ownUnblockedDamageHits =>
      ((pid.bind cs.findPlayer).map (·.creatureId)).elim 0 fun owner =>
        cs.history.countP fun
          | .damageDealt _ _ result => result.receiverId == owner && result.unblockedDamage > 0
          | _ => false
  | .ostyAttacksThisTurn =>
      (pid.bind (findOsty cs)).elim 0 fun osty =>
        cs.history.countP fun
          | .creatureAttacked turn attacker => attacker == osty.id && cs.matchesTurnStamp turn
          | _ => false

/-- Existence queries over original events, independent of the current contents of piles or powers. -/
inductive TurnOccurrence where
  | ownCardExhausted
  | ownPowerApplied (power : ModelId)
  | ownHpLoss
  deriving Repr, DecidableEq

def TurnOccurrence.eval (cs : CombatState) (actor : CreatureId) : TurnOccurrence → Bool
  | .ownCardExhausted => cs.history.any fun
      | .cardExhausted turn owner _ => actor == owner && cs.matchesTurnStamp turn
      | _ => false
  | .ownPowerApplied model => cs.history.any fun
      | .powerReceived turn power _ applier _ =>
          model == power && applier == some actor && cs.matchesTurnStamp turn
      | _ => false
  | .ownHpLoss => cs.history.any fun
      | .damageDealt turn _ result =>
          result.receiverId == actor && result.unblockedDamage > 0 && cs.matchesTurnStamp turn
      | _ => false

def countPoweredHits (cs : CombatState) (target : CreatureId) (dealerMatches : CreatureId → Bool) : Nat :=
  cs.history.countP fun
    | .damageDealt turn (some dealer) result =>
        result.receiverId == target && result.props.isPoweredAttack && cs.matchesTurnStamp turn && dealerMatches dealer
    | _ => false

inductive OrbEvokeMode where
  | each
  | last
  | twiceEach
  deriving Repr, DecidableEq

/-- Sources of a delayed block amount, distinguished by when it is measured. -/
inductive NextTurnBlock where
  | currentBlock
  | repeatGain (amount : Dec)
  | separateGain (now later : Dec)
  deriving Repr, DecidableEq

inductive CardChoiceFilter where
  | all
  | ofType (kind : CardType)
  | ofEitherType (first second : CardType)
  | tagged (tag : CardTag)
  | withoutKeyword (keyword : CardKeyword)
  | skillWithoutSly
  | replayEligible
  | attackSkillOrPower
  | upgradable
  | colorless
  | inIds (ids : List CardInstanceId)
  | playableSkill
  | costsEnergyOrStars
  deriving Repr, DecidableEq

def CardChoiceFilter.matches (cs : CombatState) (reg : BehaviorRegistry) (upgradeSpec : CardUpgradeLookup)
    (filter : CardChoiceFilter) (card : CardInstance) : Bool :=
  match filter with
  | .all => true
  | .ofType kind => card.cardType == kind
  | .ofEitherType first second => card.cardType == first || card.cardType == second
  | .tagged tag => card.hasTag tag
  | .withoutKeyword keyword => !card.hasKeyword keyword
  | .skillWithoutSly => card.cardType == .skill && !card.isSlyThisTurn
  | .replayEligible =>
      !card.hasKeyword .unplayable && card.cardType != .curse && card.cardType != .quest &&
      card.enchantedReplayCount < 1
  | .attackSkillOrPower => card.cardType == .attack || card.cardType == .skill || card.cardType == .power
  | .upgradable => canOfferCardUpgradeWith upgradeSpec card
  | .colorless => (reg card.modelId).isColorlessCard
  | .inIds ids => ids.contains card.instanceId
  | .playableSkill => card.cardType == .skill && !card.hasKeyword .unplayable
  | .costsEnergyOrStars =>
      let localCosts :=
        card.energyCost.getWithModifiers card.isCanonical { includeLocal := true, includeGlobal := false } > 0 ||
          card.currentStarCost > 0
      let pcs? := (cs.findPlayer card.ownerId).bind (·.combatState)
      let globalEnergy := !card.energyCost.costsX && effectiveEnergyCost cs reg card > 0
      let globalStars := !card.hasStarCostX && pcs?.any (fun pcs => effectiveStarCost cs reg pcs card > 0)
      localCosts || globalEnergy || globalStars

inductive RandomCardEffect where
  | exhaust
  | addReplay (amount : Int)
  deriving Repr, DecidableEq

inductive CombatCardPoolKind where
  | character
  | colorless
  | otherCharacters
  | allCharacters
  deriving Repr, DecidableEq

inductive CombatCardPoolFilter where
  | all
  | cardType (kind : CardType)
  | hasTag (tag : CardTag)
  | hasAnyTag (tags : List CardTag)
  | hasKeyword (kw : CardKeyword)
  | zeroCanonicalEnergy
  | excludeEntry (entry : String)
  deriving Repr, DecidableEq

inductive GeneratedCardCostMod where
  | none
  | freeThisTurn
  | freeThisCombat
  | addEnergyThisTurnOrUntilPlayed (delta : Int)
  deriving Repr, DecidableEq

/-- Allocate the fixed offers in source order. No random generation or pile insertion. -/
def preparePowerOffers (factory : CardFactory) (cs : CombatState) (pid : PlayerId)
    (offers : List (String × PowerInstance × Nat)) :
    Except String (CombatState × List (CardInstance × PowerInstance × Nat)) := do
  unless 1 ≤ offers.length && offers.length ≤ 3 do throw "invalid power offer count"
  let mut state := cs
  let mut cards := []
  for (entry, power, amount) in offers do
    let (id, next) := state.allocInstanceId
    let some card := factory entry pid id | throw s!"unknown choice card: {entry}"
    state := next
    cards := (card, power, amount) :: cards
  return (state, cards.reverse)

inductive CardChoiceAction where
  | choosePower (offers : List (CardInstance × PowerInstance × Nat))
  | discardHand
  | exhaustHand
  | discardOrExhaustCurseHand
  | moveFromPile (origin dest : PileType) (filter : CardChoiceFilter := .all) (top : Bool := false)
  | exhaustFromPile (origin : PileType)
  | cloneFromHand (filter : CardChoiceFilter) (copies : Nat)
  | addKeywordToHand (keyword : CardKeyword)
  | giveSingleTurnSly
  | addHandReplay (count : Int) (combatCost : Int)
  | upgradeHand
  | pickFromHand (filter : CardChoiceFilter)
  | transformFromPile (origin : PileType) (entry : String) (upgrade : ReplacementUpgrade)
  | transformHandRandom
  | storeInPower (powerId : ModelId) (amount : Int)
  | chooseOfferedCard (offered : List CardInstance) (canSkip : Bool) (freeThisTurn : Bool)
  deriving Repr, DecidableEq

def CardChoiceAction.cancelsOtherPlays : CardChoiceAction → Bool
  | .discardHand | .exhaustHand | .discardOrExhaustCurseHand | .cloneFromHand .. |
      .addKeywordToHand _ | .giveSingleTurnSly | .addHandReplay .. | .upgradeHand |
      .pickFromHand _ | .storeInPower .. => true
  | .moveFromPile origin _ _ _ => origin == .hand
  | .transformFromPile origin _ _ => origin == .hand
  | .transformHandRandom => true
  | .exhaustFromPile _ | .choosePower .. | .chooseOfferedCard .. => false

def CardChoiceAction.candidates (reg : BehaviorRegistry) (upgradeSpec : CardUpgradeLookup)
    (action : CardChoiceAction) (cs : CombatState) (pid : PlayerId) : List CardInstanceId :=
  match action with
  | .choosePower offers => offers.map (·.1.instanceId)
  | .chooseOfferedCard offered _ _ => offered.map (·.instanceId)
  | _ =>
    let (pile, filter) := match action with
      | .discardHand | .exhaustHand | .discardOrExhaustCurseHand => (PileType.hand, CardChoiceFilter.all)
      | .moveFromPile origin _ filter _ => (origin, filter)
      | .exhaustFromPile origin => (origin, .all)
      | .cloneFromHand filter _ => (.hand, filter)
      | .addKeywordToHand keyword => (.hand, .withoutKeyword keyword)
      | .giveSingleTurnSly => (.hand, .skillWithoutSly)
      | .addHandReplay .. => (.hand, .all)
      | .upgradeHand => (.hand, .upgradable)
      | .pickFromHand filter => (.hand, filter)
      | .transformFromPile origin _ _ => (origin, .all)
      | .transformHandRandom => (.hand, .all)
      | .storeInPower .. => (.hand, .all)
      | .choosePower .. | .chooseOfferedCard .. => (.hand, .all)
    let cards := ((cs.findPlayer pid).bind (·.combatState)).elim [] (·.piles.getPile pile)
    cards.filterMap fun card => if filter.matches cs reg upgradeSpec card then some card.instanceId else none

/-- Deterministic retrieval snapshots; neither branch counts as a draw. -/
inductive HandReturn where
  | zeroEnergyFromDiscard
  | modelFromOutsideHand (model : ModelId)
  deriving Repr, DecidableEq

/-- The payload of an arrow shot runs after reserving the slot but before attaching it. -/
inductive ArrowShotPayload where
  | command (hits : Nat := 1)
  /-- One attack, scaled by the count on the generated card instance. -/
  | commandFromFlorescence
  /-- Direct arrow hit, then cap-only damage to the first receiver's hittable teammates. -/
  | receiptSplash (removeAfterPrimary : List ModelId := [])
  deriving Repr, DecidableEq

def applyIntDeltaClamped (cur : Nat) (delta : Int) (maxBound : Nat) : Nat :=
  let raw : Int := (cur : Int) + delta
  min maxBound (Int.toNat (max 0 raw))

/-- Apply an `OpaqueStateDelta` fallback step directly to `CombatState`. -/
def applyOpaqueDelta (cs : CombatState) (d : OpaqueStateDelta) : CombatState :=
  let csHp := d.hpDeltas.foldl (fun acc (cid, delta) =>
    acc.updateCreature cid fun c =>
      { c with currentHp := applyIntDeltaClamped c.currentHp delta c.maxHp }) cs
  let csBlk := d.blockDeltas.foldl (fun acc (cid, delta) =>
    acc.updateCreature cid fun c =>
      { c with block := applyIntDeltaClamped c.block delta Creature.statCap }) csHp
  let csPow := d.powerDeltas.foldl (fun acc (cid, mid, delta) =>
    match acc.findCreature cid with
    | none => acc
    | some c =>
        match c.powers.find? (·.modelId == mid) with
        | some ex =>
            let newAmt := PowerInstance.clampAmount (ex.amount + delta)
            let upd : PowerInstance := { ex with amount := newAmt }
            acc.updateCreature cid fun cr =>
              if upd.shouldRemoveDueToAmount then
                { cr with powers := cr.powers.filter (·.instanceId != ex.instanceId) }
              else
                { cr with powers := cr.powers.map fun p => if p.instanceId == ex.instanceId then upd else p }
        | none =>
            if delta == 0 then acc
            else
              let (newId, acc1) := acc.allocInstanceId
              let pType : PowerType := if delta < 0 then .debuff else .buff
              let newPow : PowerInstance :=
                { instanceId := newId
                , modelId := mid
                , ownerId := cid
                , powerType := pType
                , stackType := .counter
                , allowNegative := delta < 0
                , amount := PowerInstance.clampAmount delta }
              if newPow.shouldRemoveDueToAmount then acc1
              else acc1.updateCreature cid fun cr => { cr with powers := cr.powers ++ [newPow] }) csBlk
  let csEnergy := d.energyDeltas.foldl (fun acc (pid, delta) =>
    acc.updatePlayer pid fun p =>
      match p.combatState with
      | none => p
      | some pcs =>
          { p with combatState := some { pcs with energy := applyIntDeltaClamped pcs.energy delta Creature.statCap } }) csPow
  d.starsDeltas.foldl (fun acc (pid, delta) =>
    acc.updatePlayer pid fun p =>
      match p.combatState with
      | none => p
      | some pcs =>
          { p with combatState := some { pcs with stars := applyIntDeltaClamped pcs.stars delta Creature.statCap } }) csEnergy

def resolveEffectTargets (cs : CombatState) (actorCid : CreatureId)
    (chosenTarget : Option CreatureId) (t : EffectTarget) : List CreatureId × CombatState :=
  match t with
  | .self => ([actorCid], cs)
  | .ownOsty =>
      let pet := (cs.findCreature actorCid >>= (·.playerId)) >>= findOsty cs
      (pet.toList.map (·.id), cs)
  | .chosenTarget =>
      match chosenTarget with
      | some tid => ([tid], cs)
      | none => ([], cs)
  | .livingChosenTarget =>
      (if (chosenTarget.bind cs.findCreature).any Creature.isAlive then chosenTarget.toList else [], cs)
  | .allEnemies => (cs.hittableEnemies.map (·.id), cs)
  | .randomEnemy =>
      let enemies := cs.hittableEnemies
      match enemies with
      | [] => ([], cs)
      | xs =>
          let (idx, rng') := cs.rng.nextInt xs.length
          let picked := (xs[idx]?.map (fun c => [c.id])).getD []
          (picked, { cs with rng := rng' })
  | .lowestHpEnemy =>
      let victim := cs.hittableEnemies.foldl (fun best c =>
        if best.all (fun (other : Creature) => c.currentHp < other.currentHp) then some c else best) none
      (victim.toList.map (·.id), cs)
  | .allAllies => ((cs.allies.filter (·.isAlive)).map (·.id), cs)
  | .livingTeammates =>
      let ids := (cs.findCreature actorCid).elim [] fun caster =>
        (cs.getTeammatesOf caster.side).filterMap fun c => if c.isAlive then some c.id else none
      (ids, cs)
  | .livingTeammatePlayers =>
      let ids := (cs.findCreature actorCid).elim [] fun caster =>
        (cs.getTeammatesOf caster.side).filterMap fun c =>
          if c.isAlive && c.isPlayer then some c.id else none
      (ids, cs)
  | .firstLivingPlayer =>
      match cs.allies.find? (fun c => c.isAlive && c.isPlayer) with
      | some c => ([c.id], cs)
      | none =>
          match cs.allies.find? (·.isAlive) with
          | some c => ([c.id], cs)
          | none => ([], cs)
  | .allNonPetCreatures =>
      ((cs.allCreatures.filter fun c => c.isAlive && c.petOwnerId.isNone).map (·.id), cs)
  | .player pid =>
      match cs.findPlayer pid with
      | some p => ([p.creatureId], cs)
      | none => ([], cs)
  | .creature cid => ([cid], cs)

def dealerHasPaperPhrog (cs : CombatState) (dealer : Creature) : Bool :=
  match dealer.playerId.bind cs.findPlayer with
  | some p => p.relics.any fun r => !r.isMelted && r.modelId == ModelId.mkRelic "PAPER_PHROG"
  | none   => false

def describeDamageHit (cs csAfter : CombatState) (reg : BehaviorRegistry) (stepIdx : Nat)
    (dealerCid : Option CreatureId) (target : Creature) (amount : Dec) (props : ValueProp)
    (cardSource : Option CardInstance) (hookType : ModifyDamageHookType) (results : List DamageResult)
    (cardPlay : Option CardPlay := none) :
    List CombatHistoryEntryEx × DamageAttribution :=
  let dealer := dealerCid.bind cs.findCreature
  let (modified, _) := modifyDamage cs reg (some target) dealer amount props cardSource hookType [] cardPlay
  let attr : DamageAttribution :=
    { round := cs.roundNumber
    , stepIdx
    , dealerId := dealerCid
    , targetId := target.id
    , cardModelId := cardSource.map (·.modelId)
    , baseDamage := amount
    , props
    , dealerStrength := dealer.elim 0 (·.getPowerAmount (ModelId.mkPower "STRENGTH_POWER"))
    , dealerWeak := dealer.any (·.hasPower (ModelId.mkPower "WEAK_POWER"))
    , targetVulnerable := target.hasPower (ModelId.mkPower "VULNERABLE_POWER")
    , paperPhrog := dealer.any (dealerHasPaperPhrog cs)
    , modifiedDamage := modified
    , blockedDamage := results.foldl (fun acc r => acc + r.blockedDamage) 0
    , unblockedDamage := results.foldl (fun acc r => acc + r.unblockedDamage) 0
    , overkillDamage := results.foldl (fun acc r => acc + r.overkillDamage) 0
    , targetHpBefore := target.currentHp
    , targetHpAfter := (csAfter.findCreature target.id).elim target.currentHp (·.currentHp) }
  let history := results.map fun r =>
    .damageReceived cs.roundNumber cs.currentSide r.receiverId dealerCid (cardSource.map (·.modelId)) r
  (history, attr)

/-- Execute a single damage hit against `tid`, capturing full `DamageAttribution` and history entries. -/
def execSingleHitWithAttribution (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (stepIdx : Nat) (dealerCid : Option CreatureId) (tid : CreatureId) (amount : Dec) (props : ValueProp)
    (cardSource : Option CardInstance) (inCommittedBatch : Bool := false)
    (hookType : ModifyDamageHookType := .all) (cardPlay : Option CardPlay := none) :
    CombatState × List DamageResult × List CombatHistoryEntryEx × List DamageAttribution :=
  match cs.findCreature tid with
  | none => (cs, [], [], [])
  | some target =>
      if target.isDead then (cs, [], [], [])
      else
        let reg := behaviorReg cs
        let (csAfter, results) :=
          if inCommittedBatch then
            damageHitWithBeforeReceived cs reg tid amount props dealerCid cardSource hookType [] true cardPlay
              (onDraw := some (fun s pid n => (drawCards s (behaviorReg s) pid n false []).1))
              (onGenerate := some (fun s pid entry pile pos n => addGeneratedCardsFull behaviorReg s pid entry pile pos n))
          else damageSingleTarget cs reg tid amount props dealerCid cardSource hookType [] cardPlay
            (onDraw := some (fun s pid n => (drawCards s (behaviorReg s) pid n false []).1))
            (onGenerate := some (fun s pid entry pile pos n => addGeneratedCardsFull behaviorReg s pid entry pile pos n))
        let csAfter := if inCommittedBatch then csAfter else
          drainPowerReactions csAfter (behaviorReg csAfter) []
            (some fun s pid n => (drawCards s (behaviorReg s) pid n false []).1)
        let (hist, attr) := describeDamageHit cs csAfter reg stepIdx dealerCid target amount props
          cardSource hookType results cardPlay
        (csAfter, results, hist, [attr])

/-- Test eligibility as each teammate is reached; earlier callbacks can change it. -/
def teamPlayerRecipient (includeCaster : Bool) (caster : PlayerId) (creature : Creature) : Option PlayerId :=
  if creature.isAlive then creature.playerId.filter (fun pid => includeCaster || pid != caster)
  else none

/-- Validate the target received by `UsePotionAction` before removing the potion.
    An absent single creature target defaults to the user, not a random candidate. -/
def resolvePotionTarget (cs : CombatState) (owner : CreatureId) (ty : TargetType)
    (requested : Option CreatureId) : Option (Option CreatureId) :=
  let selected :=
    match ty with
    | .self | .anyEnemy | .anyPlayer | .anyAlly => some (requested.getD owner)
    | _ => requested
  match selected with
  | none => some none
  | some id => do
      let target ← cs.findCreature id
      if !target.isAlive then none
      else
        let valid : Bool := match ty with
          | .self => id == owner
          | .anyPlayer => target.isPlayer
          | .anyEnemy => (cs.findCreature owner).any (·.side != target.side)
          | .anyAlly => id != owner && (cs.findCreature owner).any (·.side == target.side)
          | _ => false
        if valid then some (some id) else none

def finishDeadOwnerEffect (cs : CombatState) (pid : PlayerId) : Option CombatState := do
  let owner ← cs.findPlayer pid
  if !(cs.findCreature owner.creatureId).any Creature.isDead then none
  else if !cs.isInProgress || !cs.players.any (fun p => (cs.findCreature p.creatureId).any Creature.isAlive) then
    some cs
  else
    -- CombatManager.HandlePlayerDeath / EndCardOrPotionEffect:
    -- remove combat cards and resources only when a living teammate can continue.
    some (cs.updatePlayer pid fun p =>
      { p with isActiveForHooks := false, combatState := p.combatState.map fun pcs =>
          { pcs with energy := 0, stars := 0, piles := {} } })

def livingAllyPlayer (cs : CombatState) (pid : PlayerId)
    (target : Option CreatureId) : Option PlayerId := do
  let actor ← (cs.findPlayer pid).bind (fun p => cs.findCreature p.creatureId)
  let ally ← target.bind cs.findCreature
  if ally.isAlive && ally.side == actor.side then ally.playerId else none

/-- The original fixed-count picker takes all candidates if too few are available.
    A range requires confirmation, even when every candidate would fit. -/
def automaticCardChoice (ids : List CardInstanceId) (minimum maximum : Nat) : Bool :=
  ids.isEmpty || (minimum == maximum && ids.length ≤ minimum)

def drawEffectEntry (cs : CombatState) (pid : PlayerId) (card : CardInstance) : CombatHistoryEntryEx :=
  .cardDrawn cs.roundNumber cs.currentSide pid card.instanceId false

def execDiscard (cs : CombatState) (behaviorReg : CombatState → BehaviorRegistry)
    (cards : List CardInstance) : CombatState × List CombatHistoryEntryEx × List CardInstance :=
  let (next, processed, sly) := discardCombatCards cs behaviorReg cards
  (next, processed.map (fun c => .cardDiscarded cs.roundNumber cs.currentSide c.ownerId c.instanceId), sly)

def selectedHandCards (cs : CombatState) (pid : PlayerId) (ids : List CardInstanceId) : List CardInstance :=
  let hand := ((cs.findPlayer pid).bind (·.combatState)).elim [] (·.piles.hand)
  ids.filterMap fun id => hand.find? (·.instanceId == id)

def exhaustSelected (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (ids : List CardInstanceId) : CombatState × List CombatHistoryEntryEx :=
  let (moved, history) := ids.foldl (fun (s, hist) id =>
    let (next, exhausted) := exhaustCard s reg pid id
    let hist := if exhausted.isSome then .cardExhausted s.roundNumber s.currentSide pid id :: hist else hist
    (next, hist)) (cs, ([] : List CombatHistoryEntryEx))
  (moved, history.reverse)

def cloneToPile (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (source : CardInstance) (creator : PlayerId) (dest : PileType) (cost : Option Int := none) :
    CombatState × CombatHistoryEntryEx :=
  let (clone, allocated) := allocCombatCardClone cs source cost
  let history := CombatHistoryEntryEx.cardGenerated cs.roundNumber cs.currentSide clone.ownerId clone.instanceId (some creator)
  (finishGeneratedCard behaviorReg allocated clone (some creator) dest .bottom (isClone := true), history)

def discardOrExhaustCurseCards (cs : CombatState) (behaviorReg : CombatState → BehaviorRegistry)
    (pid : PlayerId) (ids : List CardInstanceId) :
    CombatState × List CombatHistoryEntryEx × List CardInstance :=
  (selectedHandCards cs pid ids).foldl (fun (state, hist, sly) card =>
    if card.cardType == .curse then
      let (next, eh) := exhaustSelected state (behaviorReg state) pid [card.instanceId]
      (next, hist ++ eh, sly)
    else
      let (next, dh, ds) := execDiscard state behaviorReg [card]
      (next, hist ++ dh, sly ++ ds)) (cs, [], [])

def applyCardChoice (cs : CombatState) (behaviorReg : CombatState → BehaviorRegistry)
    (upgradeSpec : CardUpgradeLookup) (pid : PlayerId) (action : CardChoiceAction)
    (ids : List CardInstanceId) (creator : Option PlayerId := none) :
    Except String (CombatState × List CombatHistoryEntryEx) :=
  let reg := behaviorReg cs
  match action with
  | .upgradeHand => do
      if ids.isEmpty then return (cs, [])
      let next ← upgradeCombatPileCards cs reg pid [.hand] (fun c => ids.contains c.instanceId)
      return (next, [])
  | .pickFromHand _ => .ok (cs, [])
  | .transformFromPile _ entry upgrade => do
      let (next, history) ← ids.foldlM (fun (acc : CombatState × Array CombatHistoryEntryEx) cid => do
        let (state, history) := acc
        let (next, replacement) ← transformCombatCard behaviorReg state pid cid entry upgrade
        let history := replacement.elim history fun id =>
          history.push (.cardGenerated state.roundNumber state.currentSide pid id (some pid))
        return (next, history)) (cs, #[])
      return (next, history.toList)
  | .transformHandRandom => .error "transformHandRandom requires CardExec environment"
  | .discardHand =>
      let (next, hist, _) := execDiscard cs behaviorReg (selectedHandCards cs pid ids)
      .ok (next, hist)
  | .exhaustHand => .ok (exhaustSelected cs reg pid ids)
  | .discardOrExhaustCurseHand =>
      let (next, hist, _) := discardOrExhaustCurseCards cs behaviorReg pid ids
      .ok (next, hist)
  | .exhaustFromPile origin =>
      .ok (if origin.isCombatPile then exhaustSelected cs reg pid ids else (cs, []))
  | .addKeywordToHand _ | .giveSingleTurnSly | .addHandReplay .. =>
      match ids.head? with
      | none => .ok (cs, [])
      | some cid =>
          let update := fun c =>
            match action with
            | .addKeywordToHand keyword => c.addKeyword keyword
            | .addHandReplay count cost =>
                { c with
                  baseReplayCount := c.baseReplayCount + count
                  energyCost := if c.energyCost.costsX || c.energyCost.baseCost < 0 then c.energyCost
                    else c.energyCost.addThisCombat cost }
            | _ => { c with singleTurnSly := true }
          let next := cs.updatePlayer pid fun p =>
            { p with combatState := p.combatState.map fun pcs =>
                let hand := pcs.piles.hand.modify (pcs.piles.hand.findIdx (·.instanceId == cid)) update
                { pcs with piles.hand := hand } }
          .ok (next, [])
  | .cloneFromHand _ copies => do
      if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return (cs, [])
      let some cid := ids.head? | return (cs, [])
      let some pcs := (cs.findPlayer pid).bind (·.combatState) | return (cs, [])
      let some card := pcs.piles.hand.find? (·.instanceId == cid) | return (cs, [])
      let (next, revHist) := copies.fold (fun _ _ (state, hist) =>
        let (next, added) := cloneToPile behaviorReg state card pid .hand
        (next, added :: hist)) (cs, [])
      return (next, revHist.reverse)
  | .moveFromPile origin dest _ top =>
      let _ := upgradeSpec
      if ids.isEmpty || !cs.isInProgress || cs.isEnding || isCombatEnding cs reg ||
          !origin.isCombatPile || !dest.isCombatPile then .ok (cs, [])
      else match cs.findPlayer pid with
        | none => .ok (cs, [])
        | some player =>
          if !(cs.findCreature player.creatureId).any Creature.isAlive then .ok (cs, [])
          else
            let next := cs.updatePlayer pid fun p =>
              { p with combatState := p.combatState.map fun pcs =>
                let piles := ids.foldl (fun piles cid =>
                  let actual := if dest == .hand && piles.hand.length ≥ PlayerPiles.maxCardsInHand then .discard else dest
                  (moveCard piles cid actual (if top then .top else .bottom)).1) pcs.piles
                { pcs with piles } }
            .ok (next, [])
  | .storeInPower powerId amount =>
      match ids.head? with
      | none => .ok (cs, [])
      | some cid =>
          match cs.findPlayer pid with
          | none => .ok (cs, [])
          | some player =>
              match player.combatState.bind (·.piles.hand.find? (·.instanceId == cid)) with
              | none => .ok (cs, [])
              | some selected =>
                  let cleaned :=
                    { selected with deckVersionId := none, exhaustOnNextPlay := false, affliction := none }.endOfTurnCleanup
                  let tmpl : PowerInstance :=
                    { instanceId := 0
                    , modelId := powerId
                    , ownerId := player.creatureId
                    , powerType := .buff
                    , stackType := .counter
                    , instanceType := .instanced
                    , storedCard := some cleaned }
                  let (nextRaw, applied) :=
                    Sts2Model.Command.applyPower cs reg tmpl player.creatureId (Dec.ofInt amount) (some player.creatureId) []
                  let next := drainPowerReactions nextRaw (behaviorReg nextRaw) []
                    (some fun s p n => (drawCards s (behaviorReg s) p n false []).1)
                  let hist := applied.elim [] fun _ =>
                    [CombatHistoryEntryEx.powerReceived cs.roundNumber cs.currentSide powerId
                      player.creatureId (some player.creatureId) amount]
                  .ok (next, hist)
  | .choosePower offers => do
      let [cid] := ids | throw "expected one power choice"
      let some (card, power, amount) := offers.find? (·.1.instanceId == cid)
        | throw "invalid power choice"
      let some player := cs.findPlayer pid | throw "missing power choice player"
      let owner := player.creatureId
      let (nextRaw, applied) := applyPower cs reg power owner (Dec.ofNat amount) (some owner) [] (some card)
      let next := drainPowerReactions nextRaw (behaviorReg nextRaw) []
        (some fun s p n => (drawCards s (behaviorReg s) p n false []).1)
      let history := if applied.isSome then
          [CombatHistoryEntryEx.powerReceived cs.roundNumber cs.currentSide power.modelId owner (some owner) (Int.ofNat amount)]
        else []
      return (next, history)
  | .chooseOfferedCard offered _ freeThisTurn =>
      match ids.head? with
      | none => .ok (cs, [])
      | some cid =>
          match offered.find? (·.instanceId == cid) with
          | none => .ok (cs, [])
          | some card =>
              let card' := if freeThisTurn then card.setToFreeThisTurn else card
              let creatorPid := creator.getD pid
              let next := finishGeneratedCard behaviorReg cs card' (some creatorPid) .hand .bottom
              .ok (next, [.cardGenerated cs.roundNumber cs.currentSide pid card'.instanceId (some creatorPid)])

-- ============================================================================
-- EffectM Resumption Monad
-- ============================================================================

structure CardChoiceRequest where
  chooser : PlayerId
  action : CardChoiceAction
  minimum : Nat
  maximum : Nat
  deriving Repr, DecidableEq

structure EffectCtx where
  behaviorReg      : CombatState → BehaviorRegistry := fun _ _ => HookBehavior.neutral
  cardFactory      : CardFactory := fun _ _ _ => none
  upgradeSpec      : CardUpgradeLookup := fun _ => none
  combatCardPool   : CombatCardPoolKind → Player → Bool → CombatCardPoolFilter → List String :=
    fun _ _ _ _ => []
  combatPotionPool : Player → List (String × PotionRarity) := fun _ => []
  outOfCombatPotionPool : Player → List (String × PotionRarity) := fun _ => []
  actorPid         : Option PlayerId := none
  creatorPid       : Option PlayerId := none
  actorCid     : CreatureId := 0
  chosenTarget : Option CreatureId := none
  cardSource   : Option CardInstance := none
  cardPlay     : Option CardPlay := none
  powerApplier : Option CreatureId := none
  stepIdx      : Nat := 0

def EffectCtx.effectiveCreator (ctx : EffectCtx) : Option PlayerId :=
  ctx.creatorPid.orElse (fun _ => ctx.actorPid)

structure EffectState where
  combat       : CombatState
  history      : List CombatHistoryEntryEx := []
  attributions : List DamageAttribution := []
  stream       : ChoiceStream := []

inductive EffectStep (α : Type) : Type where
  | done (value : α) (state : EffectState)
  | fail (message : String) (state : EffectState)
  | awaitChoice (req : CardChoiceRequest) (state : EffectState)
      (resume : List CardInstanceId → EffectCtx → EffectState → EffectStep α)
  | autoPlay (cards : List CardInstance) (type : AutoPlayType) (forceExhaust : Bool)
      (forcedTarget : Option CreatureId := none) (upgradeBeforePlay : Bool := false)
      (state : EffectState) (resume : EffectCtx → EffectState → EffectStep α)

abbrev EffectM (α : Type) : Type := EffectCtx → EffectState → EffectStep α

namespace EffectM

def pure (a : α) : EffectM α := fun _ st => .done a st

def fail (msg : String) : EffectM α := fun _ st => .fail msg st

def bindStep (ctx : EffectCtx) (f : α → EffectM β) : EffectStep α → EffectStep β
  | .done a st => f a ctx st
  | .fail msg st => .fail msg st
  | .awaitChoice req st k =>
      .awaitChoice req st (fun ids c s => bindStep ctx f (k ids c s))
  | .autoPlay cards tp exh tgt upg st k =>
      .autoPlay cards tp exh tgt upg st (fun c s => bindStep ctx f (k c s))

def bind (ma : EffectM α) (f : α → EffectM β) : EffectM β := fun ctx st =>
  bindStep ctx f (ma ctx st)

instance : Monad EffectM where
  pure := EffectM.pure
  bind := EffectM.bind

instance : MonadExceptOf String EffectM where
  throw := EffectM.fail
  tryCatch x handler := fun ctx st =>
    let rec catchStep : EffectStep _ → EffectStep _
      | .done a st' => .done a st'
      | .fail msg st' => handler msg ctx st'
      | .awaitChoice req st' k => .awaitChoice req st' (fun ids c s => catchStep (k ids c s))
      | .autoPlay cards tp exh tgt upg st' k =>
          .autoPlay cards tp exh tgt upg st' (fun c s => catchStep (k c s))
    catchStep (x ctx st)

@[inline] def getCtx : EffectM EffectCtx := fun ctx st => .done ctx st
@[inline] def getState : EffectM EffectState := fun _ st => .done st st
@[inline] def getCombat : EffectM CombatState := fun _ st => .done st.combat st
@[inline] def setCombat (cs : CombatState) : EffectM Unit := fun _ st => .done () { st with combat := cs }
@[inline] def modifyCombat (f : CombatState → CombatState) : EffectM Unit :=
  fun _ st => .done () { st with combat := f st.combat }

@[inline] def withCtx (f : EffectCtx → EffectCtx) (m : EffectM α) : EffectM α :=
  fun ctx st => m (f ctx) st

@[inline] def emitHistory (hs : List CombatHistoryEntryEx) : EffectM Unit :=
  fun _ st => .done () { st with history := st.history ++ hs }

@[inline] def emitAttributions (ats : List DamageAttribution) : EffectM Unit :=
  fun _ st => .done () { st with attributions := st.attributions ++ ats }

def resolveTargets (tgt : EffectTarget) : EffectM (List CreatureId) := fun ctx st =>
  let (ids, cs') := resolveEffectTargets st.combat ctx.actorCid ctx.chosenTarget tgt
  .done ids { st with combat := cs' }

def isCombatEndingM : EffectM Bool := fun ctx st =>
  let cs := st.combat
  .done (!cs.isInProgress || cs.isEnding || isCombatEnding cs (ctx.behaviorReg cs)) st

-- ============================================================================
-- Queries
-- ============================================================================

def evalEnergyX (upgradeBonus : Nat := 0) (doubleAt : Option Nat := none) : EffectM Nat := fun ctx st =>
  let reg := ctx.behaviorReg st.combat
  let x := ctx.cardSource.elim 0 fun card =>
    let v := modifyXValue st.combat reg card card.energyCost.capturedXValue + upgradeBonus
    if doubleAt.any (· ≤ v) then 2 * v else v
  .done x st

def evalStarX : EffectM Nat := fun ctx st =>
  let reg := ctx.behaviorReg st.combat
  let x := ctx.cardSource.elim 0 fun card => modifyXValue st.combat reg card card.lastStarsSpent
  .done x st

def getActorBlock : EffectM Dec := fun ctx st =>
  .done (Dec.ofNat (((st.combat.findCreature ctx.actorCid).map (·.block)).getD 0)) st

def getChosenBlock : EffectM Dec := fun ctx st =>
  .done (Dec.ofNat (((ctx.chosenTarget.bind st.combat.findCreature).map (·.block)).getD 0)) st

def getPileCount (pile : PileType) (model : Option ModelId := none) : EffectM Nat := fun ctx st =>
  let n := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim 0 fun pcs =>
    let cards := pcs.piles.getPile pile
    match model with
    | none => cards.length
    | some id => cards.countP (·.modelId == id)
  .done n st

def getChosenPowerAmount (power : ModelId) : EffectM Int := fun ctx st =>
  .done ((ctx.chosenTarget.bind st.combat.findCreature).elim 0 (·.getPowerAmount power)) st

def getChosenPositivePowerAmount (power : ModelId) : EffectM Nat := fun ctx st =>
  let amt := (ctx.chosenTarget.bind st.combat.findCreature).elim 0 (·.getPowerAmount power)
  .done (max 0 amt).toNat st

def getChosenNonTemporaryDebuffs : EffectM Nat := fun ctx st =>
  let count := (ctx.chosenTarget.bind st.combat.findCreature).elim 0 fun target =>
    target.powers.countP fun power => power.typeForCurrentAmount == .debuff &&
      (Sts2Model.Catalog.temporaryPowerLink power.modelId.entry).isNone
  .done count st

def getPoweredHitsByTeammates : EffectM Nat := fun ctx st =>
  let count := match ctx.chosenTarget, st.combat.findCreature ctx.actorCid with
    | some target, some caster => countPoweredHits st.combat target fun dealer =>
        dealer != ctx.actorCid && (st.combat.findCreature dealer).any (·.side == caster.side)
    | _, _ => 0
  .done count st

def getCountTaggedCards (tag : CardTag) : EffectM Nat := fun ctx st =>
  let n := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim 0 fun pcs =>
    pcs.piles.countMatching (·.hasTag tag)
  .done n st

def getCountStarCostCards : EffectM Nat := fun ctx st =>
  let n := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim 0 fun pcs =>
    pcs.piles.countMatching (fun c => c.baseStarCost > 0 || c.hasStarCostX)
  .done n st

def getLivingEnemyPowerTotal (power : ModelId) : EffectM Int := fun _ st =>
  .done (st.combat.enemies.foldl (fun n c => if c.isAlive then n + c.getPowerAmount power else n) 0) st

def getHistoryCount (query : HistoryCount) : EffectM Nat := fun ctx st =>
  .done (query.eval st.combat ctx.actorPid ctx.cardSource) st

def hasTurnOccurred (query : TurnOccurrence) : EffectM Bool := fun ctx st =>
  let ok := (ctx.actorPid.bind st.combat.findPlayer).any fun player =>
    query.eval st.combat player.creatureId
  .done ok st

def hasActorOccurred (query : TurnOccurrence) : EffectM Bool := fun ctx st =>
  .done (query.eval st.combat ctx.actorCid) st

def hasFinishedWithAnyTag (tags : List CardTag) : EffectM Bool := fun ctx st =>
  .done (ctx.actorPid.any fun owner => Mechanics.playedAnyTagThisTurn st.combat owner tags) st

def countOrbModels : List OrbInstance → Nat
  | [] => 0
  | orb :: rest =>
      countOrbModels rest + if rest.any (·.modelId == orb.modelId) then 0 else 1

def getOrbCount (distinctModels : Bool := false) : EffectM Nat := fun ctx st =>
  let orbs := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim [] (·.orbQueue.orbs)
  .done (if distinctModels then countOrbModels orbs else orbs.length) st

def getHittableEnemyCount : EffectM Nat := fun _ st =>
  .done st.combat.hittableEnemies.length st

def getHandSpace : EffectM Nat := fun ctx st =>
  let n := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim 0 fun pcs =>
    PlayerPiles.maxCardsInHand - pcs.piles.hand.length
  .done n st

def getHandCardsOfType (kind : CardType) : EffectM Nat := fun ctx st =>
  let n := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim 0 fun pcs =>
    pcs.piles.hand.countP (·.cardType == kind)
  .done n st

def getActorPowerAmount (power : ModelId) : EffectM Int := fun ctx st =>
  .done ((st.combat.findCreature ctx.actorCid).elim 0 (·.getPowerAmount power)) st

def getActorEscalation : EffectM Nat := fun ctx st =>
  .done (((st.combat.findCreature ctx.actorCid).bind (·.monster)).elim 0 (·.escalation)) st

def evalAscensionVal (av : AscensionVal) : EffectM Dec := fun _ st =>
  .done (Dec.ofInt (av.eval st.combat.ascensionLevel)) st

def isDreadMode : EffectM Bool := fun _ st =>
  .done st.combat.isDread st

def getOsty : EffectM (Option Creature) := fun ctx st =>
  .done ((ctx.actorPid.bind (findOsty st.combat)).filter Creature.isAlive) st

def getAllHandIds : EffectM (List CardInstanceId) := fun ctx st =>
  let ids := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim []
    (fun pcs => pcs.piles.hand.map (·.instanceId))
  .done ids st

def actorHasPower (power : ModelId) : EffectM Bool := fun ctx st =>
  .done ((st.combat.findCreature ctx.actorCid).any (·.hasPower power)) st

def targetHasPower (power : ModelId) : EffectM Bool := fun ctx st =>
  .done ((ctx.chosenTarget.bind st.combat.findCreature).any (·.hasPower power)) st

def targetIntendsToAttack : EffectM Bool := fun ctx st =>
  let intends := (ctx.chosenTarget.bind st.combat.findCreature).any fun c =>
    !c.isStunned && c.monster.any (·.intendsToAttack)
  .done intends st

def getUnexhaustedCardIds (pred : CardInstance → Bool) : EffectM (List CardInstanceId) := fun ctx st =>
  let ids := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim []
    (fun pcs => pcs.piles.unexhaustedCardIds pred)
  .done ids st

def countAllCombatCards (pred : CardInstance → Bool) : EffectM Nat := fun ctx st =>
  let count := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim 0
    (fun pcs => pcs.piles.allCards.countP pred)
  .done count st

-- ============================================================================
-- Damage & Attack Primitives
-- ============================================================================

private structure ExecutedDamage where
  combat : CombatState
  history : List CombatHistoryEntryEx := []
  attributions : List DamageAttribution := []
  receiptGroups : List (List DamageResult) := []

private def ExecutedDamage.results (damage : ExecutedDamage) : List DamageResult :=
  damage.receiptGroups.flatten

private def resolveDamageOp (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (actorCid : CreatureId) (chosenTarget : Option CreatureId) (cardSource : Option CardInstance)
    (stepIdx : Nat) (tgt : EffectTarget) (amt : Dec) (hits : Nat) (props : ValueProp)
    (isAttackCommand : Bool) (hookType : ModifyDamageHookType := .all)
    (fixedTargets : Option (List CreatureId) := none) (collectResults : Bool := false)
    (cardPlay : Option CardPlay := none) :
    ExecutedDamage := Id.run do
  let reg := behaviorReg cs
  if isAttackCommand && !AttackCommand.canExecute cs reg (some actorCid) then
    return { combat := cs }
  let (cs, claims) := if isAttackCommand then AttackCommand.begin cs actorCid props cardSource else (cs, [])
  let hits := if isAttackCommand then modifyAttackHitCount cs reg cardSource hits else hits
  -- AttackCommand draws a fresh random opponent per hit, including singleton draws.
  let random := tgt == .randomEnemy
  let areaAttack := isAttackCommand && tgt == .allEnemies
  let monsterArea := isAttackCommand && tgt == .allAllies && cardSource.isNone &&
    (cs.findCreature actorCid).any (·.side == .enemy)
  let rec pickLiving (index : Nat) : List Creature → List CreatureId
    | [] => []
    | c :: rest =>
        if c.isDead then pickLiving index rest
        else match index with
          | 0 => [c.id]
          | n + 1 => pickLiving n rest
  let resolve := fun (s : CombatState) =>
    if areaAttack then (s.enemies.filterMap fun c => if c.isAlive then some c.id else none, s)
    else if monsterArea then
      (s.allies.filterMap fun c => if c.isPlayer && c.isAlive then some c.id else none, s)
    else if isAttackCommand && random then
      let count := s.enemies.countP Creature.isAlive
      if count == 0 then ([], s)
      else
        let (idx, rng) := s.rng.nextInt count
        (pickLiving idx s.enemies, { s with rng })
    else resolveEffectTargets s actorCid chosenTarget tgt
  let retarget := fixedTargets.isNone && (random || areaAttack || monsterArea)
  let (fixedIds, cs0) := match fixedTargets with
    | some ids => (ids, cs)
    | none => if retarget then ([], cs) else resolve cs
  let keepResults := isAttackCommand || collectResults
  let rec hitLoop (rem : Nat) (curCs : CombatState)
      (accRes : List (List DamageResult)) (accHist : List CombatHistoryEntryEx)
      (accAttrs : List DamageAttribution) :
      CombatState × List (List DamageResult) × List CombatHistoryEntryEx × List DamageAttribution :=
    match rem with
    | 0 => (curCs, accRes, accHist, accAttrs)
    | k + 1 =>
        if (isAttackCommand || random) && (curCs.findCreature actorCid).any Creature.isDead then
          (curCs, accRes, accHist, accAttrs)
        else
          let (ids, started) := if retarget then resolve curCs else (fixedIds, curCs)
          match ids with
          | [] => (started, accRes, accHist, accAttrs)
          | [tid] =>
              let (s, rs, hs, attrs) :=
                execSingleHitWithAttribution behaviorReg started stepIdx (some actorCid) tid amt props cardSource
                  (hookType := hookType) (cardPlay := cardPlay)
              if isAttackCommand && rs.isEmpty then (s, accRes, accHist, accAttrs)
              else hitLoop k s (if keepResults then rs :: accRes else accRes)
                (hs.reverseAux accHist) (attrs.reverseAux accAttrs)
          | _ =>
              let committed := !(started.findCreature actorCid).any Creature.isDead
              let (s, revBatch, hs, ats) := ids.foldl
                (fun (s, rs, hs, ats) tid =>
                  let (next, rr, hh, aa) :=
                    execSingleHitWithAttribution behaviorReg s stepIdx (some actorCid) tid amt props cardSource committed hookType cardPlay
                  (next, rr.reverseAux rs, hh.reverseAux hs, aa.reverseAux ats))
                (started, [], accHist, accAttrs)
              let batch := revBatch.reverse
              let settledRaw :=
                if committed then
                  (finishDamage (s, batch) (behaviorReg s) (some actorCid) cardSource []
                    (onDraw := some (fun st pid n => (drawCards st (behaviorReg st) pid n false []).1))
                    (onGenerate := some (fun st pid entry pile pos n => addGeneratedCardsFull behaviorReg st pid entry pile pos n))).1
                else s
              let settled := drainPowerReactions settledRaw (behaviorReg settledRaw) []
                (some fun st pid n => (drawCards st (behaviorReg st) pid n false []).1)
              hitLoop k settled (if keepResults then batch :: accRes else accRes) hs ats
  let (csFinal, revRes, revHist, revAttrs) := hitLoop hits cs0 [] [] []
  let groups := revRes.reverse
  if !isAttackCommand then return ⟨csFinal, revHist.reverse, revAttrs.reverse, groups⟩
  let side :=
    if tgt == .allAllies then some CombatSide.player
    else if tgt == .allEnemies || random then some CombatSide.enemy
    else (fixedIds.head?.bind cs0.findCreature).map (·.side)
  let attack : AttackResolution := ⟨actorCid, props, cardSource, side, groups⟩
  let done := AttackCommand.finish csFinal (behaviorReg csFinal) attack [] claims
  let event := CombatHistoryEntryEx.creatureAttacked cs0.roundNumber cs0.currentSide actorCid attack.results
  return ⟨done.combat, revHist.reverseAux (event :: done.history), revAttrs.reverse, done.attack.receiptGroups⟩

private def resolveReceiptSplash (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (actor target : CreatureId) (source : Option CardInstance) (stepIdx : Nat)
    (amount : Dec) (props : ValueProp) (removeAfterPrimary : List ModelId := [])
    (cardPlay : Option CardPlay := none) : ExecutedDamage :=
  let primary := resolveDamageOp behaviorReg cs actor none source stepIdx (.creature target) amount 1
    props false (collectResults := true) (cardPlay := cardPlay)
  let drained := removeAfterPrimary.foldl (fun state id =>
    Sts2Model.Command.removePowerByModel state actor id) primary.combat
  let state := { primary with combat := drained }
  match primary.results.head? with
  | none => state
  | some receipt =>
      let targets := (drained.findCreature receipt.receiverId).elim [] fun receiver =>
        (drained.getTeammatesOf receiver.side).filterMap fun c =>
          if c.id != target && c.isAlive && c.isHittableFlag then some c.id else none
      if targets.isEmpty then state else
        let amount := Dec.ofNat (receipt.totalDamage + receipt.overkillDamage)
        let splash := resolveDamageOp behaviorReg drained actor none source stepIdx (.creature target) amount 1
          DamageProps.card false .capOnly (some targets) (collectResults := true) (cardPlay := cardPlay)
        { combat := splash.combat
        , history := primary.history ++ splash.history
        , attributions := primary.attributions ++ splash.attributions
        , receiptGroups := primary.receiptGroups ++ splash.receiptGroups }

private def resolveKillWaves (behaviorReg : CombatState → BehaviorRegistry) (cs : CombatState)
    (actor : CreatureId) (source : Option CardInstance) (stepIdx : Nat) (amount : Dec)
    (cardPlay : Option CardPlay := none) : ExecutedDamage := Id.run do
  let mut state := cs
  let mut pending := 1
  let mut groups := []
  let mut history := []
  let mut attributions := []
  for _ in [:cs.enemies.length + 1] do
    if pending == 0 || !(state.findCreature actor).any Creature.isAlive then break
    let targets := state.hittableEnemies.map (·.id)
    if targets.isEmpty then break
    let wave := resolveDamageOp behaviorReg state actor none source stepIdx .allEnemies amount 1
      DamageProps.card false (fixedTargets := some targets) (collectResults := true) (cardPlay := cardPlay)
    state := wave.combat
    pending := pending - 1 + wave.results.countP (·.wasTargetKilled)
    groups := wave.receiptGroups.reverseAux groups
    history := wave.history.reverseAux history
    attributions := wave.attributions.reverseAux attributions
  return ⟨state, history.reverse, attributions.reverse, groups.reverse⟩

private def recordExecutedDamage (result : ExecutedDamage) : EffectM (Option (List DamageResult)) :=
  fun _ st =>
    let st' :=
      { st with
        combat := result.combat
        history := st.history ++ result.history
        attributions := st.attributions ++ result.attributions }
    .done (if result.history.isEmpty then none else some result.results) st'

def attackWithResults (tgt : EffectTarget) (amt : Dec) (hits : Nat := 1)
    (props : ValueProp := DamageProps.card) : EffectM (Option (List DamageResult)) :=
  fun ctx st =>
    let res := resolveDamageOp ctx.behaviorReg st.combat ctx.actorCid ctx.chosenTarget ctx.cardSource
      ctx.stepIdx tgt amt hits props true (cardPlay := ctx.cardPlay)
    recordExecutedDamage res ctx st

def dealDamage (tgt : EffectTarget) (amt : Dec) (hits : Nat := 1)
    (props : ValueProp := DamageProps.card) (isAttackCommand : Bool := false) : EffectM Unit :=
  fun ctx st =>
    let res := resolveDamageOp ctx.behaviorReg st.combat ctx.actorCid ctx.chosenTarget ctx.cardSource
      ctx.stepIdx tgt amt hits props isAttackCommand (cardPlay := ctx.cardPlay)
    .done ()
      { st with
        combat := res.combat
        history := st.history ++ res.history
        attributions := st.attributions ++ res.attributions }

@[inline] def attack (tgt : EffectTarget) (amt : Dec) (hits : Nat := 1) : EffectM Unit :=
  dealDamage tgt amt hits DamageProps.card true

def attackAsc (tgt : EffectTarget) (av : AscensionVal) (hits : Nat := 1)
    (props : ValueProp := DamageProps.monsterMove) (isAttackCommand : Bool := true) : EffectM Unit := do
  dealDamage tgt (← evalAscensionVal av) hits props isAttackCommand

def attackAscHits (tgt : EffectTarget) (dmg : AscensionVal) (hits : AscensionVal)
    (props : ValueProp := DamageProps.monsterMove) (isAttackCommand : Bool := true) : EffectM Unit := do
  let d ← evalAscensionVal dmg
  let h ← evalAscensionVal hits
  dealDamage tgt d h.toNat props isAttackCommand

def attackWithSourceDamageHits (hits : Nat := 1) : EffectM Unit := do
  let some source := (← getCtx).cardSource | return ()
  attack .chosenTarget source.baseDamage hits

def attackWithSourceDamage : EffectM Unit :=
  attackWithSourceDamageHits 1

def attackHitsPerGold (damage : Dec) (goldPerHit : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let gold := (cs.findPlayer pid).elim 0 (·.gold)
  let hits := if goldPerHit == 0 then 0 else gold / goldPerHit
  attack .chosenTarget damage hits

def attackScaledByTotalFloors (perFloor : Nat) : EffectM Unit := do
  let cs ← getCombat
  attack .chosenTarget (Dec.ofNat (perFloor * cs.totalFloors)) 1

def attackWithCardTarget (amount : Option Dec := none) : EffectM Unit := do
  let ctx ← getCtx
  let some source := ctx.cardSource | return ()
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  let tgt := match (reg source.modelId).cardTargetType cs source with
    | .allEnemies => EffectTarget.allEnemies
    | .randomEnemy => .randomEnemy
    | .self => .self
    | _ => .chosenTarget
  attack tgt (amount.getD source.baseDamage) 1

def attackWithReceiptSplash (amount : Dec) : EffectM Unit := fun ctx st =>
  let reg := ctx.behaviorReg st.combat
  if !AttackCommand.canExecute st.combat reg (some ctx.actorCid) then .done () st
  else
    let (started, claims) := AttackCommand.begin st.combat ctx.actorCid DamageProps.card ctx.cardSource
    let result : ExecutedDamage := ctx.chosenTarget.elim ({ combat := started } : ExecutedDamage) fun id =>
      resolveReceiptSplash ctx.behaviorReg started ctx.actorCid id ctx.cardSource ctx.stepIdx amount DamageProps.card
        (cardPlay := ctx.cardPlay)
    let done := AttackCommand.dispatchAfterAttack result.combat (ctx.behaviorReg result.combat)
      ⟨ctx.actorCid, DamageProps.card, ctx.cardSource, some .enemy, result.receiptGroups⟩ [] claims
    .done ()
      { st with
        combat := done.combat
        history := st.history ++ result.history ++ done.history
        attributions := st.attributions ++ result.attributions }

def attackWithKillWaves (amount : Dec) : EffectM Unit := fun ctx st =>
  let reg := ctx.behaviorReg st.combat
  if !AttackCommand.canExecute st.combat reg (some ctx.actorCid) then .done () st
  else
    let (started, claims) := AttackCommand.begin st.combat ctx.actorCid DamageProps.card ctx.cardSource
    let result := resolveKillWaves ctx.behaviorReg started ctx.actorCid ctx.cardSource ctx.stepIdx amount ctx.cardPlay
    let done := AttackCommand.dispatchAfterAttack result.combat (ctx.behaviorReg result.combat)
      ⟨ctx.actorCid, DamageProps.card, ctx.cardSource, some .enemy, result.receiptGroups⟩ [] claims
    .done ()
      { st with
        combat := done.combat
        history := st.history ++ result.history ++ done.history
        attributions := st.attributions ++ result.attributions }

def attackFromOsty (tgt : EffectTarget) (amt : Dec) (hits : Nat := 1) : EffectM Bool := do
  let some osty ← getOsty | return false
  withCtx (fun ctx => { ctx with actorCid := osty.id }) (attack tgt amt hits)
  return true

def dealDamageIfPower (tgt : EffectTarget) (power : ModelId) (amt : Dec)
    (hitsIfPresent hitsOtherwise : Nat) (props : ValueProp) (isAttackCommand : Bool := false) : EffectM Unit := do
  let tids ← resolveTargets tgt
  let cs0 ← getCombat
  for tid in tids do
    let hits := if (cs0.findCreature tid).any (·.hasPower power) then hitsIfPresent else hitsOtherwise
    dealDamage (.creature tid) amt hits props isAttackCommand

-- ============================================================================
-- Block & Health Primitives
-- ============================================================================

def gainBlockVal (tgt : EffectTarget) (amt : Dec) (props : ValueProp := BlockProps.card) :
    EffectM Dec := fun ctx st =>
  let (tids, cs0) := resolveEffectTargets st.combat ctx.actorCid ctx.chosenTarget tgt
  let (csFinal, revHist, lastGained) := tids.foldl (fun (s, hAcc, _) tid =>
    let (s', modBlk) := Sts2Model.Command.gainBlock s (ctx.behaviorReg s) tid amt props
      ctx.cardSource (cardPlay := ctx.cardPlay)
    let h := CombatHistoryEntryEx.blockGained s.roundNumber s.currentSide tid modBlk.truncate props
      (ctx.cardSource.map (·.instanceId))
    (s', h :: hAcc, modBlk)) (cs0, [], Dec.zero)
  .done lastGained { st with combat := csFinal, history := st.history ++ revHist.reverse }

@[inline] def gainBlock (tgt : EffectTarget) (amt : Dec) (props : ValueProp := BlockProps.card) :
    EffectM Unit := do
  let _ ← gainBlockVal tgt amt props

def gainBlockWithSource : EffectM Unit := do
  let some source := (← getCtx).cardSource | return ()
  gainBlock .self source.baseBlock BlockProps.card

def gainBlockAsc (tgt : EffectTarget) (av : AscensionVal)
    (props : ValueProp := BlockProps.monsterMove) : EffectM Unit := do
  gainBlock tgt (← evalAscensionVal av) props

def loseAllBlock (tgt : EffectTarget) : EffectM Unit := do
  let tids ← resolveTargets tgt
  let ctx ← getCtx
  modifyCombat fun cs =>
    tids.foldl (fun s id =>
      (s.findCreature id).elim s fun target =>
        loseBlock s (ctx.behaviorReg s) id (Dec.ofNat target.block) (some ctx.actorCid)) cs

def heal (tgt : EffectTarget) (amt : Dec) : EffectM Unit := do
  let tids ← resolveTargets tgt
  let ctx ← getCtx
  modifyCombat fun cs => tids.foldl (fun s tid => healWithHooks s (ctx.behaviorReg s) tid amt) cs

def healMaxHpPercent (tgt : EffectTarget) (percent : Dec) : EffectM Unit := do
  let tids ← resolveTargets tgt
  let ctx ← getCtx
  let scale := Dec.ofScaled percent.mantissa (percent.scale + 2)
  modifyCombat fun cs =>
    tids.foldl (fun s tid =>
      let healAmt := (s.findCreature tid).elim Dec.zero fun c => Dec.mul (Dec.ofNat c.maxHp) scale
      healWithHooks s (ctx.behaviorReg s) tid healAmt) cs

def healMaxHpPercentMin (tgt : EffectTarget) (percent minHeal : Dec) : EffectM Unit := do
  let tids ← resolveTargets tgt
  let ctx ← getCtx
  let scale := Dec.ofScaled percent.mantissa (percent.scale + 2)
  modifyCombat fun cs =>
    tids.foldl (fun s tid =>
      let healAmt := (s.findCreature tid).elim Dec.zero fun c => Dec.max minHeal (Dec.mul (Dec.ofNat c.maxHp) scale)
      healWithHooks s (ctx.behaviorReg s) tid healAmt) cs

def tripleChosenBlockUnpowered : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let b := (ctx.chosenTarget.bind cs.findCreature).elim 0 (·.block)
  if b > 0 then
    gainBlock .chosenTarget (Dec.ofNat (b * 2)) BlockProps.nonCardUnpowered

def gainMaxHp (tgt : EffectTarget) (amt : Dec) : EffectM Unit := do
  let tids ← resolveTargets tgt
  let ctx ← getCtx
  modifyCombat fun cs => tids.foldl (fun s tid =>
    let beforeHp := (s.findCreature tid).elim 0 (·.currentHp)
    let next := Sts2Model.Command.gainMaxHp s tid amt
    let healed := (next.findCreature tid).elim 0 (·.currentHp) - beforeHp
    if healed > 0 then dispatchCurrentHpChanged next (ctx.behaviorReg next) tid (Dec.ofNat healed)
    else next) cs

def loseMaxHp (tgt : EffectTarget) (amt : Dec) : EffectM Unit := do
  if amt < Dec.zero then return ()
  let tids ← resolveTargets tgt
  let ctx ← getCtx
  let props := if ctx.cardSource.isSome then DamageProps.cardHpLoss else DamageProps.nonCardHpLoss
  for tid in tids do
    let cs ← getCombat
    let some c := cs.findCreature tid | continue
    let upper := Dec.sub (Dec.ofNat c.maxHp) amt
    if upper < Dec.ofNat c.currentHp then
      let loss := Dec.sub (Dec.ofNat c.currentHp) upper
      fun cCtx st =>
        let (state, _, hs, ats) := execSingleHitWithAttribution cCtx.behaviorReg st.combat cCtx.stepIdx
          (cCtx.cardSource.map fun _ => cCtx.actorCid) tid loss props cCtx.cardSource
        .done ()
          { st with
            combat := setMaxHp state tid (Dec.max Dec.one upper)
            history := st.history ++ hs
            attributions := st.attributions ++ ats }
    else
      modifyCombat fun s => setMaxHp s tid (Dec.max Dec.one upper)

def killTargetIfHpLe (threshold : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return ()
  let some tid := ctx.chosenTarget | return ()
  let some target := cs.findCreature tid | return ()
  if target.isAlive && target.currentHp ≤ threshold then
    setCombat (Sts2Model.Command.kill cs reg tid false []
      (onDraw := some (fun s pid n => (drawCards s (ctx.behaviorReg s) pid n false []).1))).1

def stunTarget : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return ()
  let some tid := ctx.chosenTarget | return ()
  let some target := cs.findCreature tid | return ()
  if target.isAlive && !target.isStunned then
    if let some m := target.monster then
      let followUp := (m.stateLog.getLast?).getD (if m.currentMoveId != "" then m.currentMoveId else m.nextMoveId)
      setCombat (Sts2Model.Command.stunMonster cs tid followUp)

def stunActorIfPowerDataBool (powerId : ModelId) (key : String)
    (stunMoveId : Option String := none) (followUp : Option String := none) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return ()
  let some actor := cs.findCreature ctx.actorCid | return ()
  if actor.isAlive && !actor.isStunned && (actor.getPower powerId).any (·.internalData.getBoolD key false) then
    if let some m := actor.monster then
      let fallback := (m.stateLog.getLast?).getD (if m.currentMoveId != "" then m.currentMoveId else m.nextMoveId)
      setCombat (Sts2Model.Command.stunMonster cs ctx.actorCid (followUp.getD fallback) stunMoveId)

def patchActorPowerData (powerId : ModelId) (patches : List (String × Option InternalVal)) : EffectM Unit := do
  let ctx ← getCtx
  modifyCombat fun cs =>
    match (cs.findCreature ctx.actorCid).bind (·.getPower powerId) with
    | none => cs
    | some p => cs.patchPowerData ctx.actorCid p.instanceId patches

-- ============================================================================
-- Power Primitives
-- ============================================================================

def applyPower (tgt : EffectTarget) (template : PowerInstance) (amt : Dec) : EffectM Unit :=
  fun ctx st =>
    let (tids, cs0) := resolveEffectTargets st.combat ctx.actorCid ctx.chosenTarget tgt
    let applier := some (ctx.powerApplier.getD ctx.actorCid)
    let (csFinal, revHist) := tids.foldl (fun (s, hAcc) tid =>
      let (sRaw, appliedOpt) := Sts2Model.Command.applyPower s (ctx.behaviorReg s) template tid amt applier [] ctx.cardSource
      let s' := drainPowerReactions sRaw (ctx.behaviorReg sRaw) []
        (some fun st pid n => (drawCards st (ctx.behaviorReg st) pid n false []).1)
      match appliedOpt with
      | some _ =>
          let h := CombatHistoryEntryEx.powerReceived s.roundNumber s.currentSide template.modelId
            tid applier amt.truncate
          (s', h :: hAcc)
      | none => (s', hAcc)) (cs0, [])
    .done () { st with combat := csFinal, history := st.history ++ revHist.reverse }

def applyPowerAsc (tgt : EffectTarget) (template : PowerInstance) (av : AscensionVal) : EffectM Unit := do
  applyPower tgt template (← evalAscensionVal av)

def applyPowerIfPresent (tgt : EffectTarget) (template : PowerInstance) (amt : Dec) : EffectM Unit := do
  let tids ← resolveTargets tgt
  for tid in tids do
    let cs ← getCombat
    if (cs.findCreature tid).any (·.hasPower template.modelId) then
      applyPower (.creature tid) template amt

def attackAndSpreadDebuffs (damage : Dec) : EffectM Unit := do
  let ctx ← getCtx
  let cs0 ← getCombat
  let some tid := ctx.chosenTarget | return ()
  let some target := cs0.findCreature tid | return ()
  let rawDebuffs := target.powers.filterMap fun p =>
    if p.typeForCurrentAmount == .debuff then some (p, p.amount) else none
  let adjusted := rawDebuffs.foldl (fun (acc : List (PowerInstance × Int)) (p, amt) =>
    match Sts2Model.Catalog.temporaryPowerLink p.modelId.entry with
    | none => acc
    | some (linkedEntry, sign) =>
        let linkedMid := ModelId.mkPower linkedEntry
        match acc.findFinIdx? (·.1.modelId == linkedMid) with
        | none => acc
        | some i =>
            let (lp, lAmt) := acc[i.val]'i.isLt
            acc.set i.val (lp, lAmt - sign * amt)) rawDebuffs
  attack .chosenTarget damage 1
  let enemies := (← getCombat).hittableEnemies.filter (·.id != tid)
  for enemy in enemies do
    for (tmpl, amt) in adjusted do
      if amt != 0 then
        let s ← getCombat
        let reg := ctx.behaviorReg s
        let copy : PowerInstance := { tmpl with instanceId := 0, ownerId := enemy.id }
        let (next, applied) := Sts2Model.Command.applyPower s reg copy enemy.id (Dec.ofInt amt) tmpl.applierId [] ctx.cardSource
        setCombat next
        if let some _ := applied then
          emitHistory [.powerReceived next.roundNumber next.currentSide tmpl.modelId enemy.id tmpl.applierId amt]

def applyDoublingPower (tgt : EffectTarget) (template : PowerInstance) (minAmt cap : Int) : EffectM Unit := do
  let tids ← resolveTargets tgt
  for tid in tids do
    let cs ← getCombat
    let cur := ((cs.findCreature tid).bind (·.getPower template.modelId)).elim 0 (·.amount)
    let raw := max minAmt cur
    let delta := if cur + raw > cap then max 0 (cap - cur) else raw
    if delta > 0 then
      applyPower (.creature tid) template (Dec.ofInt delta)

def applyLinkedPowerToOpponents (template : PowerInstance) (amount : Dec)
    (includeNonPlayers : Bool := false) : EffectM Unit := fun ctx st =>
  let cs := st.combat
  let side := (cs.findCreature ctx.actorCid).elim .none (·.side)
  let (state, revHist) := (cs.getOpponentsOf side).foldl (fun (s, acc) c =>
    if !includeNonPlayers && !c.isPlayer then (s, acc)
    else
      let bound := { template with targetId := some c.id }
      let (next, received) := Sts2Model.Command.applyPower s (ctx.behaviorReg s) bound ctx.actorCid amount (some ctx.actorCid)
        (cardSource := ctx.cardSource)
      (next, received.elim acc fun _ =>
        .powerReceived s.roundNumber s.currentSide template.modelId ctx.actorCid (some ctx.actorCid) amount.truncate :: acc))
    (cs, [])
  .done () { st with combat := state, history := st.history ++ revHist.reverse }

def modifyPowerTargetingActor (mid : ModelId) (delta : Dec) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  let some owner := cs.enemies.find? (·.hasPower mid) | return ()
  let some power := owner.powers.find? (fun p => p.modelId == mid && p.targetId == some ctx.actorCid) | return ()
  setCombat (modifyPowerCommand cs reg owner.id power.instanceId delta (some owner.id))

def removePower (tgt : EffectTarget) (pid : ModelId) : EffectM Unit := do
  let tids ← resolveTargets tgt
  let ctx ← getCtx
  modifyCombat fun cs =>
    tids.foldl (fun s tid => removePowerCommand s (ctx.behaviorReg s) tid (·.modelId == pid)) cs

def removeAllActorPowersExcept (keep : List ModelId) : EffectM Unit := do
  let ctx ← getCtx
  modifyCombat fun cs =>
    removePowersExcept cs (ctx.behaviorReg cs) ctx.actorCid keep

def setActorMaxAndCurrentHpRange (minBase maxBase minAsc maxAsc : Nat) (factor : Dec)
    (ascThreshold : Nat := 8) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let some rng := cs.nicheRng | fail "missing Niche stream for HP change"
  let (lo, hi) := if cs.ascensionLevel ≥ ascThreshold then (minAsc, maxAsc) else (minBase, maxBase)
  let (offset, next) := rng.nextInt (hi + 1 - lo)
  let hp := lo + offset
  let amount := if cs.players.length > 1 then (Dec.ofNat (hp * cs.players.length)).mul factor else Dec.ofNat hp
  setCombat (setMaxAndCurrentHp { cs with nicheRng := some next } ctx.actorCid amount)

def blockNextTurn (source : NextTurnBlock) : EffectM Unit := do
  if ← isCombatEndingM then return ()
  let ctx ← getCtx
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  let some actor := cs.findCreature ctx.actorCid | return ()
  let gain := fun state amount =>
    Sts2Model.Command.gainBlock state (ctx.behaviorReg state) ctx.actorCid amount BlockProps.card
      ctx.cardSource (cardPlay := ctx.cardPlay)
  let (next, gained, delayed) := match source with
    | .currentBlock => (cs, Dec.zero, Dec.ofNat actor.block)
    | .repeatGain amount =>
        let (state, actual) := gain cs amount
        (state, actual, actual)
    | .separateGain now later =>
        let (prepared, delayed) := modifyBlockForPlay cs reg actor later BlockProps.card
          ctx.cardSource (cardPlay := ctx.cardPlay)
        let (state, actual) := gain prepared now
        (state, actual, delayed)
  setCombat next
  if gained > Dec.zero then
    emitHistory [CombatHistoryEntryEx.blockGained cs.roundNumber cs.currentSide ctx.actorCid
      gained.truncate BlockProps.card (ctx.cardSource.map (·.instanceId))]
  let tmpl : PowerInstance :=
    { instanceId := 0, modelId := ModelId.mkPower "BLOCK_NEXT_TURN_POWER", ownerId := ctx.actorCid }
  applyPower .self tmpl delayed

def gainBlockThenReapplyPower (amount : Dec) (power : PowerInstance) : EffectM Unit := do
  let captured ← getActorPowerAmount power.modelId
  gainBlock .self amount
  if captured > 0 then
    applyPower .self power (Dec.ofInt captured)

def applyPowerAndPatch (tgt : EffectTarget) (template : PowerInstance) (amt : Dec)
    (patch : PowerInstance → List (String × Option InternalVal)) : EffectM Unit :=
  fun ctx st =>
    let (tids, cs0) := resolveEffectTargets st.combat ctx.actorCid ctx.chosenTarget tgt
    let applier := some (ctx.powerApplier.getD ctx.actorCid)
    let (csFinal, revHist) := tids.foldl (fun (s, hAcc) tid =>
      let (sRaw, appliedOpt) := Sts2Model.Command.applyPower s (ctx.behaviorReg s) template tid amt applier [] ctx.cardSource
      let s' := drainPowerReactions sRaw (ctx.behaviorReg sRaw) []
        (some fun st pid n => (drawCards st (ctx.behaviorReg st) pid n false []).1)
      match appliedOpt with
      | some p =>
          let patched := s'.patchPowerData p.ownerId p.instanceId (patch p)
          let h := CombatHistoryEntryEx.powerReceived s.roundNumber s.currentSide template.modelId
            tid applier amt.truncate
          (patched, h :: hAcc)
      | none => (s', hAcc)) (cs0, [])
    .done () { st with combat := csFinal, history := st.history ++ revHist.reverse }

def applyTargetedInstancedPower (template : PowerInstance) (targetPlayerKey : String)
    (amt : Dec) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let some targetCid := ctx.chosenTarget | return ()
  let some targetCreature := cs.findCreature targetCid | return ()
  let some targetPid := targetCreature.playerId | return ()
  let some actor := cs.findCreature ctx.actorCid | return ()
  match actor.powers.find? (fun p =>
      p.modelId == template.modelId && p.internalData.getNat? targetPlayerKey == some targetPid) with
  | some existing =>
      let reg := ctx.behaviorReg cs
      let (nextRaw, newAmt) := Sts2Model.Command.modifyPowerAmount cs reg ctx.actorCid existing.instanceId
        amt (some ctx.actorCid) []
      let next := drainPowerReactions nextRaw (ctx.behaviorReg nextRaw) []
        (some fun st pid n => (drawCards st (ctx.behaviorReg st) pid n false []).1)
      setCombat next
      if newAmt != 0 then
        emitHistory [CombatHistoryEntryEx.powerReceived cs.roundNumber cs.currentSide template.modelId
          ctx.actorCid (some ctx.actorCid) amt.truncate]
  | none =>
      applyPowerAndPatch .self template amt fun _ => [(targetPlayerKey, some (.nat targetPid))]

def playShowOff (powerAmt : Nat) : EffectM Unit := do
  let some source := (← getCtx).cardSource | return ()
  let aimAmt := 5 + source.internalData.getNatD InternalKey.showOffIncreasedAim 0
  let aimTmpl : PowerInstance :=
    { instanceId := 0, modelId := ModelId.mkPower "AIM_POWER", ownerId := 0
    , powerType := .buff, stackType := .counter, allowNegative := false, amount := 1 }
  let showOffTmpl : PowerInstance :=
    { instanceId := 0, modelId := ModelId.mkPower "SHOW_OFF_POWER", ownerId := 0
    , powerType := .buff, stackType := .counter, instanceType := .instanced, allowNegative := false, amount := 1 }
  applyPower .self aimTmpl (Dec.ofNat aimAmt)
  applyPowerAndPatch .self showOffTmpl (Dec.ofNat powerAmt) fun _ =>
    [ (InternalKey.showOffCardId, some (.nat source.instanceId))
    , (InternalKey.showOffDeckVersionId, source.deckVersionId.map .nat) ]

def endActorTurn (canBackOut : Bool := false) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  modifyCombat fun cs => setReadyToEndTurn cs pid canBackOut

-- ============================================================================
-- Card Draw, Choices, Auto-Play, & Pile Manipulation
-- ============================================================================

def awaitChoice (chooser : PlayerId) (action : CardChoiceAction)
    (minimum maximum : Nat) : EffectM (List CardInstanceId) := fun _ st =>
  .awaitChoice ⟨chooser, action, minimum, maximum⟩ st (fun ids _ st' => .done ids st')

private def drawInteractiveLoop (pid : PlayerId) : Nat → List CardInstance → EffectM (List CardInstance)
  | 0, acc => pure acc.reverse
  | n + 1, acc => do
      let ctx ← getCtx
      let cs ← getCombat
      let reg := ctx.behaviorReg cs
      if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return acc.reverse
      let some player := cs.findPlayer pid | return acc.reverse
      let some pcs := player.combatState | return acc.reverse
      if pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then return acc.reverse
      if pcs.piles.draw.isEmpty then
        if pcs.piles.discard.isEmpty then return acc.reverse
        let (shuffled, choices) := shufflePlayerDrawWithChoices cs reg pid
        setCombat shuffled
        for (spid, sCount) in choices do
          let _ ← awaitChoice spid (.moveFromPile .draw .hand .all false) sCount sCount
      let cs2 ← getCombat
      let reg2 := ctx.behaviorReg cs2
      if !cs2.isInProgress || cs2.isEnding || isCombatEnding cs2 reg2 then return acc.reverse
      let some pcs2 := (cs2.findPlayer pid).bind (·.combatState) | return acc.reverse
      if pcs2.piles.hand.length ≥ PlayerPiles.maxCardsInHand then return acc.reverse
      match pcs2.piles.draw with
      | [] => return acc.reverse
      | topCard :: restDraw =>
          let moved := cs2.updatePlayer pid fun p =>
            { p with combatState := some { pcs2 with piles := { pcs2.piles with draw := restDraw, hand := pcs2.piles.hand ++ [topCard] } } }
          let recorded := moved.recordHistory (.cardDrawn moved.turnStamp pid topCard.instanceId false topCard.cardType)
          setCombat recorded
          emitHistory [drawEffectEntry recorded pid topCard]
          let (afterEarly, shouldAuto) := dispatchAfterCardDrawnEarly recorded (ctx.behaviorReg recorded) topCard false
          setCombat afterEarly
          if shouldAuto then
            fun _ st => .autoPlay [topCard] .default false none false st (fun _ st' => .done () st')
          let csPost ← getCombat
          let afterDraw := dispatchAfterCardDrawnOne csPost (ctx.behaviorReg csPost) topCard false
          setCombat afterDraw
          drawInteractiveLoop pid n (topCard :: acc)

def draw (count : Nat) : EffectM (List CardInstance) := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return []
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if !hasInteractiveDrawOrShuffleHook cs reg then
    fun ctx st =>
      let (next, drawn) := drawCards st.combat (ctx.behaviorReg st.combat) pid count
      let entries := drawn.map (drawEffectEntry next pid)
      .done drawn { st with combat := next, history := st.history ++ entries }
  else
    if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return []
    let some player := cs.findPlayer pid | return []
    if !(shouldDraw cs reg player false []).1 then return []
    drawInteractiveLoop pid count []

def discardFromHand (count : Nat) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid .discardHand count count

def discardOrExhaustCurseFromHand : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid .discardOrExhaustCurseHand 1 1

def exhaustFromHand (count : Nat) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid .exhaustHand count count

def exhaustUpToFromHand (maximum : Nat) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid .exhaustHand 0 maximum

def moveFromCombatPile (origin dest : PileType) (filter : CardChoiceFilter := .all)
    (top : Bool := false) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid (.moveFromPile origin dest filter top) 1 1

def moveFromCombatPileFreeThisTurn (origin dest : PileType) (filter : CardChoiceFilter := .all)
    (top : Bool := false) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let chosen ← awaitChoice pid (.moveFromPile origin dest filter top) 1 1
  if let some cid := chosen.head? then
    modifyCombat fun cs => cs.updatePlayer pid fun p =>
      { p with combatState := p.combatState.map fun pcs =>
          { pcs with piles := pcs.piles.mapCards fun c =>
              if c.instanceId == cid then c.setToFreeThisTurn else c } }

def chooseHandFreeThisCombat : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let chosen ← awaitChoice pid (.pickFromHand .costsEnergyOrStars) 1 1
  if let some cid := chosen.head? then
    modifyCombat fun cs => cs.updatePlayer pid fun p =>
      { p with combatState := p.combatState.map fun pcs =>
          { pcs with piles := pcs.piles.mapCards fun c =>
              if c.instanceId == cid then c.setToFreeThisCombat else c } }

def returnChosenDiscardToHand (maximum : Nat) (optional : Bool := false) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let space ← getHandSpace
  let count := min maximum space
  if count > 0 then
    let _ ← awaitChoice pid (.moveFromPile .discard .hand) (if optional then 0 else count) count

def takeCardFromAllyDraw : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some chooser := livingAllyPlayer cs pid ctx.chosenTarget | return ()
  let _ ← awaitChoice chooser (.moveFromPile .draw .hand) 1 1

def exhaustFromCombatPile (origin : PileType) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid (.exhaustFromPile origin) 1 1

def cloneFromHand (filter : CardChoiceFilter) (copies : Nat) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid (.cloneFromHand filter copies) 1 1

def addKeywordToHand (keyword : CardKeyword) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid (.addKeywordToHand keyword) 1 1

def giveSingleTurnSly : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid .giveSingleTurnSly 1 1

def addHandReplay (count combatCost : Int) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid (.addHandReplay count combatCost) 1 1

def chooseHandUpgrade : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid .upgradeHand 1 1

def transformChosen (origin : PileType) (entry : String) (minimum maximum : Nat)
    (upgrade : ReplacementUpgrade := .none) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid (.transformFromPile origin entry upgrade) minimum maximum

def transformAllInHand (pred : CardInstance → Bool) (entry : String)
    (upgrade : ReplacementUpgrade := .none) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let hand := ((cs.findPlayer pid).bind (·.combatState)).elim [] (·.piles.hand)
  let sourceId := ctx.cardSource.map (·.instanceId)
  let targets := hand.filter fun c => some c.instanceId != sourceId && pred c
  for card in targets do
    let s ← getCombat
    match transformCombatCard ctx.behaviorReg s pid card.instanceId entry upgrade with
    | .error e => throw e
    | .ok (next, replacement) =>
        setCombat next
        if let some id := replacement then
          emitHistory [.cardGenerated next.roundNumber next.currentSide pid id (some pid)]

def autoPlayCards (cards : List CardInstance) (type : AutoPlayType := .default)
    (forceExhaust : Bool := false) (forcedTarget : Option CreatureId := none)
    (upgradeBeforePlay : Bool := false) : EffectM Unit := fun _ st =>
  if cards.isEmpty then .done () st
  else .autoPlay cards type forceExhaust forcedTarget upgradeBeforePlay st (fun _ st' => .done () st')

def autoPlayFromPile (pile : PileType) (pred : CardInstance → Bool) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  let sourceId := ctx.cardSource.map (·.instanceId)
  let cards := (pcs.piles.getPile pile).filter fun c =>
    some c.instanceId != sourceId && pred c
  autoPlayCards cards .default false none false

def upgradeRandomInPile (pile : PileType) (count : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  let eligible := (pcs.piles.getPile pile).filter (canOfferCardUpgradeWith ctx.upgradeSpec)
  match takeRandomCombatCards cs eligible count with
  | .error e => throw e
  | .ok (next, picked) =>
      setCombat next
      if !picked.isEmpty then
        let chosenIds := picked.map (·.instanceId)
        match upgradeCombatPileCards next (ctx.behaviorReg next) pid [pile] (fun c => chosenIds.contains c.instanceId) with
        | .error e => throw e
        | .ok upgraded => setCombat upgraded

def moveRandomFromPileToHand (pile : PileType) (pred : CardInstance → Bool)
    (maxCount : Option Nat := none) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return ()
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  let space := PlayerPiles.maxCardsInHand - pcs.piles.hand.length
  let count := maxCount.elim space (fun m => min m space)
  if count == 0 then return ()
  let eligible := (pcs.piles.getPile pile).filter pred
  match takeRandomCombatCards cs eligible count with
  | .error e => throw e
  | .ok (next, picked) =>
      let moved := picked.foldl (fun state card =>
        state.updatePlayer pid fun p =>
          { p with combatState := p.combatState.map fun st =>
              let dest := if st.piles.hand.length ≥ PlayerPiles.maxCardsInHand then .discard else .hand
              { st with piles := (moveCard st.piles card.instanceId dest .bottom).1 } }) next
      setCombat moved

def transformRandomInHand (pred : CardInstance → Bool) (entry : String) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  let matching := pcs.piles.hand.filter pred
  if matching.isEmpty then return ()
  match stableShuffleCombatCards cs matching with
  | .error e => throw e
  | .ok (shuffledCs, shuffled) =>
      setCombat shuffledCs
      if let some chosen := shuffled.head? then
        match transformCombatCard ctx.behaviorReg shuffledCs pid chosen.instanceId entry .none with
        | .error e => throw e
        | .ok (next, replacement) =>
            setCombat next
            if let some id := replacement then
              emitHistory [.cardGenerated next.roundNumber next.currentSide pid id (some pid)]

def autoPlayRandomFromPile (pile : PileType) (pred : CardInstance → Bool)
    (repeatCount : Nat := 1) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let sourceId := ctx.cardSource.map (·.instanceId)
  for _ in [:repeatCount] do
    let cs ← getCombat
    let reg := ctx.behaviorReg cs
    if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return ()
    let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
    let candidates := (pcs.piles.getPile pile).filter fun c =>
      some c.instanceId != sourceId && pred c
    let playable := candidates.filter fun c => !c.hasKeyword .unplayable
    match stableShuffleCombatCards cs playable with
    | .error e => throw e
    | .ok (cs1, shuffledPlayable) =>
        match shuffledPlayable.head? with
        | some card =>
            setCombat cs1
            autoPlayCards [card] .default false
        | none =>
            match stableShuffleCombatCards cs1 candidates with
            | .error e => throw e
            | .ok (cs2, shuffledAll) =>
                setCombat cs2
                if let some card := shuffledAll.head? then
                  autoPlayCards [card] .default false

def autoPlayRandomAttacksFromDiscard (count : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs0 ← getCombat
  let some pcs0 := (cs0.findPlayer pid).bind (·.combatState) | return ()
  let eligible := pcs0.piles.discard.filter fun c =>
    c.cardType == .attack && !c.hasKeyword .unplayable
  match stableShuffleCombatCards cs0 eligible with
  | .error e => throw e
  | .ok (cs1, shuffled) =>
      setCombat cs1
      for cid in (shuffled.take count).map (·.instanceId) do
        let cs ← getCombat
        let reg := ctx.behaviorReg cs
        if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return ()
        let some pcs := (cs.findPlayer pid).bind (·.combatState) | continue
        let some card := pcs.piles.findCard cid | continue
        if card.targetType == .anyEnemy then
          let targets := cs.hittableEnemies
          if targets.isEmpty then
            autoPlayCards [card] .default false none
          else
            let (idx, nextRng) := cs.rng.nextInt targets.length
            setCombat { cs with rng := nextRng }
            autoPlayCards [card] .default false (targets[idx]?.map (·.id))
        else
          autoPlayCards [card] .default false none

def chooseFromRandomInDrawToHand (sampleCount : Nat) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  match stableShuffleCombatCards cs pcs.piles.draw with
  | .error e => throw e
  | .ok (next, shuffled) =>
      setCombat next
      let opts := (shuffled.take sampleCount).map (·.instanceId)
      if !opts.isEmpty then
        let _ ← awaitChoice pid (.moveFromPile .draw .hand (.inIds opts) false) 1 1

def scryTopDrawPickOneDiscardRest (count : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs0 ← getCombat
  let reg0 := ctx.behaviorReg cs0
  let some pcs0 := (cs0.findPlayer pid).bind (·.combatState) | return ()
  let prepared :=
    if pcs0.piles.draw.isEmpty then
      shuffleIfDrawEmpty cs0 reg0 pid
    else if pcs0.piles.draw.length < count && !pcs0.piles.discard.isEmpty then
      let already := pcs0.piles.draw.map (·.instanceId)
      let shuffled := shufflePlayerDraw cs0 reg0 pid
      shuffled.updatePlayer pid fun p =>
        { p with combatState := p.combatState.map fun pcs =>
            let piles := already.reverse.foldl (fun ps cid =>
              if ps.draw.any (·.instanceId == cid) then (moveCard ps cid .draw .top).1 else ps) pcs.piles
            { pcs with piles } }
    else cs0
  setCombat prepared
  let some pcs1 := (prepared.findPlayer pid).bind (·.combatState) | return ()
  let topIds := (pcs1.piles.draw.take count).map (·.instanceId)
  if topIds.isEmpty then return ()
  let picked ← awaitChoice pid (.moveFromPile .draw .hand (.inIds topIds) false) 1 1
  let cs2 ← getCombat
  let some pcs2 := (cs2.findPlayer pid).bind (·.combatState) | return ()
  let restCards := topIds.filterMap fun cid =>
    if picked.contains cid then none else pcs2.piles.draw.find? (·.instanceId == cid)
  if !restCards.isEmpty then
    let (next, hist, sly) := execDiscard cs2 ctx.behaviorReg restCards
    setCombat next
    emitHistory hist
    autoPlayCards sly .slyDiscard false

def choosePlayableSkillAndAutoPlay (repeatCount : Nat) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let picked ← awaitChoice pid (.pickFromHand .playableSkill) 1 1
  let some cid := picked.head? | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  if let some card := pcs.piles.findCard cid then
    autoPlayCards (List.replicate repeatCount card) .default false

def setTransformAfterPlayIfLast (entry : String) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let some source := ctx.cardSource | return ()
  if ctx.cardPlay.any (fun p => p.playIndex + 1 == p.playCount) then
    modifyCombat fun cs => cs.updatePlayer pid fun p =>
      { p with combatState := p.combatState.map fun pcs =>
          { pcs with piles := pcs.piles.mapCards fun c =>
              if c.instanceId == source.instanceId then
                { c with internalData := c.internalData.set InternalKey.transformAfterPlay (.str entry) }
              else c } }

def autoPlayDrawTop (count : Nat) (forceExhaust : Bool := false)
    (upgrade : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if count == 0 || !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return ()
  let mod : Option (CardInstance → Except String CardInstance) :=
    if upgrade then some (upgradeCardWith ctx.upgradeSpec) else none
  match reserveDrawTopForAutoPlay cs reg pid count mod with
  | .error e => throw e
  | .ok (combat, cards) =>
      setCombat combat
      autoPlayCards cards .default forceExhaust

def discardAllHand (redraw : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let hand := ((cs.findPlayer pid).bind (·.combatState)).elim [] (·.piles.hand)
  let sourceId := ctx.cardSource.map (·.instanceId)
  let cards := if sourceId.isSome then hand.filter (fun c => some c.instanceId != sourceId) else hand
  let (next, hist, sly) := execDiscard cs ctx.behaviorReg cards
  setCombat next
  emitHistory hist
  if redraw && !hist.isEmpty then
    let _ ← draw cards.length
  autoPlayCards sly .slyDiscard false

def discardAllHandAndDraw (drawCount : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let hand := ((cs.findPlayer pid).bind (·.combatState)).elim [] (·.piles.hand)
  let sourceId := ctx.cardSource.map (·.instanceId)
  let cards := if sourceId.isSome then hand.filter (fun c => some c.instanceId != sourceId) else hand
  if cards.isEmpty then
    let _ ← draw drawCount
  else
    let (next, hist, sly) := execDiscard cs ctx.behaviorReg cards
    setCombat next
    emitHistory hist
    let _ ← draw drawCount
    autoPlayCards sly .slyDiscard false

def discardChosenHandAndDraw : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let chosen ← awaitChoice pid (.pickFromHand .all) 0 999999999
  if chosen.isEmpty then return ()
  let cs ← getCombat
  let cards := selectedHandCards cs pid chosen
  if cards.isEmpty then return ()
  let (next, hist, sly) := execDiscard cs ctx.behaviorReg cards
  setCombat next
  emitHistory hist
  let _ ← draw cards.length
  autoPlayCards sly .slyDiscard false

def rebootHand (drawCount : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg ||
      !((cs.findPlayer pid).bind (fun p => cs.findCreature p.creatureId)).any Creature.isAlive then
    return ()
  let sourceId := ctx.cardSource.map (·.instanceId)
  let moved := cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        let ids := (pcs.piles.hand.filter fun c => some c.instanceId != sourceId).map (·.instanceId)
        let piles := ids.foldl (fun acc cid => (moveCard acc cid .draw .bottom).1) pcs.piles
        { pcs with piles } }
  setCombat (shufflePlayerDraw moved (ctx.behaviorReg moved) pid)
  let _ ← draw drawCount

def drawAndDiscardFiltered (count : Nat)
    (shouldDiscard : CombatState → BehaviorRegistry → CardInstance → Bool) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let drawn ← draw count
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  let hand := ((cs.findPlayer pid).bind (·.combatState)).elim [] (·.piles.hand)
  let toDiscard := drawn.filterMap fun d =>
    (hand.find? (·.instanceId == d.instanceId)).filter (shouldDiscard cs reg)
  if !toDiscard.isEmpty then
    let (next, hist, sly) := execDiscard cs ctx.behaviorReg toDiscard
    setCombat next
    emitHistory hist
    autoPlayCards sly .slyDiscard false

def exhaustSelectedIds (ids : List CardInstanceId) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let (next, hist) := exhaustSelected cs (ctx.behaviorReg cs) pid ids
  setCombat next
  emitHistory hist

def exhaustHandMatching (pred : CardInstance → Bool) : EffectM Nat := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return 0
  let cs ← getCombat
  let hand := ((cs.findPlayer pid).bind (·.combatState)).elim [] (·.piles.hand)
  let sourceId := ctx.cardSource.map (·.instanceId)
  let matched := hand.filter fun c => some c.instanceId != sourceId && pred c
  if !matched.isEmpty then
    exhaustSelectedIds (matched.map (·.instanceId))
  return matched.length

def exhaustSelf : EffectM Unit := do
  let ctx ← getCtx
  if let (some pid, some card) := (ctx.actorPid, ctx.cardSource) then
    let cs ← getCombat
    let (next, hist) := exhaustSelected cs (ctx.behaviorReg cs) pid [card.instanceId]
    setCombat next
    emitHistory hist

def exhaustHandThenAutoPlayDrawTop (upgrade : Bool) : EffectM Unit := do
  let ids ← getAllHandIds
  exhaustSelectedIds ids
  autoPlayDrawTop ids.length false upgrade

def exhaustNonAttacksForBlock (amt : Dec) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  for card in pcs.piles.hand do
    if card.cardType != .attack then
      let s ← getCombat
      let (exhausted, moved) := exhaustCard s (ctx.behaviorReg s) pid card.instanceId
      if moved.isSome then
        emitHistory [.cardExhausted s.roundNumber s.currentSide pid card.instanceId]
      setCombat exhausted
      if !(← isCombatEndingM) then
        gainBlock .self amt BlockProps.card

def drawThroughType (kind : CardType) : EffectM Unit := do
  let space ← getHandSpace
  for _ in [:space] do
    let drawn ← draw 1
    let some card := drawn.head? | break
    if card.cardType != kind then break

def drawThenBlockIfType (kind : CardType) (amount : Dec) : EffectM Unit := do
  let drawn ← draw 1
  if let some card := drawn.head? then
    if card.cardType == kind then
      gainBlock .self amount BlockProps.card

def drawAndGainEnergyIfHandEmpty (draws energy : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  if pcs.piles.hand.any (fun c => !ctx.cardSource.any (·.instanceId == c.instanceId)) then
    return ()
  for _ in [:draws] do
    let _ ← draw 1
  let s ← getCombat
  setCombat (gainPlayerEnergy s (ctx.behaviorReg s) pid (Dec.ofNat energy))

def drawIfNoAttacks (count : Nat) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let cs ← getCombat
  if ((cs.findPlayer pid).bind (·.combatState)).any (fun pcs => !pcs.piles.hand.any (·.cardType == .attack)) then
    let _ ← draw count

def upgradeCombatCards (pile : Option PileType := none) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let piles := pile.elim [.hand, .draw, .discard, .exhaust, .play] (· :: [])
  let pred := fun card => ctx.cardSource.all (·.instanceId != card.instanceId)
  match upgradeCombatPileCards cs (ctx.behaviorReg cs) pid piles pred with
  | .error e => throw e
  | .ok next => setCombat next

def randomCardEffect (pile : PileType) (filter : CardChoiceFilter) (effect : RandomCardEffect)
    (prefer : Option CardChoiceFilter := none) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  let cards := pcs.piles.getPile pile
  let reg := ctx.behaviorReg cs
  let eligible := match filter with
    | .all => cards
    | _ => cards.filter (filter.matches cs reg ctx.upgradeSpec)
  let candidates := prefer.elim eligible fun preference =>
    let preferred := eligible.filter (preference.matches cs reg ctx.upgradeSpec)
    if preferred.isEmpty then eligible else preferred
  let (sampled, chosen) ← match sampleCombatCard cs candidates with
    | .error e => throw e
    | .ok pair => pure pair
  setCombat sampled
  let some card := chosen | return ()
  match effect with
  | .exhaust =>
      let (next, hist) := exhaustSelected sampled (ctx.behaviorReg sampled) pid [card.instanceId]
      setCombat next
      emitHistory hist
  | .addReplay amount =>
      let idx := cards.findIdx (·.instanceId == card.instanceId)
      let updated := { card with baseReplayCount := card.baseReplayCount + amount }
      let piles := pcs.piles.setPile pile (cards.set idx updated)
      setCombat (sampled.updatePlayer pid fun p => { p with combatState := some { pcs with piles } })

def returnCardsToHand (selection : HandReturn) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg ||
      !(cs.findCreature ctx.actorCid).any Creature.isAlive then
    return ()
  setCombat (cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        let gather (pile : List CardInstance) (matchesCard : CardInstance → Bool)
            (tail : List CardInstanceId := []) :=
          pile.foldr (fun card rest => if matchesCard card then card.instanceId :: rest else rest) tail
        let piles := pcs.piles
        let ids := match selection with
          | .zeroEnergyFromDiscard =>
              gather piles.discard fun card =>
                (card.cardType == CardType.attack || card.cardType == CardType.skill ||
                    card.cardType == CardType.power) &&
                  !card.energyCost.costsX && effectiveEnergyCost cs reg card == 0
          | .modelFromOutsideHand model =>
              let isModel := fun (card : CardInstance) => card.modelId == model
              gather piles.draw isModel (gather piles.discard isModel
                (gather piles.exhaust isModel (gather piles.play isModel)))
        let final := ids.foldl (fun current id => (moveExistingCardToHand current id).1) piles
        { pcs with piles := final } })

private def generateCardBatch (ctx : EffectCtx) (cs : CombatState) (creator : Option PlayerId)
    (owners : List PlayerId) (entry : String) (pile : PileType) (pos : CardPilePosition)
    (count : Nat) (upgraded : Bool) : CombatState × List CombatHistoryEntryEx := Id.run do
  let mut allocated := cs
  let mut cards := #[]
  for _ in [:count] do
    for pid in owners do
      if let some card := ctx.cardFactory entry pid allocated.nextInstanceId then
        cards := cards.push (if upgraded then { card with upgradeLevel := 1 } else card)
        allocated := allocated.allocInstanceId.2
  -- Allocate all instances before a generation listener can allocate an ID of its own.
  let (next, revHist) := cards.foldl (fun (s, hs) card =>
    let h := CombatHistoryEntryEx.cardGenerated s.roundNumber s.currentSide card.ownerId card.instanceId creator
    (finishGeneratedCard ctx.behaviorReg s card creator pile pos, h :: hs)) (allocated, [])
  return (next, revHist.reverse)

def addGeneratedCard (entry : String) (pile : PileType) (count : Nat := 1)
    (pos : CardPilePosition := .bottom) (upgraded : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  if !cs.isInProgress || !pile.isCombatPile then return ()
  let pids := ctx.actorPid.elim (cs.players.map (·.playerId)) (fun pid => [pid])
  let (next, hist) := generateCardBatch ctx cs ctx.effectiveCreator pids entry pile pos count upgraded
  setCombat next
  emitHistory hist

def addGeneratedCardFor (owner : PlayerId) (entry : String) (pile : PileType) (count : Nat := 1)
    (pos : CardPilePosition := .bottom) (upgraded : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  if !cs.isInProgress || !pile.isCombatPile then return ()
  let (next, hist) := generateCardBatch ctx cs ctx.effectiveCreator [owner] entry pile pos count upgraded
  setCombat next
  emitHistory hist

def addGeneratedCardsToPlayers (entry : String)
    (groups : List (PileType × CardPilePosition × AscensionVal))
    (livingOnly : Bool := true) : EffectM Unit := fun ctx st =>
  if !st.combat.isInProgress then .done () st
  else Id.run do
    let initial := st.combat
    let mut state := initial
    let mut history := #[]
    for c in initial.allCreatures do
      if let some pid := c.playerId then
        if !livingOnly || (state.findCreature c.id).any Creature.isAlive then
          for (pile, pos, amount) in groups do
            if !pile.isCombatPile then continue
            for _ in [:(amount.eval initial.ascensionLevel).toNat] do
              let reg := ctx.behaviorReg state
              if !state.isInProgress || state.isEnding || isCombatEnding state reg then break
              let some card := ctx.cardFactory entry pid state.nextInstanceId
                | return .fail s!"unknown generated card: {entry}" st
              history := history.push (.cardGenerated state.roundNumber state.currentSide pid card.instanceId ctx.effectiveCreator)
              state := finishGeneratedCard ctx.behaviorReg state.allocInstanceId.2 card ctx.effectiveCreator pile pos
    return .done () { st with combat := state, history := st.history ++ history.toList }

def addGeneratedCardPlacements (entry : String)
    (placements : List (PileType × CardPilePosition)) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let first := cs.nextInstanceId
  let some template := ctx.cardFactory entry pid first | return ()
  let allocated := { cs with nextInstanceId := first + placements.length }
  let (next, _, revHist) := placements.foldl (fun (s, id, hs) (pile, pos) =>
    if !s.isInProgress || !pile.isCombatPile then (s, id + 1, hs)
    else
      let card := { template with instanceId := id }
      let h := CombatHistoryEntryEx.cardGenerated s.roundNumber s.currentSide pid id ctx.effectiveCreator
      (finishGeneratedCard ctx.behaviorReg s card ctx.effectiveCreator pile pos, id + 1, h :: hs))
    (allocated, first, [])
  setCombat next
  emitHistory revHist.reverse

def createShivsFor (targetPid : PlayerId) (count : Nat)
    (upgradeAfterInsertion : Bool := false)
    (enchantAfterInsertion : Option EnchantmentInstance := none) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  if count == 0 || !cs.isInProgress || cs.isEnding || isCombatEnding cs (ctx.behaviorReg cs) then return ()
  let (next, hist) := generateCardBatch ctx cs ctx.effectiveCreator [targetPid] "SHIV" .hand .bottom count false
  if (!upgradeAfterInsertion && enchantAfterInsertion.isNone) || hist.isEmpty ||
      next.isEnding || isCombatEnding next (ctx.behaviorReg next) then
    setCombat next
    emitHistory hist
  else
    let shiv := ModelId.mkCard "SHIV"
    let finishCard (card : CardInstance) : CardInstance :=
      if cs.nextInstanceId ≤ card.instanceId && card.instanceId < cs.nextInstanceId + count &&
          card.modelId == shiv then
        let c1 := if upgradeAfterInsertion && card.upgradeLevel == 0 then
          { card with upgradeLevel := 1, baseDamage := card.baseDamage.add (Dec.ofInt 2) }
        else card
        match enchantAfterInsertion with
        | some ench => { c1 with enchantment := some ench }
        | none => c1
      else card
    let finished := next.updatePlayer targetPid fun p =>
      { p with combatState := p.combatState.map fun pcs =>
          { pcs with piles := pcs.piles.mapCards finishCard } }
    setCombat finished
    emitHistory hist

def createShivs (count : Nat) (upgradeAfterInsertion : Bool := false)
    (enchantAfterInsertion : Option EnchantmentInstance := none) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  createShivsFor pid count upgradeAfterInsertion enchantAfterInsertion

def createShivsForChosenPlayer (count : Nat) (upgradeAfterInsertion : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let targetPid := (ctx.chosenTarget.bind cs.findCreature).bind (·.playerId) |>.orElse fun _ => ctx.actorPid
  let some pid := targetPid | return ()
  createShivsFor pid count upgradeAfterInsertion none

def autoPlayExhaustedTagged (tag : CardTag) (upgradeBeforePlay : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let cards := ((cs.findPlayer pid).bind (·.combatState)).elim [] fun pcs =>
    pcs.piles.exhaust.filter (·.hasTag tag)
  autoPlayCards cards .default false ctx.chosenTarget upgradeBeforePlay

def chooseHandForNightmare (powerId : ModelId) (amount : Int) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  let _ ← awaitChoice pid (.storeInPower powerId amount) 1 1

def triggerPoisonAllHittableEnemies : EffectM Unit := do
  let ctx ← getCtx
  let cs0 ← getCombat
  for eid in cs0.hittableEnemies.map (·.id) do
    let cs ← getCombat
    let reg := ctx.behaviorReg cs
    if cs.isInProgress && !cs.isEnding && !isCombatEnding cs reg then
      if let some enemy := (cs.findCreature eid).filter Creature.isAlive then
        if let some poison := enemy.powers.find? (·.modelId == ModelId.mkPower "POISON_POWER") then
          setCombat (Sts2Model.Command.triggerPoison cs reg eid poison.instanceId [])

def discardAllHandForShivs (upgradeAfterInsertion : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let hand := ((cs.findPlayer pid).bind (·.combatState)).elim [] (·.piles.hand)
  let sourceId := ctx.cardSource.map (·.instanceId)
  let cards := if sourceId.isSome then hand.filter (fun c => some c.instanceId != sourceId) else hand
  let handSize := cards.length
  let (next, hist, sly) := execDiscard cs ctx.behaviorReg cards
  setCombat next
  emitHistory hist
  autoPlayCards sly .slyDiscard false
  createShivs handSize upgradeAfterInsertion

private def fatalAttackWith (damage : Dec) (onFatal : PlayerId → EffectM Unit) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  let shouldTriggerFatal := (ctx.chosenTarget.bind cs.findCreature).any fun t =>
    Hook.shouldOwnerDeathTriggerFatal cs reg t
  let resultsOpt ← attackWithResults .chosenTarget damage 1
  if shouldTriggerFatal && resultsOpt.any (·.any (·.wasTargetKilled)) then
    if let some pid := ctx.actorPid then
      onFatal pid

def fatalAttackForCardReward (damage : Dec) (powerId : ModelId) : EffectM Unit := do
  let ctx ← getCtx
  fatalAttackWith damage fun pid => do
    modifyCombat fun s => { s with extraCardRewards := s.extraCardRewards ++ [pid] }
    applyPower .self
      { instanceId := 0, modelId := powerId, ownerId := ctx.actorCid,
        powerType := .buff, stackType := .counter } (Dec.ofInt 1)

def fatalAttackForMaxHp (damage : Dec) (maxHpGain : Dec) : EffectM Unit :=
  fatalAttackWith damage fun _ => gainMaxHp .self maxHpGain

def fatalAttackForGold (damage : Dec) (goldGain : Nat) : EffectM Unit :=
  fatalAttackWith damage fun pid => do
    let ctx ← getCtx
    modifyCombat fun s => gainPlayerGoldWithHooks s ctx.behaviorReg pid goldGain

def cloneSourceToDiscard (cost : Option Int := none) : EffectM Unit := do
  let ctx ← getCtx
  let some source := ctx.cardSource | return ()
  let cs ← getCombat
  if !cs.isInProgress then return ()
  let pcs := (cs.findPlayer source.ownerId).bind (·.combatState)
  let live := pcs.bind (fun p => p.piles.play.find? (·.instanceId == source.instanceId))
  let (next, hist) := cloneToPile ctx.behaviorReg cs (live.getD source) source.ownerId .discard cost
  setCombat next
  emitHistory [hist]

def exhaustTaggedForShot (tag : CardTag) (upgraded : Bool) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let ids ← getUnexhaustedCardIds (·.hasTag tag)
  exhaustSelectedIds ids
  let cs ← getCombat
  let (instanceId, allocated) := cs.allocInstanceId
  let some card := ctx.cardFactory "THE_SHOT" pid instanceId | return ()
  if !allocated.isInProgress then
    setCombat allocated
    return ()
  let card :=
    { card with
      upgradeLevel := if upgraded then 1 else 0
      internalData := card.internalData.setOptNat InternalKey.florescenceExhausted (some ids.length) }
  let next := finishGeneratedCard ctx.behaviorReg allocated card ctx.actorPid .hand .bottom
  let event := CombatHistoryEntryEx.cardGenerated allocated.roundNumber allocated.currentSide pid instanceId ctx.actorPid
  setCombat next
  emitHistory [event]

def addPlayedCardCombatCost (amount : Int) : EffectM Unit := do
  let ctx ← getCtx
  match ctx.actorPid, ctx.cardSource with
  | some pid, some source =>
      modifyCombat fun cs => cs.updatePlayer pid fun p =>
        { p with combatState := p.combatState.map fun pcs =>
            let play := pcs.piles.play.map fun c =>
              if c.instanceId == source.instanceId then { c with energyCost := c.energyCost.addThisCombat amount }
              else c
            { pcs with piles.play := play } }
  | _, _ => return ()

def setPlayedCardCombatCost (cost : Int) : EffectM Unit := do
  let ctx ← getCtx
  match ctx.actorPid, ctx.cardSource with
  | some pid, some source =>
      modifyCombat fun cs => cs.updatePlayer pid fun p =>
        { p with combatState := p.combatState.map fun pcs =>
            let play := pcs.piles.play.map fun c =>
              if c.instanceId == source.instanceId then { c with energyCost := c.energyCost.setThisCombat cost }
              else c
            { pcs with piles.play := play } }
  | _, _ => return ()

def freeHandThisTurn : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  modifyCombat fun cs => cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs => { pcs with piles.hand := pcs.piles.hand.map fun c =>
        if c.energyCost.costsX then c else c.setToFreeThisTurn } }

def modifyHandEnergyCosts (modifier : LocalCostModifier) (kind : Option CardType := none)
    (skipEnergyX : Bool := false) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  modifyCombat fun cs => cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs => { pcs with piles.hand := pcs.piles.hand.map fun c =>
        if (!skipEnergyX || !c.energyCost.costsX) && (kind.isNone || kind == some c.cardType) then
          { c with energyCost := c.energyCost.addModifier modifier }
        else c } }

def addTaggedReplay (tag : CardTag) (count : Int) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  modifyCombat fun cs => cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        { pcs with piles := pcs.piles.mapCards fun c =>
            if c.hasTag tag then { c with baseReplayCount := c.baseReplayCount + count } else c } }

def randomizeHandEnergyCosts : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  modifyCombat fun cs => Sts2Model.Command.randomizeHandEnergyCosts cs pid

def escalateCardDamage (mid : ModelId) (delta : Dec) : EffectM Unit := do
  let ctx ← getCtx
  modifyCombat fun cs =>
    let players := cs.players.map fun (p : Player) =>
      { p with combatState := p.combatState.map fun (pcs : PlayerCombatState) =>
        { pcs with piles := pcs.piles.mapCards (fun c =>
          if c.modelId == mid then c.addCombatBaseDamage delta else c) } }
    ({ cs with players }).updateCreature ctx.actorCid fun (c : Creature) =>
      { c with monster := c.monster.map (fun (m : MonsterInfo) => { m with escalation := m.escalation + 1 }) }

private def updateOwnCards (f : CardInstance → CardInstance) (pred : CardInstance → Bool)
    (deckCardId : Option CardInstanceId := none) : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  modifyCombat fun cs => cs.updatePlayer pid fun p =>
    { p with
      combatState := p.combatState.map fun pcs =>
        { pcs with piles := pcs.piles.mapCards fun c => if pred c then f c else c }
      deck := match deckCardId with
        | none => p.deck
        | some did => p.deck.map fun c => if c.instanceId == did then f c else c }

def addCombatDamageToMatching (pred : CardInstance → Bool) (delta : Dec) : EffectM Unit :=
  updateOwnCards (·.addCombatBaseDamage delta) pred

def addCombatDamageToSource (delta : Dec) (updateDeck : Bool := false) : EffectM Unit := do
  let some source := (← getCtx).cardSource | return ()
  let deckId := if updateDeck then source.deckVersionId else none
  updateOwnCards (·.addCombatBaseDamage delta) (·.instanceId == source.instanceId) deckId

def addCombatBlockToSource (delta : Dec) (updateDeck : Bool := false) : EffectM Unit := do
  let some source := (← getCtx).cardSource | return ()
  let deckId := if updateDeck then source.deckVersionId else none
  updateOwnCards (·.addCombatBaseBlock delta) (·.instanceId == source.instanceId) deckId

def exhaustRandomHandAttackAndAddDamage : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  let attacks := pcs.piles.hand.filter (·.cardType == .attack)
  match sampleCombatCard cs attacks with
  | .error e => throw e
  | .ok (next, picked?) =>
      setCombat next
      if let some picked := picked? then
        let reg := ctx.behaviorReg next
        let dmg := (Hook.modifyDamage next reg none (next.findCreature ctx.actorCid)
          picked.baseDamage DamageProps.card (some picked) .all).1
        addCombatDamageToSource dmg false
        exhaustSelectedIds [picked.instanceId]

def removeSourceDeckVersion : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let some source := ctx.cardSource | return ()
  if let some did := source.deckVersionId then
    modifyCombat fun cs => cs.updatePlayer pid fun p =>
      { p with
        deck := p.deck.filter (·.instanceId != did)
        combatState := p.combatState.map fun pcs =>
          { pcs with piles := pcs.piles.mapCards fun c =>
              if c.instanceId == source.instanceId then { c with deckVersionId := none } else c } }

-- ============================================================================
-- Resources, Orbs, Mechanics, & Team Iteration
-- ============================================================================

def gainEnergy (amt : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  modifyCombat fun cs => gainPlayerEnergy cs (ctx.behaviorReg cs) pid (Dec.ofNat amt)

def gainCurrentEnergy : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  modifyCombat fun cs =>
    let energy := (cs.findPlayer pid |>.bind (·.combatState)).elim 0 (·.energy)
    gainPlayerEnergy cs (ctx.behaviorReg cs) pid (Dec.ofNat energy)

def gainStars (amt : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let (next, accepted) := gainPlayerStars cs (ctx.behaviorReg cs) pid amt
  setCombat next
  if accepted && amt > 0 then
    emitHistory [CombatHistoryEntryEx.starsModified cs.roundNumber cs.currentSide pid (amt : Int)]

def channelOrb (kind : OrbKind) (count : Nat := 1) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let rec run (n : Nat) (s : CombatState) (hist : List CombatHistoryEntryEx) :=
    match n with
    | 0 => (s, hist.reverse)
    | k + 1 =>
        let next := Sts2Model.Command.channelOrb s (ctx.behaviorReg s) pid kind
        if next.nextInstanceId > s.nextInstanceId then
          run k next (.orbChanneled s.roundNumber s.currentSide pid kind :: hist)
        else (next, hist.reverse)
  let (next, hist) := run count cs []
  setCombat next
  emitHistory hist

private def randomOrbKindFromIndex : Nat → OrbKind
  | 0 => .lightning
  | 1 => .frost
  | 2 => .dark
  | 3 => .plasma
  | _ => .glass

def channelRandomOrbs (count : Nat) : EffectM Unit := do
  for _ in [:count] do
    let cs ← getCombat
    if !cs.isInProgress || cs.isEnding || isCombatEnding cs ((← getCtx).behaviorReg cs) then return ()
    let some rng := cs.combatOrbsRng | throw "missing combat orb generation RNG"
    let (idx, nextRng) := rng.nextInt 5
    setCombat { cs with combatOrbsRng := some nextRng }
    channelOrb (randomOrbKindFromIndex idx) 1

def evokeOrb (count : Nat := 1) (mode : OrbEvokeMode := .each) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let rec evoke (k : Nat) (s : CombatState) : CombatState :=
    match k with
    | 0 => s
    | n + 1 =>
        let ready := if mode == .twiceEach then
            Sts2Model.Command.evokeNextOrb s (ctx.behaviorReg s) pid false
          else s
        evoke n (Sts2Model.Command.evokeNextOrb ready (ctx.behaviorReg ready) pid (mode != .last || n == 0))
  setCombat (evoke count cs)

def activateOrbKindPassives (kind : OrbKind) (repetitions : Nat)
    (atChosenTarget : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return ()
  let target := if atChosenTarget then ctx.chosenTarget else none
  if atChosenTarget && target.isNone then return ()
  let mut state := cs
  for orb in pcs.orbQueue.orbs do
    if orb.kind == kind then
      for _ in [:repetitions] do
        state := activateOrbPassive state (ctx.behaviorReg state) pid orb target
  setCombat state

def addOrbSlots (count : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  if cs.isInProgress && !isCombatEnding cs (ctx.behaviorReg cs) then
    setCombat (Sts2Model.Command.addOrbSlots cs pid count)

def removeOrbSlots (count : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  if cs.isInProgress && !isCombatEnding cs (ctx.behaviorReg cs) then
    setCombat (Sts2Model.Command.removeOrbSlots cs pid count)

def distinctOrbKindCount : EffectM Nat := fun ctx st =>
  let n := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim 0 fun pcs =>
    (pcs.orbQueue.orbs.map (·.kind)).eraseDups.length
  .done n st

def getOrbCapacity : EffectM Nat := fun ctx st =>
  let cap := ((ctx.actorPid.bind st.combat.findPlayer).bind (·.combatState)).elim 0 (·.orbQueue.capacity)
  .done cap st

def triggerHittableEnemyDoomKill : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let reg := ctx.behaviorReg cs
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg then return ()
  let doomed := (cs.hittableEnemies.filter fun c => c.isAlive && isCreatureDoomed c).map (·.id)
  if !doomed.isEmpty then
    let killed := doomed.foldl (fun acc cid =>
      (Sts2Model.Command.kill acc (ctx.behaviorReg acc) cid false []
        (onDraw := some (fun s pid n => (drawCards s (ctx.behaviorReg s) pid n false []).1))).1) cs
    setCombat (Sts2Model.Command.dispatchAfterDiedToDoom killed (ctx.behaviorReg killed) doomed)

def forge (amt : Dec) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let (next, fresh) := forgeSovereignBlade ctx.behaviorReg cs pid amt
  setCombat next
  emitHistory (fresh.map fun (owner, id) => .cardGenerated cs.roundNumber cs.currentSide owner id (some owner))

def summonOsty (amt : Dec) (count : Nat := 1) (allLivingPlayers : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let summon := fun pid (acc : CombatState × List CombatHistoryEntryEx) =>
    count.fold (fun _ _ (s, hs) =>
      let (next, res) := Sts2Model.Mechanics.summonOsty s (ctx.behaviorReg s) pid amt
      if Dec.eqVal res.amount Dec.zero then (next, hs)
      else
        let h := CombatHistoryEntryEx.summoned next.roundNumber next.currentSide pid res.amount.truncate
        (next, h :: hs)) acc
  let initial := (cs, [])
  let (next, hist) :=
    if allLivingPlayers then
      let fromCreature := fun acc (c : Creature) =>
        if c.isAlive then c.playerId.elim acc (summon · acc) else acc
      cs.enemies.foldl fromCreature (cs.allies.foldl fromCreature initial)
    else ctx.actorPid.elim initial (summon · initial)
  setCombat next
  emitHistory hist.reverse

def killOwnOsty : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  if let some pet := findOsty cs pid then
    if pet.isAlive then
      setCombat (kill cs (ctx.behaviorReg cs) pet.id).1

def sacrificeOstyForBlock (multiplier : Nat) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some osty := findOsty cs pid | return ()
  if osty.isDead then return ()
  let block := Dec.ofNat (osty.maxHp * multiplier)
  let next := (kill cs (ctx.behaviorReg cs) osty.id).1
  setCombat next
  if next.isInProgress && !isCombatEnding next (ctx.behaviorReg next) then
    gainBlock .self block BlockProps.card

def shootArrow (tgt : EffectTarget) (damage : Dec)
    (payload : ArrowShotPayload := .command 1)
    (afterShot : List (PowerInstance × Dec) := [])
    (powerFromReceiptBeforeImpale : Option PowerInstance := none) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let some pid := ctx.actorPid | return ()
  let some shooter := cs.findPlayer pid | return ()
  let some (hitCount, damage) := (match payload with
    | .command hits => some (hits, damage)
    | .commandFromFlorescence =>
        (ctx.cardSource.bind (fun c => c.internalData.getNat? InternalKey.florescenceExhausted)).map
          (fun count => (1, damage.mul (Dec.ofNat count)))
    | .receiptSplash _ => some (1, damage))
    | return ()
  if hitCount == 0 then return ()
  let (targets, ready) := resolveEffectTargets cs ctx.actorCid ctx.chosenTarget tgt
  setCombat ready
  let some target := targets.head? | return ()
  if !(ready.findCreature target).any Creature.isAlive then return ()
  let (reserved, slot) := reserveArrow ready pid
  let started := runSnapshotHooks (snapshotCombatListeners reserved) reserved fun state ref =>
    let registry := ctx.behaviorReg state
    let cmds := (registry ref.modelId).afterArrowShot (resolveListenerCtx state ref) state shooter slot ctx.cardSource
    executeHookEffects state registry cmds
  let some idx := slot | do
    setCombat started
    return ()
  setCombat started
  emitHistory [CombatHistoryEntryEx.arrowShot ready.roundNumber ready.currentSide pid idx]
  let (started, claims) := match payload with
    | .receiptSplash _ => AttackCommand.begin started ctx.actorCid DamageProps.card ctx.cardSource
    | _ => (started, [])
  let complete := fun state groups => match payload with
    | .command _ | .commandFromFlorescence => (state, [])
    | .receiptSplash _ =>
        let done := AttackCommand.dispatchAfterAttack state (ctx.behaviorReg state)
          ⟨ctx.actorCid, DamageProps.card, ctx.cardSource, some .enemy, groups⟩ [] claims
        (done.combat, done.history)
  let finish (state : CombatState) (groups : List (List DamageResult)) : EffectM Unit := do
    let (completed, completedHist) := complete state groups
    setCombat completed
    emitHistory completedHist
    for (power, amount) in afterShot do
      withCtx (fun c => { c with chosenTarget := some target })
        (applyPower .livingChosenTarget power amount)
  if !(started.findCreature target).any Creature.isAlive then
    finish started []
    return ()
  let dealt := match payload with
    | .command _ | .commandFromFlorescence =>
        resolveDamageOp ctx.behaviorReg started ctx.actorCid ctx.chosenTarget ctx.cardSource ctx.stepIdx
          (.creature target) damage hitCount { DamageProps.card with fromArrow := true } true
          (cardPlay := ctx.cardPlay)
    | .receiptSplash remove =>
        resolveReceiptSplash ctx.behaviorReg started ctx.actorCid target ctx.cardSource ctx.stepIdx
          damage { DamageProps.card with fromArrow := true } remove
  setCombat dealt.combat
  emitHistory dealt.history
  emitAttributions dealt.attributions
  if let some power := powerFromReceiptBeforeImpale then
    let total := dealt.results.foldl (fun sum (r : DamageResult) => sum + r.totalDamage + r.overkillDamage) 0
    applyPower .self power (Dec.ofNat total)
  let cur ← getCombat
  let (attached, power) :=
    if (cur.findCreature target).any Creature.isAlive then
      attachArrow cur (ctx.behaviorReg cur) target ctx.actorCid idx
    else (cur, none)
  let attachedReg := ctx.behaviorReg attached
  let reacted := if !attached.isInProgress || attached.isEnding || isCombatEnding attached attachedReg then attached else
    runSnapshotHooks (snapshotCombatListeners attached) attached fun state ref =>
      let registry := ctx.behaviorReg state
      executeHookEffects state registry ((registry ref.modelId).afterArrowImpaled (resolveListenerCtx state ref) shooter)
  let arrow := ((reacted.findPlayer pid).bind (·.combatState)).bind (·.arrows[idx]?)
  let next := if arrow.any (·.destroyAfterImpaled) then
      let cleared := power.elim reacted fun iid => forgetArrowAttachment reacted target iid idx
      settleArrowSlot cleared pid idx
    else if (reacted.findCreature target).any Creature.isDead then
      releaseArrow reacted (ctx.behaviorReg reacted) shooter (power.map fun _ => ctx.actorCid) idx ctx.cardSource
    else reacted
  finish next dealt.receiptGroups

def gainArrowSlot : EffectM Unit := do
  let some pid := (← getCtx).actorPid | return ()
  modifyCombat fun cs => Sts2Model.Mechanics.gainArrowSlot cs pid

def playerHasAnyArrows : EffectM Bool := fun ctx st =>
  let has := ctx.actorPid.any (fun pid => availableArrowCount st.combat pid > 0)
  .done has st

def dislodgeOwnArrows : EffectM Bool := do
  let ctx ← getCtx
  let some _ := ctx.actorPid | return false
  let cs ← getCombat
  let some target := ctx.chosenTarget | return false
  let some next := dislodgePlayerArrows cs (ctx.behaviorReg cs) target ctx.actorCid ctx.cardSource | return false
  setCombat next
  return true

def forEachTeamPlayer (includeCaster : Bool) (body : PlayerId → CreatureId → EffectM Unit) : EffectM Unit := do
  let ctx ← getCtx
  let some caster := ctx.actorPid | return ()
  let cs0 ← getCombat
  let some owner := cs0.findCreature ctx.actorCid | return ()
  for teammate in cs0.getTeammatesOf owner.side do
    let s ← getCombat
    let some current := s.findCreature teammate.id | continue
    let some pid := teamPlayerRecipient includeCaster caster current | continue
    body pid current.id

def forChosenAlly (body : PlayerId → CreatureId → EffectM Unit) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some allyPid := livingAllyPlayer cs pid ctx.chosenTarget | return ()
  let some ally := cs.findPlayer allyPid | return ()
  body allyPid ally.creatureId

def cloneSourceToLivingAllyDiscards : EffectM Unit := do
  let ctx ← getCtx
  let some casterPid := ctx.actorPid | return ()
  let some source := ctx.cardSource | return ()
  forEachTeamPlayer true fun allyPid _ => do
    let s ← getCombat
    let reg := ctx.behaviorReg s
    if !s.isInProgress || s.isEnding || isCombatEnding s reg then return ()
    let (clone, allocated) := allocCombatCardClone s { source with ownerId := allyPid }
    let next := finishGeneratedCard ctx.behaviorReg allocated clone (some casterPid) .discard .bottom (isClone := true)
    setCombat next
    emitHistory [.cardGenerated s.roundNumber s.currentSide allyPid clone.instanceId (some casterPid)]

def escapeActor : EffectM Unit := do
  let ctx ← getCtx
  modifyCombat fun cs => escapeCreature cs (ctx.behaviorReg cs) ctx.actorCid

/-- CreatureCmd.cs:624–643 removes confirmed deaths from the native side list.
    Retained death records must reserve neither a slot nor a unique HP value. -/
private def spawnOccupants (cs : CombatState) (reg : BehaviorRegistry) (side : CombatSide) :=
  (cs.getTeammatesOf side).filter fun c =>
    c.isAlive || !shouldCreatureBeRemovedFromCombatAfterDeath cs reg c []

def spawnMonster (spec : SpawnMonsterSpec) (afterAdded : EffectM Unit := pure ())
    (nicheScale : Option Dec := none) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  if !cs.isInProgress || cs.isEnding then return ()
  let side := (cs.findCreature ctx.actorCid).elim .enemy (·.side)
  let (cs, spec) ← match nicheScale with
    | none => pure (cs, spec)
    | some factor => do
        let some rng := cs.nicheRng | fail "missing Niche stream for monster spawn"
        let occupants := spawnOccupants cs (ctx.behaviorReg cs) .enemy
        match rollSpawnHp { cs with enemies := occupants } spec factor rng with
        | .error msg => fail msg
        | .ok (rolled, next) => pure ({ cs with nicheRng := some next }, rolled)
  let (cs', ids) := spawnEncounterMonstersWithIds cs side [spec]
  let cs'' := ids.foldl (fun st cid => Command.dispatchCreatureAddedToCombat st (ctx.behaviorReg st) cid) cs'
  setCombat cs''
  for newCid in ids do
    withCtx (fun c =>
      { c with
        actorPid := none
        creatorPid := none
        actorCid := newCid
        chosenTarget := none
        cardSource := none
        cardPlay := none
        powerApplier := none }) afterAdded

def spawnMonstersInLastFreeSlots (slotOrder : List String) (count : Nat) (spec : SpawnMonsterSpec)
    (afterAdded : EffectM Unit := pure ()) (fromEnd : Bool := true)
    (nicheScale : Option Dec := none) : EffectM Unit := do
  let slots := if fromEnd then slotOrder.reverse else slotOrder
  for _ in [:count] do
    let ctx ← getCtx
    let cs ← getCombat
    if !cs.isInProgress || cs.isEnding then break
    let reg := ctx.behaviorReg cs
    let side := (cs.findCreature ctx.actorCid).elim .enemy (·.side)
    let occupants := spawnOccupants cs reg side
    let some slot := slots.find? (fun s => !occupants.any fun c => c.monster.any (·.slotName == s))
      | break
    spawnMonster { spec with slotName := slot } afterAdded nicheScale

def incrementActorEscalation : EffectM Unit := do
  let ctx ← getCtx
  modifyCombat fun cs =>
    cs.updateCreature ctx.actorCid fun c =>
      { c with monster := c.monster.map fun m => { m with escalation := m.escalation + 1 } }

def consumeNextPlayerChoiceIndex (pid : PlayerId) (optionCount : Nat) : EffectM Nat :=
  fun _ st =>
    let rec takeFirst : ChoiceStream → Option (ChoiceResult × ChoiceStream)
      | [] => none
      | (p, cid, res) :: rest =>
          if p == pid then some (res, rest)
          else (takeFirst rest).map fun (r, tail) => (r, (p, cid, res) :: tail)
    match takeFirst st.stream with
    | some (.index idx, rest) =>
        if idx < optionCount then .done idx { st with stream := rest }
        else .fail s!"missing or invalid player choice for player {pid}" st
    | _ => .fail s!"missing or invalid player choice for player {pid}" st

/-- Blocking choice during an enemy move. Uses the same resolution as a pending turn-start offer. -/
def choosePower (pid : PlayerId) (offers : List (String × PowerInstance × Nat)) : EffectM Unit := do
  let ctx ← getCtx
  let (allocated, cards) ← match preparePowerOffers ctx.cardFactory (← getCombat) pid offers with
    | .error msg => fail msg
    | .ok pair => pure pair
  let index ← consumeNextPlayerChoiceIndex pid cards.length
  let some (chosen, _, _) := cards[index]? | fail "invalid power choice"
  match applyCardChoice allocated ctx.behaviorReg ctx.upgradeSpec pid (.choosePower cards) [chosen.instanceId] with
  | .error msg => fail msg
  | .ok (next, history) =>
      modifyCombat fun _ => next
      emitHistory history

def dedupEvenActorMaxHp (minBase maxBase minAsc maxAsc : Nat) (ascThreshold : Nat := 8) : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  let some actor := cs.findCreature ctx.actorCid | fail s!"missing actor {ctx.actorCid}"
  let (rawMin, rawMax) := if cs.ascensionLevel ≥ ascThreshold then (minAsc, maxAsc) else (minBase, maxBase)
  let scaleHp (hp : Nat) : Nat :=
    if cs.players.length ≤ 1 then hp else (hp * cs.players.length * 12) / 10
  let minCap := scaleHp rawMin
  let maxCap := scaleHp rawMax
  let mates := (cs.getTeammatesOf actor.side).filter (·.id != actor.id)
  let mut hp := if actor.maxHp % 2 == 1 then actor.maxHp + 1 else actor.maxHp
  -- Each collision rules out one teammate's HP. Never silently accept a duplicate.
  for _ in [:mates.length + 1] do
    if !mates.any (·.maxHp == hp) then
      setCombat (setMaxAndCurrentHp cs ctx.actorCid (Dec.ofNat hp))
      return ()
    hp := if hp + 2 > maxCap then minCap else hp + 2
  fail s!"no distinct HP available for actor {ctx.actorCid}"

def reattachActor : EffectM Unit := do
  let ctx ← getCtx
  let cs ← getCombat
  if !cs.isInProgress || cs.isEnding then return ()
  let reattachId := ModelId.mkPower "REATTACH_POWER"
  if !cs.enemies.any (fun e => e.id != ctx.actorCid && e.hasPower reattachId && e.isAlive) then return ()
  let some actor := cs.findCreature ctx.actorCid | fail s!"missing actor {ctx.actorCid}"
  let some pow := actor.getPower reattachId | fail s!"missing Reattach power on {ctx.actorCid}"
  let cleared := cs.patchPowerData ctx.actorCid pow.instanceId [(InternalKey.reattachReviving, none)]
  setCombat (healWithHooks cleared (ctx.behaviorReg cleared) ctx.actorCid (Dec.ofInt pow.amount))

def stealCardFromOpponents (swipePowerId : ModelId) : EffectM Unit := do
  let ctx ← getCtx
  let cs0 ← getCombat
  let isImbued (c : CardInstance) : Bool :=
    c.enchantment.any (·.modelId == ModelId.mkEnchantment "IMBUED")
  let priorities : List (CardInstance → Bool) :=
    [ fun c => !isImbued c && c.rarity == .uncommon
    , fun c => !isImbued c && (c.rarity == .common || c.rarity == .rare || c.rarity == .event)
    , fun c => !isImbued c && c.rarity == .basic
    , fun c => c.rarity == .ancient || isImbued c ]
  let some actor := cs0.findCreature ctx.actorCid | fail s!"missing actor {ctx.actorCid}"
  let mut state := cs0
  let mut stolenEntries := #[]
  for target in cs0.getOpponentsOf actor.side do
    if target.isDead then continue
    let some pid := target.playerId | continue
    let some player := state.findPlayer pid | fail s!"missing player {pid}"
    let some pcs := player.combatState | fail s!"missing combat state for player {pid}"
    let pool := (pcs.piles.draw ++ pcs.piles.discard).filter fun c =>
      c.deckVersionId.isSome && c.rarity != .quest
    -- ThievingHopper.cs:199–212 keeps the full pool when no priority matches.
    let candidates := (priorities.findSome? fun pred =>
      let hits := pool.filter pred
      if hits.isEmpty then none else some hits).getD pool
    match sampleCombatCard state candidates with
    | .error msg => fail msg
    | .ok (_, none) => continue
    | .ok (next, some chosen) =>
        let some original := player.deck.find? (fun c => some c.instanceId == chosen.deckVersionId)
          | fail s!"missing deck version for stolen card {chosen.instanceId}"
        state := next.updatePlayer pid fun p =>
          { p with
            deck := p.deck.filter (·.instanceId != original.instanceId)
            combatState := some { pcs with piles := (removeCardFromCombat pcs.piles chosen.instanceId).1 } }
        stolenEntries := stolenEntries.push (target.id, original)
  setCombat state
  for (targetCid, stored) in stolenEntries do
    let s ← getCombat
    let tmpl : PowerInstance :=
      { instanceId := 0
      , modelId := swipePowerId
      , ownerId := ctx.actorCid
      , targetId := some targetCid
      , powerType := .buff
      , stackType := .single
      , instanceType := .instanced
      , storedCard := some stored }
    let (next, applied) := Sts2Model.Command.applyPower s (ctx.behaviorReg s) tmpl ctx.actorCid Dec.one
      (some ctx.actorCid) [] ctx.cardSource
    setCombat next
    if let some _ := applied then
      emitHistory [.powerReceived next.roundNumber next.currentSide swipePowerId ctx.actorCid (some ctx.actorCid) 1]

def applyOpaque (delta : OpaqueStateDelta) : EffectM Unit :=
  modifyCombat (fun cs => applyOpaqueDelta cs delta)

private def applyGeneratedCostMod : GeneratedCardCostMod → CardInstance → CardInstance
  | .none => id
  | .freeThisTurn => CardInstance.setToFreeThisTurn
  | .freeThisCombat => CardInstance.setToFreeThisCombat
  | .addEnergyThisTurnOrUntilPlayed delta => fun c => c.addEnergyCostThisTurnOrUntilPlayed delta

def generatePoolCards (pool : CombatCardPoolKind) (filter : CombatCardPoolFilter) (count : Nat)
    (distinct : Bool := true) (upgrade : Bool := false) (costMod : GeneratedCardCostMod := .none)
    (pile : PileType := .hand) (pos : CardPilePosition := .bottom)
    (targetOwner : Option PlayerId := none) : EffectM Unit := do
  let ctx ← getCtx
  let some actorPid := ctx.actorPid | return ()
  let ownerPid := targetOwner.getD actorPid
  let cs ← getCombat
  let some ownerPlayer := cs.findPlayer ownerPid | return ()
  let some genRng := cs.combatCardGenerationRng | fail "missing combatCardGenerationRng"
  let entries := ctx.combatCardPool pool ownerPlayer (cs.players.length > 1) filter
  let (picked, nextRng) :=
    if distinct then Rng.takeRandom entries count genRng
    else Id.run do
      if count == 0 || entries.isEmpty then return ([], genRng)
      let mut rng := genRng
      let mut acc : List String := []
      for _ in [:count] do
        let (idx, r') := rng.nextInt entries.length
        rng := r'
        if let some entry := entries[idx]? then
          acc := acc ++ [entry]
      return (acc, rng)
  let mut allocated := { cs with combatCardGenerationRng := some nextRng }
  let mut created : List CardInstance := []
  for entry in picked do
    match ctx.cardFactory entry ownerPid allocated.nextInstanceId with
    | none => fail s!"unmodeled generated card: {entry}"
    | some base =>
        let upgraded ←
          if upgrade then
            match upgradeCardWith ctx.upgradeSpec base with
            | .ok c => pure c
            | .error e => fail e
          else pure base
        created := created ++ [applyGeneratedCostMod costMod upgraded]
        allocated := allocated.allocInstanceId.2
  if !allocated.isInProgress || !pile.isCombatPile then
    setCombat allocated
  else
    let creator := if ownerPid == actorPid then ctx.effectiveCreator else some actorPid
    let (next, revHist) := created.foldl (fun (s, hs) card =>
      let h := CombatHistoryEntryEx.cardGenerated s.roundNumber s.currentSide ownerPid card.instanceId creator
      (finishGeneratedCard ctx.behaviorReg s card creator pile pos, h :: hs)) (allocated, [])
    setCombat next
    emitHistory revHist.reverse

def generatePoolCardGroups (groups : List (CombatCardPoolKind × CombatCardPoolFilter × Nat))
    (upgrade : Bool := false) (costMod : GeneratedCardCostMod := .none)
    (pile : PileType := .hand) (pos : CardPilePosition := .bottom) : EffectM Unit := do
  let ctx ← getCtx
  let some actorPid := ctx.actorPid | return ()
  let cs ← getCombat
  let some ownerPlayer := cs.findPlayer actorPid | return ()
  let some genRng := cs.combatCardGenerationRng | fail "missing combatCardGenerationRng"
  let isMp := cs.players.length > 1
  let mut rng := genRng
  let mut pickedAll : List String := []
  for (pool, filter, count) in groups do
    let entries := ctx.combatCardPool pool ownerPlayer isMp filter
    let (picked, nextRng) := Rng.takeRandom entries count rng
    rng := nextRng
    pickedAll := pickedAll ++ picked
  let mut allocated := { cs with combatCardGenerationRng := some rng }
  let mut created : List CardInstance := []
  for entry in pickedAll do
    match ctx.cardFactory entry actorPid allocated.nextInstanceId with
    | none => fail s!"unmodeled generated card: {entry}"
    | some base =>
        let upgraded ←
          if upgrade then
            match upgradeCardWith ctx.upgradeSpec base with
            | .ok c => pure c
            | .error e => fail e
          else pure base
        created := created ++ [applyGeneratedCostMod costMod upgraded]
        allocated := allocated.allocInstanceId.2
  if !allocated.isInProgress || !pile.isCombatPile then
    setCombat allocated
  else
    let creator := ctx.effectiveCreator
    let (next, revHist) := created.foldl (fun (s, hs) card =>
      let h := CombatHistoryEntryEx.cardGenerated s.roundNumber s.currentSide actorPid card.instanceId creator
      (finishGeneratedCard ctx.behaviorReg s card creator pile pos, h :: hs)) (allocated, [])
    setCombat next
    emitHistory revHist.reverse

def generateForChosenAlly (pool : CombatCardPoolKind) (filter : CombatCardPoolFilter) (count : Nat)
    (distinct : Bool := true) (upgrade : Bool := false)
    (costMod : GeneratedCardCostMod := .none) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some allyPid := livingAllyPlayer cs pid ctx.chosenTarget | return ()
  generatePoolCards pool filter count distinct upgrade costMod .hand .bottom (some allyPid)

def chooseFromGeneratedPool (pool : CombatCardPoolKind) (filter : CombatCardPoolFilter)
    (count : Nat := 3) (upgrade : Bool := false) (canSkip : Bool := true)
    (freeThisTurn : Bool := false) : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some player := cs.findPlayer pid | return ()
  let some genRng := cs.combatCardGenerationRng | fail "missing combatCardGenerationRng"
  let entries := ctx.combatCardPool pool player (cs.players.length > 1) filter
  let (picked, nextRng) := Rng.takeRandom entries count genRng
  let mut allocated := { cs with combatCardGenerationRng := some nextRng }
  let mut offered : List CardInstance := []
  for entry in picked do
    match ctx.cardFactory entry pid allocated.nextInstanceId with
    | none => fail s!"unmodeled generated choice card: {entry}"
    | some base =>
        let upgraded ←
          if upgrade then
            match upgradeCardWith ctx.upgradeSpec base with
            | .ok c => pure c
            | .error e => fail e
          else pure base
        offered := offered ++ [upgraded]
        allocated := allocated.allocInstanceId.2
  setCombat allocated
  if offered.isEmpty then return ()
  let _ ← awaitChoice pid (.chooseOfferedCard offered canSkip freeThisTurn) (if canSkip then 0 else 1) 1

def generateRandomPotionInCombat : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs ← getCombat
  let some player := cs.findPlayer pid | return ()
  let some potRng := cs.combatPotionGenerationRng | fail "missing combatPotionGenerationRng"
  let (sample, afterRarity) := potRng.nextFloat32
  let rarity : PotionRarity :=
    if sample ≤ (0.1 : Float32) then .rare
    else if sample ≤ (0.35 : Float32) then .uncommon
    else .common
  let choices := (ctx.combatPotionPool player).filter (·.2 == rarity)
  if choices.isEmpty then
    fail s!"missing combat potion candidates for {repr rarity}"
  else
    let (idx, nextRng) := afterRarity.nextInt choices.length
    match choices[idx]? with
    | none => fail s!"missing combat potion candidate at {idx}"
    | some (entry, _) =>
        let cs1 := { cs with combatPotionGenerationRng := some nextRng }
        let (cs2, _) := procurePotion cs1 ctx.behaviorReg pid { modelId := ModelId.mkPotion entry }
        setCombat cs2

def fillOpenPotionSlotsOutOfCombat : EffectM Unit := do
  let ctx ← getCtx
  let some pid := ctx.actorPid | return ()
  let cs0 ← getCombat
  let some initialPlayer := cs0.findPlayer pid | return ()
  for _ in [:initialPlayer.potions.length] do
    let cs ← getCombat
    let some player := cs.findPlayer pid | break
    if !player.potions.any Option.isNone then break
    let some ncgRng := player.nonCombatGenerationRng | fail "missing nonCombatGenerationRng"
    let (sample, afterRarity) := ncgRng.nextFloat32
    let rarity : PotionRarity :=
      if sample ≤ (0.1 : Float32) then .rare
      else if sample ≤ (0.35 : Float32) then .uncommon
      else .common
    let choices := (ctx.outOfCombatPotionPool player).filter (·.2 == rarity)
    if choices.isEmpty then
      fail s!"missing out-of-combat potion candidates for {repr rarity}"
    let (idx, nextRng) := afterRarity.nextInt choices.length
    match choices[idx]? with
    | none => fail s!"missing out-of-combat potion candidate at {idx}"
    | some (entry, _) =>
        let cs1 := cs.updatePlayer pid fun p => { p with nonCombatGenerationRng := some nextRng }
        let (cs2, ok) := procurePotion cs1 ctx.behaviorReg pid { modelId := ModelId.mkPotion entry }
        setCombat cs2
        if !ok then break

/-- Execute an `EffectM Unit` synchronously for potions, monster moves, and direct tests.
    Automatic card choices run inline; non-automatic choices stop cleanly. -/
def runSync (ctx : EffectCtx) (st : EffectState) (eff : EffectM Unit) (fuel : Nat := 128) :
    Except String EffectState :=
  let rec drive : Nat → EffectStep Unit → Except String EffectState
    | 0, s => match s with
        | .done _ st' => .ok st'
        | .fail msg _ => .error msg
        | .awaitChoice _ st' _ => .ok st'
        | .autoPlay _ _ _ _ _ st' _ => .ok st'
    | _ + 1, .done _ st' => .ok st'
    | _ + 1, .fail msg _ => .error msg
    | n + 1, .awaitChoice req st' k =>
        let cs := st'.combat
        let reg := ctx.behaviorReg cs
        let actorAlive := ((cs.findPlayer req.chooser).bind (fun p => cs.findCreature p.creatureId)).any Creature.isAlive
        if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg || !actorAlive then
          drive n (k [] ctx st')
        else
          let ids := req.action.candidates reg ctx.upgradeSpec cs req.chooser
          let isOffered := match req.action with | .chooseOfferedCard .. => true | _ => false
          if !isOffered && automaticCardChoice ids req.minimum req.maximum then
            let (next, hist) := (applyCardChoice cs ctx.behaviorReg ctx.upgradeSpec req.chooser req.action ids).toOption.getD (cs, [])
            let stNext := { st' with combat := next, history := st'.history ++ hist }
            drive n (k ids ctx stNext)
          else drive n (k [] ctx st')
    | n + 1, .autoPlay _ _ _ _ _ st' k =>
        drive n (k ctx st')
  drive fuel (eff ctx st)

end EffectM

end Sts2Model.Combat
