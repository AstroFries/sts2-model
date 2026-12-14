/-
  Creature damage, block, heal, max-HP, and kill commands.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Commands/CreatureCmd.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Entities.Creatures/Creature.cs`
-/
import Sts2Model.Core.Dec
import Sts2Model.Core.Enums
import Sts2Model.Core.Rng
import Sts2Model.Model.State
import Sts2Model.Hook.Pipeline
import Sts2Model.Command.PowerCmd
import Sts2Model.Command.ArrowCmd

namespace Sts2Model.Command

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

def drawCardBasicOne (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (subs : List (ModId × ModelId)) : CombatState × Bool :=
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg subs then (cs, false)
  else match (cs.findPlayer pid).bind (·.combatState) with
    | none => (cs, false)
    | some pcs =>
        if pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then (cs, false)
        else
          let afterShuffle :=
            if pcs.piles.draw.isEmpty && !pcs.piles.discard.isEmpty then
              let rng0 := cs.shuffleRng.getD cs.rng
              let (shuffled, rng1) := Rng.unstableShuffle pcs.piles.discard rng0
              let updated := cs.updatePlayer pid fun p =>
                { p with combatState := p.combatState.map fun st =>
                    { st with piles := { st.piles with draw := shuffled, discard := [] } } }
              if updated.shuffleRng.isSome then { updated with shuffleRng := some rng1 }
              else { updated with rng := rng1 }
            else cs
          match (afterShuffle.findPlayer pid).bind (·.combatState) with
          | none => (afterShuffle, false)
          | some pcs2 =>
              match pcs2.piles.draw with
              | [] => (afterShuffle, false)
              | top :: rest =>
                  let moved := afterShuffle.updatePlayer pid fun p =>
                    { p with combatState := p.combatState.map fun st =>
                        { st with piles := { st.piles with draw := rest, hand := st.piles.hand ++ [top] } } }
                  (moved.recordHistory (.cardDrawn moved.turnStamp pid top.instanceId false top.cardType), true)

def drawCardsBasicLoop (reg : BehaviorRegistry) (pid : PlayerId)
    (subs : List (ModId × ModelId)) : Nat → CombatState → CombatState
  | 0, state => state
  | n + 1, state =>
      let (next, drew) := drawCardBasicOne state reg pid subs
      if drew then drawCardsBasicLoop reg pid subs n next else next

/-- Basic fallback draw helper when a full card-pile draw callback is not supplied. -/
def drawCardsBasic (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (count : Nat) (subs : List (ModId × ModelId) := []) : CombatState :=
  if count == 0 || !cs.isInProgress || cs.isEnding || isCombatEnding cs reg subs then cs
  else match cs.findPlayer pid with
    | none => cs
    | some player =>
        if !(shouldDraw cs reg player false subs).1 then cs
        else drawCardsBasicLoop reg pid subs count cs

@[inline] def resolveDraw (onDraw : Option (CombatState → PlayerId → Nat → CombatState))
    (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId) (count : Nat)
    (subs : List (ModId × ModelId)) : CombatState :=
  (onDraw.getD (fun s p n => drawCardsBasic s reg p n subs)) cs pid count

def addGeneratedCardBasicOne (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (entry : String) (pile : PileType) (pos : CardPilePosition)
    (subs : List (ModId × ModelId)) : CombatState :=
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg subs || !pile.isCombatPile then cs
  else match cs.findPlayer pid with
    | none => cs
    | some player =>
        if !(cs.findCreature player.creatureId).any Creature.isAlive then cs
        else match player.combatState, (reg (ModelId.mkCard entry)).instantiateCard.map (· pid cs.nextInstanceId) with
          | some pcs, some card =>
              let allocated := cs.allocInstanceId.2
              let recorded := allocated.recordHistory (.cardGenerated allocated.roundNumber allocated.currentSide card.modelId none)
              let dest := if pile == .hand && pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then .discard else pile
              let cards := pcs.piles.getPile dest
              let (rngState, inserted) :=
                match pos with
                | .top => (recorded, card :: cards)
                | .random =>
                    let (index, nextRng) := (recorded.shuffleRng.getD recorded.rng).nextInt (cards.length + 1)
                    let rs := if recorded.shuffleRng.isSome then { recorded with shuffleRng := some nextRng }
                              else { recorded with rng := nextRng }
                    (rs, cards.insertIdx index card)
                | _ => (recorded, cards ++ [card])
              rngState.updatePlayer pid fun p =>
                { p with combatState := p.combatState.map fun st =>
                    { st with piles := st.piles.setPile dest inserted } }
          | _, _ => cs

def addGeneratedCardsBasicLoop (reg : BehaviorRegistry) (pid : PlayerId)
    (entry : String) (pile : PileType) (pos : CardPilePosition)
    (subs : List (ModId × ModelId)) : Nat → CombatState → CombatState
  | 0, state => state
  | n + 1, state =>
      addGeneratedCardsBasicLoop reg pid entry pile pos subs n
        (addGeneratedCardBasicOne state reg pid entry pile pos subs)

def addGeneratedCardsBasic (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (entry : String) (pile : PileType) (pos : CardPilePosition) (count : Nat)
    (subs : List (ModId × ModelId) := []) : CombatState :=
  addGeneratedCardsBasicLoop reg pid entry pile pos subs count cs

@[inline] def resolveGenerate
    (onGenerate : Option (CombatState → PlayerId → String → PileType → CardPilePosition → Nat → CombatState))
    (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId) (entry : String)
    (pile : PileType) (pos : CardPilePosition) (count : Nat)
    (subs : List (ModId × ModelId)) : CombatState :=
  (onGenerate.getD (fun s p e pi po n => addGeneratedCardsBasic s reg p e pi po n subs)) cs pid entry pile pos count

/-- Stage 1 of `damageSingleTargetCore`: PreBlock redirection (Wuppy). -/
def damagePreBlockStage (cs : CombatState) (reg : BehaviorRegistry)
    (originalTarget : Creature) (originalTargetId : CreatureId)
    (amount modifiedAmt : Dec) (props : ValueProp) (dealer : Option Creature)
    (cardSource : Option CardInstance) (modSubscribers : List (ModId × ModelId)) :
    CombatState × Dec × List DamageResult :=
  match (modifyPreBlockDamageTarget cs reg originalTarget amount props dealer modSubscribers).bind cs.findCreature with
  | none => (cs, modifiedAmt, [])
  | some preTarget =>
      let (wAmt, _) :=
        modifyHpLost cs reg originalTarget modifiedAmt props dealer cardSource HpLossHookPhase.wuppyOnly modSubscribers
      let (preTarget', resW) := preTarget.loseHpInternal wAmt props
      let resW' := { resW with
        intendedHpLoss := modifiedAmt.truncate
        originalTargetId := originalTargetId }
      (cs.updateCreature preTarget.id (fun _ => preTarget'), Dec.ofNat resW.overkillDamage, [resW'])

/-- Stage 2 of `damageSingleTargetCore`: Block absorption on target or PetOwner. -/
def damageBlockStage (cs1 : CombatState) (blockHolderId : CreatureId)
    (dmgAfterPre : Dec) (props : ValueProp) :
    CombatState × Dec × Bool × Bool :=
  match cs1.findCreature blockHolderId with
  | none => (cs1, Dec.zero, false, false)
  | some bh =>
      let hadBlock := bh.block > 0
      let (bh', bDec) := bh.damageBlockInternal dmgAfterPre props
      let broken := bh'.block == 0 && bDec > Dec.zero
      let remAfter := Dec.maxZero (Dec.sub dmgAfterPre bDec)
      let fully := !props.unblockable && (bDec > Dec.zero || hadBlock) && remAfter.truncate == 0
      (cs1.updateCreature bh.id (fun _ => bh'), bDec, broken, fully)

/-- Notify the actual modifiers in current run-listener order before deducting HP.
    Ordinary and Late phases share one callback per listener. -/
def dispatchAfterModifyingHpLost (cs : CombatState) (reg : BehaviorRegistry)
    (modifiers : List ListenerRef) (subs : List (ModId × ModelId)) : CombatState :=
  if modifiers.isEmpty then cs
  else
    let refs := snapshotRunListeners { players := cs.players } (some cs) [] subs
    refs.foldl (fun s ref =>
      if modifiers.contains ref && (containsRunDeckListener s ref || containsListener s ref) then
        match (reg ref.modelId).afterModifyingHpLostAfterOsty (resolveListenerCtx s ref) with
        | none => s
        | some (cid, iid) => (modifyPowerAmount s reg cid iid (Dec.ofInt (-1)) none subs).1
      else s) cs

/-- Stage 3 of `damageSingleTargetCore`: Unblocked target HP loss (with Osty redirect). -/
def damageUnblockedStage (cs2 : CombatState) (reg : BehaviorRegistry)
    (ubTargetId originalTargetId : CreatureId)
    (unblockedAmt0 dmgRemaining blockedDec : Dec) (blkBroken fullyBlocked : Bool)
    (props : ValueProp) (dealer : Option Creature) (cardSource : Option CardInstance)
    (modSubscribers : List (ModId × ModelId)) :
    CombatState × DamageResult × Nat × Bool :=
  match cs2.findCreature ubTargetId with
  | none =>
      let zeroRes : DamageResult :=
        { receiverId := ubTargetId
        , originalTargetId := originalTargetId
        , props := props
        , intendedHpLoss := dmgRemaining.truncate }
      (cs2, zeroRes, 0, fullyBlocked)
  | some ubTarget =>
      let (ubAmt, mods) :=
        modifyHpLost cs2 reg ubTarget unblockedAmt0 props dealer cardSource HpLossHookPhase.afterOstyOnly modSubscribers
      let reacted := dispatchAfterModifyingHpLost cs2 reg mods modSubscribers
      let live := if mods.isEmpty then ubTarget else (reacted.findCreature ubTargetId).getD ubTarget
      let (ubTarget', resU) := live.loseHpInternal ubAmt props
      let originalBlock := (cs2.findCreature originalTargetId).elim 0 (·.block)
      let fullyBlocked := !props.unblockable && (blockedDec > Dec.zero || originalBlock > 0) && ubAmt.truncate == 0
      let resU' :=
        if ubTargetId == originalTargetId then
          { resU with
            intendedHpLoss := dmgRemaining.truncate
            originalTargetId := originalTargetId
            blockedDamage := blockedDec.toNat
            wasBlockBroken := blkBroken
            wasFullyBlocked := fullyBlocked }
        else
          { resU with
            intendedHpLoss := dmgRemaining.truncate
            originalTargetId := originalTargetId }
      (reacted.updateCreature ubTargetId (fun _ => ubTarget'), resU', resU.overkillDamage, fullyBlocked)

/-- Stage 4 of `damageSingleTargetCore`: Overkill spill-over onto original target (`CreatureCmd.cs:183`). -/
def damageOverkillStage (cs3 : CombatState) (reg : BehaviorRegistry)
    (ubTargetId originalTargetId : CreatureId) (overkill : Nat) (blockedDec : Dec)
    (blkBroken fullyBlocked : Bool) (props : ValueProp) (dealer : Option Creature)
    (cardSource : Option CardInstance) (modSubscribers : List (ModId × ModelId)) :
    CombatState × List DamageResult :=
  if ubTargetId == originalTargetId then (cs3, [])
  else
    match cs3.findCreature originalTargetId with
    | none => (cs3, [])
    | some origNow =>
        let (origAmt, mods) :=
          modifyHpLost cs3 reg origNow (Dec.ofNat overkill) props dealer cardSource HpLossHookPhase.afterOstyOnly modSubscribers
        let reacted := dispatchAfterModifyingHpLost cs3 reg mods modSubscribers
        if Dec.zero < origAmt then
          let live := if mods.isEmpty then origNow else (reacted.findCreature originalTargetId).getD origNow
          let (orig', resO) := live.loseHpInternal origAmt props
          let resO' := { resO with
            intendedHpLoss := overkill
            originalTargetId := originalTargetId
            blockedDamage := blockedDec.toNat
            wasBlockBroken := blkBroken
            wasFullyBlocked := fullyBlocked }
          (reacted.updateCreature originalTargetId (fun _ => orig'), [resO'])
        else
          let resZero : DamageResult :=
            { receiverId := originalTargetId
            , originalTargetId := originalTargetId
            , props := props
            , intendedHpLoss := overkill
            , blockedDamage := blockedDec.toNat
            , wasBlockBroken := blkBroken
            , wasFullyBlocked := fullyBlocked }
          (reacted, [resZero])

private def emptyDamageResult (tid : CreatureId) (props : ValueProp) : DamageResult :=
  ⟨tid, tid, props, 0, 0, 0, 0, false, false, false⟩

-- `CreatureCmd.Damage` checks dealer life before starting, then takes the modified
-- amount before invoking BeforeDamageReceived. A reaction cannot cancel that hit.
@[inline] def resolveDamageHit (cs : CombatState) (reg : BehaviorRegistry)
    (originalTargetId : CreatureId) (amount : Dec) (props : ValueProp)
    (dealerId : Option CreatureId) (cardSource : Option CardInstance)
    (hookType : ModifyDamageHookType) (modSubscribers : List (ModId × ModelId))
    (beforeReceived : Creature → Dec → Option Creature → Option CombatState)
    (dealerAlreadyChecked : Bool := false) (cardPlay : Option CardPlay := none) :
    CombatState × List DamageResult :=
  let dealer := dealerId.bind cs.findCreature
  if !dealerAlreadyChecked && dealer.any Creature.isDead then
    (cs, [emptyDamageResult originalTargetId props])
  else match cs.findCreature originalTargetId with
    | none => (cs, [])
    | some originalTarget =>
        if originalTarget.isDead then (cs, [])
        else
          let (modifiedAmt, _) :=
            modifyDamage cs reg (some originalTarget) dealer amount props cardSource hookType modSubscribers cardPlay
          let reacted := beforeReceived originalTarget modifiedAmt dealer
          let started := reacted.getD cs
          let target := reacted.elim originalTarget (fun s => (s.findCreature originalTargetId).getD originalTarget)
          let dealer := reacted.elim dealer fun s => dealer.map (fun d => (s.findCreature d.id).getD d)
          let blockHolderId := (target.petOwnerId.bind started.findPlayer).map (·.creatureId) |>.getD originalTargetId
          let (cs1, dmgAfterPre, preResults) :=
            damagePreBlockStage started reg target originalTargetId amount modifiedAmt props dealer cardSource modSubscribers
          let (cs2, blockedDec, holderBroken, fullyBlocked) :=
            damageBlockStage cs1 blockHolderId dmgAfterPre props
          let blkBroken := if blockHolderId == originalTargetId then holderBroken
            else target.block == 0 && blockedDec > Dec.zero
          let dmgRemaining := Dec.maxZero (Dec.sub dmgAfterPre blockedDec)
          let (unblockedAmt0, _) :=
            modifyHpLost cs2 reg target dmgRemaining props dealer cardSource HpLossHookPhase.beforeOstyOnly modSubscribers
          let ubTargetId :=
            modifyUnblockedDamageTarget cs2 reg originalTargetId unblockedAmt0 props dealer modSubscribers
          let (cs3, ubRes, overkill, fullyBlocked) :=
            damageUnblockedStage cs2 reg ubTargetId originalTargetId unblockedAmt0 dmgRemaining blockedDec blkBroken fullyBlocked props dealer cardSource modSubscribers
          let (cs4, extraResults) :=
            damageOverkillStage cs3 reg ubTargetId originalTargetId overkill blockedDec blkBroken fullyBlocked props dealer cardSource modSubscribers
          let allRes := preResults ++ [ubRes] ++ extraResults
          let turn := cs4.turnStamp
          let cs5 := if cs4.isInProgress && !cs4.isEnding then
            allRes.foldl (fun (acc : CombatState) r => acc.recordHistory (.damageDealt turn dealerId r)) cs4
          else cs4
          (cs5, allRes)

/-- `CreatureCmd.GainMaxHp`: heal by the actual integer increase, not by the requested value. -/
def gainMaxHp (cs : CombatState) (targetId : CreatureId) (amount : Dec) : CombatState :=
  if amount < Dec.zero then cs
  else cs.updateCreature targetId fun c =>
    let maximum := min (c.maxHp + amount.toNat) Creature.statCap
    let healed := maximum - c.maxHp
    { c with maxHp := maximum, currentHp := min maximum (c.currentHp + healed) }

/-- A living pet grows; a dead pet revives in place with the summon amount as its maximum. -/
def growOrRevivePet (cs : CombatState) (pet : Creature) (amount : Dec) : CombatState :=
  if amount <= Dec.zero then cs
  else if pet.isAlive then gainMaxHp cs pet.id amount
  else
    let hp := min amount.toNat Creature.statCap
    cs.updateCreature pet.id fun c => { c with maxHp := hp, currentHp := hp, isHittableFlag := true }

private def shouldRemovePowerOnDeath (reg : BehaviorRegistry) (c : Creature) (p : PowerInstance) : Bool :=
  let selfCtx : ListenerCtx :=
    { ref := .power c.id p.instanceId p.modelId, ownerId := some c.id
    , amount := p.amount, amountOnTurnStart := p.amountOnTurnStart
    , internalData := p.internalData }
  (reg p.modelId).shouldPowerBeRemovedOnDeath selfCtx p &&
    c.powers.all fun listener =>
      let ctx : ListenerCtx :=
        { ref := .power c.id listener.instanceId listener.modelId, ownerId := some c.id
        , amount := listener.amount, amountOnTurnStart := listener.amountOnTurnStart
        , internalData := listener.internalData }
      (reg listener.modelId).shouldOtherPowerBeRemovedOnDeath ctx p

/-- Clean up powers whose lifecycle is modeled after death callbacks.
    Retained pets and reviving illusions also preserve non-excluded powers. -/
def finalizeDamageDeath (cs : CombatState) (reg : BehaviorRegistry) (r : DamageResult) : CombatState :=
  if !r.wasTargetKilled then cs
  else match cs.findCreature r.receiverId with
    | some creature =>
        if !creature.isDead then cs
        else
          let keepOnDeath := creature.petOwnerId.isSome ||
            !shouldCreatureBeRemovedFromCombatAfterDeath cs reg creature []
          let detached := removePowers cs creature fun p =>
            if keepOnDeath then shouldRemovePowerOnDeath reg creature p
            else if (p.internalData.getStr? InternalKey.clearAfflictionOnRemove).isSome then true
            else match p.modelId.entry with
              | "VIGOR_POWER" | "AIM_POWER" | "QUIETUS_POWER" | "GIGANTIFICATION_POWER" | "SKITTISH_POWER"
              | "TUNE_POWER" | "FREE_CARD_POWER" | "DARK_EMBRACE_POWER" | "SPEEDSTER_POWER"
              | "CORROSIVE_WAVE_POWER" | "POISON_POWER" | "ACCELERANT_POWER" | "SHRINK_POWER"
              | "NOXIOUS_FUMES_POWER" | "ENVENOM_POWER" | "CONCOCT_POWER" | "INFESTED_POWER"
              | "AUTOMATION_POWER" | "CACOPHONY_POWER" | "PANACHE_POWER" | "CONFUSED_POWER" | "SUCK_POWER" => true
              | "SWORD_SAGE_POWER" => shouldRemovePowerOnDeath reg creature p
              | _ => false
          if creature.petOwnerId.isSome then
            detached.updateCreature creature.id fun c => { c with isHittableFlag := false }
          else detached
    | none => cs

/-- Core block gain (records `BlockGained` history without dispatching `AfterBlockGained`). -/
def gainBlockNoReactions (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (amount : Dec) (props : ValueProp)
    (cardSource : Option CardInstance := none)
    (modSubscribers : List (ModId × ModelId) := []) (cardPlay : Option CardPlay := none) :
    CombatState × Dec :=
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg modSubscribers then (cs, Dec.zero)
  else
    match cs.findCreature targetId with
    | none => (cs, Dec.zero)
    | some c =>
        if c.isDead then (cs, Dec.zero)
        else
          let (next, modified) := modifyBlockForPlay cs reg c amount props cardSource modSubscribers cardPlay
          let c' := c.gainBlockInternal modified
          let updated := next.updateCreature targetId (fun live => { live with block := c'.block })
          let recorded :=
            if Dec.zero < modified && updated.isInProgress && !updated.isEnding then
              updated.recordHistory (.blockGained updated.turnStamp targetId modified props
                (cardPlay.map (·.playerId)) (cardPlay.bind (·.playId)))
            else updated
          (recorded, modified)

/-- `PlayerCmd.GainEnergy`: unlike turn refill, effect gains go through `ModifyEnergyGain`. -/
def gainPlayerEnergy (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId) (amount : Dec)
    (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  if amount ≤ Dec.zero || cs.isEnding || isCombatEnding cs reg modSubscribers then cs
  else match cs.findPlayer pid with
    | none => cs
    | some player =>
        let finalAmount := (modifyEnergyGain cs reg player amount modSubscribers).toNat
        if finalAmount == 0 then cs
        else cs.updatePlayer pid fun p => { p with combatState := p.combatState.map (·.gainEnergy finalAmount) }

/-- Install the one-shot `STUNNED` move without adding an entry to the normal AI roll log.
    A pending stun cannot be replaced before it performs. -/
def stunMonster (cs : CombatState) (targetId : CreatureId) (followUp : String)
    (stunMoveId : Option String := none) : CombatState :=
  cs.updateCreature targetId fun c =>
    if !c.isAlive || c.isStunned then c
    else { c with monster := c.monster.map fun m =>
      { m with nextMoveId := "STUNNED", stunFollowUp := some followUp, stunMoveId := stunMoveId, intendsToAttack := false } }

/-- `LoseMaxHp` (CreatureCmd.cs:955–971): excess current HP is lost before changing
    the cap. The extra loss has no dealer, no card source and bypasses block. -/
def loseMaxHpAfterHit (cs : CombatState) (reg : BehaviorRegistry) (tid : CreatureId) (amount : Nat)
    (subs : List (ModId × ModelId)) (afterHpLost : CombatState → CreatureId → Nat → CombatState) :
    CombatState :=
  match cs.findCreature tid with
  | none => cs
  | some target =>
      let cap := target.maxHp - amount
      let lost := target.currentHp + amount - target.maxHp
      let next := if lost == 0 then cs else
        let hit := resolveDamageHit cs reg tid (Dec.ofNat lost) DamageProps.nonCardHpLoss
          none none .all subs (fun _ _ _ => none)
        hit.2.foldl (fun s r => afterHpLost s r.receiverId r.unblockedDamage) hit.1
      next.updateCreature tid (·.setMaxHpInternal (Dec.ofNat (max 1 cap)))

/-- Unlike `AfterDamageReceived`, this hook sees a lethal or fully blocked result. -/
def dispatchDamageGiven (cs : CombatState) (reg : BehaviorRegistry) (result : DamageResult)
    (dealer : Option CreatureId) (source : Option CardInstance)
    (subs : List (ModId × ModelId)) (afterHpLost : CombatState → CreatureId → Nat → CombatState) :
    CombatState :=
  runSnapshotHooks (snapshotCombatListeners cs subs) cs fun s ref =>
    match (reg ref.modelId).afterDamageGiven (resolveListenerCtx s ref) s result dealer source with
    | none => s
    | some (.applyPower target power amount) => (applyPower s reg power target amount none subs).1
    | some (.loseMaxHp amount) =>
        loseMaxHpAfterHit s reg result.receiverId amount subs afterHpLost
    | some (.summonExistingPet pet amount) =>
        (s.findCreature pet).elim s fun creature => growOrRevivePet s creature amount
    | some (.applyDebuff mid amount applier) =>
        let template : PowerInstance :=
          { instanceId := 0, modelId := mid, ownerId := result.receiverId, powerType := .debuff }
        (applyPower s reg template result.receiverId amount (some applier) subs).1
    | some (.updatePowerData oid instId patches) =>
        s.patchPowerData oid instId patches
    | some (.stunCreature tid followUp) =>
        let fallback := ((s.findCreature tid).bind (·.monster)).elim "" fun m =>
          m.stateLog.getLast?.getD m.currentMoveId
        stunMonster s tid (followUp.getD fallback)

/-- A normal dislodge notifies listeners before returning the slot. Destroyed arrows
    never invoke the dislodge hook. `applier` is absent for a rejected power application. -/
def releaseArrow (cs : CombatState) (reg : BehaviorRegistry) (shooter : Player)
    (applier : Option CreatureId) (slot : Nat) (source : Option CardInstance)
    (subs : List (ModId × ModelId) := []) : CombatState := Id.run do
  let some arrow := (cs.findPlayer shooter.playerId).bind (·.combatState) |>.bind (fun pcs => pcs.arrows[slot]?)
    | return cs
  if arrow.status != .away then return cs
  let reacted := if arrow.destroyAfterImpaled || !cs.isInProgress || cs.isEnding ||
      isCombatEnding cs reg subs then cs else
    runSnapshotHooks (snapshotCombatListeners cs subs) cs fun s ref =>
      let ctx := resolveListenerCtx s ref
      match (reg ref.modelId).afterArrowDislodged ctx shooter applier source with
      | none => s
      | some (.gainBlock owner amount) => (gainBlockNoReactions s reg owner amount BlockProps.nonCardUnpowered none subs).1
      | some (.gainEnergy player amount) => gainPlayerEnergy s reg player amount subs
      | some (.triggerYah owner id player amount) =>
          let power := (s.findCreature owner).bind (fun c => c.powers.find? (·.instanceId == id))
          if power.any (fun p => !p.internalData.getBoolD InternalKey.yahTriggered false) then
            let marked := s.updateCreature owner fun c =>
              { c with powers := c.powers.map fun p =>
                  if p.instanceId == id then
                    { p with internalData := p.internalData.setBool InternalKey.yahTriggered true }
                  else p }
            gainPlayerEnergy marked reg player amount subs
          else s
  return settleArrowSlot reacted shooter.playerId slot

def dislodgeImpaledArrow (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId)
    (power : PowerInstance) (source : Option CardInstance := none)
    (subs : List (ModId × ModelId) := []) : CombatState := Id.run do
  let some shooter := power.applierId.bind cs.findCreature |>.bind (·.playerId) |>.bind cs.findPlayer
    | return cs
  let some (slot :: rest) := (ImpaledArrows.fromData power.internalData).map (·.slots) | return cs
  let removed := updateImpaledArrows cs target power.instanceId fun imp => { imp with slots := rest }
  let released := releaseArrow removed reg shooter power.applierId slot source subs
  return removeEmptyImpaled released target power.instanceId

/-- The active dislodge loop: only the chosen target's queue for `applier`
    is consumed. `none` means there was no arrow, so the caller skips the follow-up. -/
def dislodgePlayerArrows (cs : CombatState) (reg : BehaviorRegistry) (target applier : CreatureId)
    (source : Option CardInstance) (subs : List (ModId × ModelId) := []) : Option CombatState :=
  match (impaledBy cs target applier).bind (fun p => ImpaledArrows.fromData p.internalData) with
  | none => none
  | some initial =>
      if initial.slots.isEmpty then none else
        some (initial.slots.foldl (fun state _ =>
          match impaledBy state target applier with
          | none => state
          | some power => dislodgeImpaledArrow state reg target power source subs) cs)

def stepImpaledHit (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId)
    (id : PowerInstanceId) (source : Option CardInstance) (subs : List (ModId × ModelId)) : CombatState := Id.run do
  let some power := (cs.findCreature target).bind (fun c => c.powers.find? (·.instanceId == id)) | return cs
  let some impaled := ImpaledArrows.fromData power.internalData | return cs
  let hitCounter := impaled.counterAfterHit
  let reset := updateImpaledArrows cs target id fun arrows => { arrows with hitCounter }
  if impaled.hitCounter ≤ 1 then return dislodgeImpaledArrow reset reg target power source subs
  else return reset

/-- `ImpaledPower.DislodgeAllArrows`: pop each arrow before running its callbacks.
    The caller owns removal of the now-empty power. -/
def releaseImpaledArrows (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId)
    (power : PowerInstance) (source : Option CardInstance) (subs : List (ModId × ModelId)) : CombatState :=
  match power.applierId.bind cs.findCreature |>.bind (·.playerId) |>.bind cs.findPlayer with
  | none => cs
  | some shooter =>
      let slots := (ImpaledArrows.fromData power.internalData).elim [] (·.slots)
      slots.foldl (fun state slot =>
        let popped := updateImpaledArrows state target power.instanceId
          fun imp => { imp with slots := imp.slots.drop 1 }
        releaseArrow popped reg shooter power.applierId slot source subs) cs

def releaseArrowsOnDeath (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId)
    (source : Option CardInstance) (subs : List (ModId × ModelId)) : CombatState := Id.run do
  let some creature := cs.findCreature target | return cs
  if creature.isAlive then return cs
  return creature.powers.foldl (fun s p =>
    if p.modelId != impaledPowerModelId then s else
    let released := if (p.applierId.bind s.findCreature).any Creature.isAlive then
      releaseImpaledArrows s reg target p source subs
    else s
    removePower released target p.instanceId) cs

def enterMonsterReviveState (cs : CombatState) (oid : CreatureId) (pid : PowerInstanceId)
    (revKey : String) (followUp : Option String) : CombatState :=
  let patched := cs.patchPowerData oid pid [(revKey, some (.bool true))]
  patched.updateCreature oid fun c =>
    { c with monster := c.monster.map fun m =>
        let defaultFollowUp :=
          if !m.nextMoveId.isEmpty && m.nextMoveId != "REVIVE_MOVE" && m.nextMoveId != "STUNNED" then
            m.nextMoveId
          else m.stateLog.getLast?.getD m.currentMoveId
        { m with
          nextMoveId := "REVIVE_MOVE"
          stunFollowUp := some (followUp.getD defaultFollowUp)
          stunMoveId := none
          intendsToAttack := false } }

def setMonsterMoveImmediate (cs : CombatState) (oid : CreatureId) (moveId : String)
    (followUp : Option String := none) : CombatState :=
  cs.updateCreature oid fun c =>
    { c with monster := c.monster.map fun m =>
        { m with
          currentMoveId := moveId
          nextMoveId := moveId
          stunFollowUp := followUp
          stunMoveId := none
          intendsToAttack := false } }

def returnStolenDeckCard (cs : CombatState) (targetCid : CreatureId) (card : CardInstance) : CombatState :=
  match (cs.findCreature targetCid).bind (·.playerId) with
  | none => cs
  | some pid => cs.updatePlayer pid fun p => { p with deck := p.deck ++ [card] }

def spawnEncounterMonstersWithIds (cs : CombatState) (side : CombatSide)
    (specs : List SpawnMonsterSpec) : CombatState × List CreatureId :=
  let startId := cs.allCreatures.foldl (fun n c => max n c.id) cs.nextInstanceId + 1
  let (rev, revIds, nextId, rng') := specs.foldl (fun (acc, ids, cid, rng) spec =>
    let (lo, hi) := if cs.ascensionLevel ≥ 8 then (spec.minHpAsc, spec.maxHpAsc) else (spec.minHpBase, spec.maxHpBase)
    let span := hi + 1 - lo
    let (hp, nextRng) := if span ≤ 1 then (lo, rng) else let (off, r) := rng.nextInt span; (lo + off, r)
    let c : Creature :=
      { id := cid, modelId := spec.modelId, side := side
      , currentHp := hp, maxHp := hp
      , monster := some
          { modelId := spec.modelId
          , currentMoveId := spec.initialMoveId
          , slotName := spec.slotName
          , spawnedThisTurn := (cs.currentSide == side)
          , shouldDisappearFromDoom := spec.shouldDisappearFromDoom } }
    (c :: acc, cid :: ids, cid + 1, nextRng)) ([], [], startId, cs.rng)
  let spawned := rev.reverse
  let spawnedIds := revIds.reverse
  let cs' := match side with
    | .enemy => { cs with enemies := cs.enemies ++ spawned, nextInstanceId := max cs.nextInstanceId nextId, rng := rng' }
    | .player => { cs with allies := cs.allies ++ spawned, nextInstanceId := max cs.nextInstanceId nextId, rng := rng' }
    | .none => cs
  (cs', spawnedIds)

def spawnEncounterMonsters (cs : CombatState) (side : CombatSide)
    (specs : List SpawnMonsterSpec) : CombatState :=
  (spawnEncounterMonstersWithIds cs side specs).1

/-- Creature.SetUniqueMonsterHpValue filters against the current side before scaling.
    A singleton pool still consumes a Niche draw. -/
def rollSpawnHp (cs : CombatState) (spec : SpawnMonsterSpec) (factor : Dec) (r : Rng) :
    Except String (SpawnMonsterSpec × Rng) := do
  let (lo, hi) := if cs.ascensionLevel ≥ 8 then (spec.minHpAsc, spec.maxHpAsc)
    else (spec.minHpBase, spec.maxHpBase)
  let pool := List.range' lo (hi + 1 - lo)
  let unused := pool.filter fun hp => !cs.enemies.any (·.maxHp == hp)
  let (some hp, next) := r.nextItem (if unused.isEmpty then pool else unused)
    | throw "invalid HP range for monster spawn"
  let scaled := if cs.players.length > 1 then
      ((Dec.ofNat (hp * cs.players.length)).mul factor).toNat else hp
  return ({ spec with minHpBase := scaled, maxHpBase := scaled, minHpAsc := scaled, maxHpAsc := scaled }, next)

/-- Dispatch `Hook.AfterCurrentHpChanged` to live run/combat listeners. -/
def dispatchCurrentHpChanged (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId)
    (delta : Dec) (subs : List (ModId × ModelId) := []) : CombatState :=
  if Dec.eqVal delta Dec.zero then cs
  else match cs.findCreature target with
    | none => cs
    | some creature =>
        let refs := snapshotRunListeners { players := cs.players } (some cs) [] subs
        refs.foldl (fun s ref =>
          if containsRunDeckListener s ref || containsListener s ref then
            let effects := (reg ref.modelId).afterCurrentHpChanged (resolveListenerCtx s ref) s creature delta
            effects.foldl (fun st eff =>
              match eff with
              | .applyPowerById tid pId amt pType allowNeg applier stackType =>
                  let tmpl : PowerInstance :=
                    { instanceId := 0, modelId := pId, ownerId := tid, powerType := pType
                    , stackType, allowNegative := allowNeg }
                  (applyPower st reg tmpl tid (Dec.ofInt amt) applier subs).1
              | .updateRelicData pid mid patches =>
                  st.patchRelicData pid mid patches
              | .setRelicCounter pid mid value =>
                  st.setRelicCounter pid mid value) s
          else s) cs

/-- Positive assignment from CreatureCmd.SetCurrentHp:907–923. This emits an HP
    change, without a hit, damage or block absorption. -/
def setHpToOne (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId)
    (subs : List (ModId × ModelId) := []) : CombatState :=
  match cs.findCreature target with
  | none => cs
  | some c =>
    let updated := cs.updateCreature target fun old => { old with currentHp := 1 }
    dispatchCurrentHpChanged updated reg target (Dec.ofInt (1 - (c.currentHp : Int))) subs

def dispatchCreatureAddedToCombat (cs : CombatState) (reg : BehaviorRegistry) (creatureId : CreatureId)
    (subs : List (ModId × ModelId) := []) : CombatState :=
  if !cs.isInProgress || cs.isEnding then cs
  else
    runSnapshotHooks (snapshotCombatListeners cs subs) cs fun s ref =>
      match s.findCreature creatureId with
      | none => s
      | some creature =>
          let effects := (reg ref.modelId).afterCreatureAddedToCombat (resolveListenerCtx s ref) s creature
          effects.foldl (fun st eff =>
            match eff with
            | .setHpToOne tid => setHpToOne st reg tid subs
            | .applyPower tid power amount applier =>
                (applyPower st reg power tid amount applier subs).1) s

/-- Allocate one replacement in its encounter slot. A fixed HP range still draws
    from Niche. Entry powers belong to the new creature, not the dead listener. -/
def spawnRolled (cs : CombatState) (reg : BehaviorRegistry) (spec : SpawnMonsterSpec)
    (factor : Dec) (power : Option (PowerInstance × Nat)) (subs : List (ModId × ModelId)) :
    CombatState :=
  match cs.nicheRng with
  | none => { cs with deathEffectError := some "missing Niche stream for death spawn" }
  | some rng =>
      match rollSpawnHp cs spec factor rng with
      | .error msg => { cs with deathEffectError := some msg }
      | .ok (rolled, next) =>
          let (spawned, ids) := spawnEncounterMonstersWithIds { cs with nicheRng := some next } .enemy [rolled]
          let targetCid := spawned.nextInstanceId - 1
          let afterAdd := ids.foldl (fun st cid => dispatchCreatureAddedToCombat st reg cid subs) spawned
          match power with
          | none => afterAdd
          | some (template, n) =>
              (applyPower afterAdd reg template targetCid (Dec.ofNat n) none subs).1

/-- CombatState.CreateCreature allocates HP before CreatureCmd.Add. Both allocations
    see the original enemies. The second creature enters before the first. -/
def rollSpawnPair (cs : CombatState) (first second : SpawnMonsterSpec)
    (factor : Dec) : Except String (SpawnMonsterSpec × SpawnMonsterSpec × Rng) := do
  let some rng := cs.nicheRng | throw "missing Niche stream for death spawn"
  let (a, r) ← rollSpawnHp cs first factor rng
  let (b, r') ← rollSpawnHp cs second factor r
  return (a, b, r')

def spawnPair (cs : CombatState) (reg : BehaviorRegistry) (first second : SpawnMonsterSpec)
    (powers : List (PowerInstance × Nat)) (applier : CreatureId) (factor : Dec)
    (subs : List (ModId × ModelId)) : CombatState :=
  match rollSpawnPair cs first second factor with
  | .error msg => { cs with deathEffectError := some msg }
  | .ok (a, b, rng) =>
      let (spawned, ids) := spawnEncounterMonstersWithIds { cs with nicheRng := some rng } .enemy [a, b]
      let cid := spawned.nextInstanceId - 2
      let afterAdd := ids.foldl (fun st cid => dispatchCreatureAddedToCombat st reg cid subs) spawned
      let applied := powers.foldl (fun state (power, amount) =>
        (applyPower state reg power cid (Dec.ofNat amount) (some applier) subs).1) afterAdd
      let (delayed, others) := applied.enemies.partition (·.id == cid)
      { applied with enemies := others ++ delayed }

/-- Native `AfterDeath` for confirmed deaths, before clearing the dead creature's powers.
    Shrink follows the original applier through stacks and is not removed on a player's death. -/
def dispatchConfirmedDeath (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId)
    (source : Option CardInstance) (subs : List (ModId × ModelId) := [])
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none)
    (onDamageTargets : Option (CombatState → List CreatureId → Dec → ValueProp → Option CreatureId → CombatState) := none) :
    CombatState :=
  let released := releaseArrowsOnDeath cs reg target source subs
  let afterShrink := if !(released.findCreature target).any (fun dead => dead.isDead && !dead.isPlayer) then released
    else runSnapshotHooks (snapshotCombatListeners released subs) released fun state ref =>
      match ref with
      | .power owner iid mid =>
          if mid == ModelId.mkPower "SHRINK_POWER" &&
              ((state.findCreature owner).bind (fun c => c.powers.find? (·.instanceId == iid))).any
                (·.applierId == some target) then
            removePower state owner iid
          else state
      | _ => state
  match afterShrink.findCreature target with
  | none => afterShrink
  | some dead =>
      if !dead.isDead then afterShrink
      else
        let fatalEligible := shouldOwnerDeathTriggerFatal afterShrink reg dead
        runSnapshotHooks (snapshotCombatListeners afterShrink subs) afterShrink fun state ref =>
          let effects := (reg ref.modelId).afterDeath (resolveListenerCtx state ref) state dead false fatalEligible
          effects.foldl (fun s eff =>
            match eff with
            | .modifyCardEnergyCost pid cid modifier =>
                s.updatePlayer pid fun p =>
                  { p with combatState := p.combatState.map fun pcs =>
                      { pcs with piles := pcs.piles.mapCards fun c =>
                          if c.instanceId == cid then { c with energyCost := c.energyCost.addModifier modifier } else c } }
            | .increaseCardDataNatAndRemovePower pid cid deckVer key delta powerOwner powerId =>
                let bump (c : CardInstance) : CardInstance :=
                  { c with internalData := c.internalData.set key (.nat (c.internalData.getNatD key 0 + delta)) }
                let updated := s.updatePlayer pid fun p =>
                  { p with
                    combatState := p.combatState.map fun pcs =>
                      { pcs with piles := pcs.piles.mapCards fun c =>
                          if c.instanceId == cid then bump c else c }
                    deck := match deckVer with
                      | none => p.deck
                      | some did => p.deck.map fun c => if c.instanceId == did then bump c else c }
                removePower updated powerOwner powerId
            | .gainEnergy pid amount =>
                gainPlayerEnergy s reg pid (Dec.ofNat amount) subs
            | .drawCards pid count =>
                resolveDraw onDraw s reg pid count subs
            | .enterReviveState oid pid revKey followUp =>
                enterMonsterReviveState s oid pid revKey followUp
            | .setMaxAndCurrentHp tid amount =>
                s.updateCreature tid (·.setMaxAndCurrentHpInternal (Dec.ofNat amount))
            | .returnGold pid amount => s.recordReturnedGold pid amount
            | .spawnRolled spec factor power =>
                spawnRolled s reg spec factor power subs
            | .spawnPair first second powers applier factor =>
                spawnPair s reg first second powers applier factor subs
            | .spawnMonsters side specs =>
                let (spawned, ids) := spawnEncounterMonstersWithIds s side specs
                ids.foldl (fun st cid => dispatchCreatureAddedToCombat st reg cid subs) spawned
            | .stunMonster tid followUp =>
                let fallback := ((s.findCreature tid).bind (·.monster)).elim "" fun m =>
                  m.stateLog.getLast?.getD m.currentMoveId
                stunMonster s tid (followUp.getD fallback)
            | .applyPower tid power amount applier =>
                (applyPower s reg power tid amount applier subs).1
            | .gainBlock tid amt props =>
                (gainBlockNoReactions s reg tid amt props none subs).1
            | .removePower oid instId =>
                removePowerWithHooks s reg oid instId
            | .updatePowerData oid instId patches =>
                s.patchPowerData oid instId patches
            | .setMonsterMove oid moveId followUp =>
                setMonsterMoveImmediate s oid moveId followUp
            | .returnStolenDeckCard tid card =>
                returnStolenDeckCard s tid card
            | .damageLivingPlayers amt props =>
                let targets := (s.allies.filter fun c => c.isAlive && c.isPlayer).map (·.id)
                match onDamageTargets with
                | some f => f s targets amt props none
                | none => s) state

/-- `CreatureCmd.Escape`: dislodge before removal, even for a dead applier.
    Escape clears powers without death reactions and detaches the still-living creature. -/
def escapeCreature (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId)
    (subs : List (ModId × ModelId) := []) : CombatState := Id.run do
  let some creature := cs.findCreature target | return cs
  if creature.isDead then return cs
  let released := creature.powers.foldl (fun s p =>
    if p.modelId == impaledPowerModelId then
      releaseImpaledArrows s reg target p none subs
    else s) cs
  let current := (released.findCreature target).getD creature
  let escaped := { current with
    powers := [], isHittableFlag := false
    monster := current.monster.map fun m =>
      { m with currentMoveId := "", nextMoveId := "", stunFollowUp := none, stunMoveId := none, stateLog := [] } }
  return { released with
    allies := released.allies.filter (·.id != target)
    enemies := released.enemies.filter (·.id != target)
    escapedCreatures := released.escapedCreatures ++ [escaped] }

/-- Ref: `CreatureCmd.Heal`. -/
def heal (cs : CombatState) (targetId : CreatureId) (amount : Dec) : CombatState :=
  cs.updateCreature targetId (fun c => c.healInternal amount)

/-- Heal `targetId` and emit `Hook.AfterCurrentHpChanged` when `amount > 0`. -/
def healWithHooks (cs : CombatState) (reg : BehaviorRegistry) (targetId : CreatureId)
    (amount : Dec) (subs : List (ModId × ModelId) := []) : CombatState :=
  let healed := heal cs targetId amount
  if Dec.zero < amount then dispatchCurrentHpChanged healed reg targetId amount subs else healed

def shouldStripPowerForPlow (powerId : PowerInstanceId) (p : PowerInstance) : Bool :=
  p.instanceId == powerId || p.modelId == ModelId.mkPower "STRENGTH_POWER" ||
    (Sts2Model.Catalog.temporaryPowerLink p.modelId.entry).any (·.1 == "STRENGTH_POWER")

def stunAndStripStrength (cs : CombatState) (targetId : CreatureId) (powerId : PowerInstanceId)
    (followUp : Option String) : CombatState :=
  let stripped := match cs.findCreature targetId with
    | none => cs
    | some live => removePowers cs live (shouldStripPowerForPlow powerId)
  let fallback := ((stripped.findCreature targetId).bind (·.monster)).elim "" (·.currentMoveId)
  stunMonster stripped targetId (followUp.getD fallback)

/-- Dispatch `AfterDamageReceived` to the actual receiver, after all results of this
    damage command have been computed. A lethal result only dispatches if the
    receiver is no longer dead. -/
def dispatchDamageReceived (cs : CombatState) (reg : BehaviorRegistry)
    (result : DamageResult) (dealerId : Option CreatureId) (source : Option CardInstance)
    (modSubscribers : List (ModId × ModelId))
    (onDamageEnemies : CombatState → CreatureId → Dec → ValueProp → CombatState := fun s _ _ _ => s)
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none)
    (onGenerate : Option (CombatState → PlayerId → String → PileType → CardPilePosition → Nat → CombatState) := none)
    (onDamageTargets : Option (CombatState → List CreatureId → Dec → ValueProp → Option CreatureId → CombatState) := none)
    (onKill : Option (CombatState → CreatureId → CombatState) := none) :
    CombatState :=
  if result.wasTargetKilled && (cs.findCreature result.receiverId).any Creature.isDead then cs
  else
    runSnapshotHooks (snapshotCombatListeners cs modSubscribers) cs fun acc ref =>
      let ctx := resolveListenerCtx acc ref
      let target := result.receiverId
      let effects := (reg ref.modelId).afterDamageReceived ctx acc result dealerId source
      effects.foldl (fun s effect =>
        match effect with
        | .applyBuff power amount =>
            let template : PowerInstance :=
              { instanceId := 0, ownerId := target, modelId := power, powerType := .buff, stackType := .counter }
            (applyPower s reg template target amount (some target) modSubscribers).1
        | .removePower instId => removePower s target instId
        | .decrementPower instId =>
            (modifyPowerAmount s reg target instId (Dec.ofInt (-1)) none modSubscribers).1
        | .impaledHit id => stepImpaledHit s reg target id source modSubscribers
        | .setRelicCounter owner relic value => s.setRelicCounter owner relic value
        | .healReceiver amount => healWithHooks s reg target (Dec.ofNat amount) modSubscribers
        | .damageEnemies dealer amount props => onDamageEnemies s dealer amount props
        | .updateRelicData owner relic patches => s.patchRelicData owner relic patches
        | .drawCards pid count => resolveDraw onDraw s reg pid count modSubscribers
        | .stunAndStripStrength powerId followUp => stunAndStripStrength s target powerId followUp
        | .updatePowerData oid instId patches => s.patchPowerData oid instId patches
        | .stunWithMove stunMoveId followUp =>
            let fallback := ((s.findCreature target).bind (·.monster)).elim "" fun m =>
              m.stateLog.getLast?.getD m.currentMoveId
            stunMonster s target (followUp.getD fallback) stunMoveId
        | .addGeneratedCards pid entry pile pos count =>
            resolveGenerate onGenerate s reg pid entry pile pos count modSubscribers
        | .dealDamage rDealer rTarget rAmt rProps =>
            match onDamageTargets with
            | some f => f s [rTarget] rAmt rProps rDealer
            | none => s
        | .removeAndKill oid pid =>
            let s1 := removePowerWithHooks s reg oid pid
            match onKill with
            | some f => f s1 oid
            | none => s1
        | .applyPowerById tid pid amt pType allowNeg applier =>
            let tmpl : PowerInstance :=
              { instanceId := 0, modelId := pid, ownerId := tid, powerType := pType
              , stackType := .counter, allowNegative := allowNeg }
            (applyPower s reg tmpl tid (Dec.ofInt amt) applier modSubscribers).1) acc

/-- This native hook is still dispatched for the hit that ends combat. -/
def dispatchBlockBroken (cs : CombatState) (reg : BehaviorRegistry) (targetId : CreatureId)
    (breaker : Option CreatureId) (subs : List (ModId × ModelId)) : CombatState :=
  match cs.findCreature targetId with
  | none => cs
  | some target =>
      let dealer := breaker.bind cs.findCreature
      runSnapshotHooks (snapshotCombatListeners cs subs) cs fun s ref =>
        match (reg ref.modelId).afterBlockBroken (resolveListenerCtx s ref)
            ((s.findCreature targetId).getD target) dealer with
        | none => s
        | some (.applyDebuff model amount applier) =>
            let template : PowerInstance :=
              { instanceId := 0, modelId := model, ownerId := targetId, powerType := .debuff }
            (applyPower s reg template targetId amount (some applier) subs).1
        | some (.stunAndRemovePower followUp power) =>
            removePower (stunMonster s targetId followUp) targetId power

/-- `KillWithoutCheckingWinCondition` kills surviving secondary enemies when
    their last primary dies. This is a death, not another damage receipt. -/
def killRemainingSecondaries (cs : CombatState) (reg : BehaviorRegistry)
    (source : Option CardInstance) (subs : List (ModId × ModelId))
    (afterHpLost : CombatState → CreatureId → Nat → CombatState)
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none) : CombatState :=
  if cs.enemies.any (fun c => c.isAlive && c.isPrimaryEnemy) then cs
  else
    let survivors := cs.enemies.filter (·.isAlive)
    survivors.foldl (fun s candidate =>
      match s.findCreature candidate.id with
      | some live =>
          if !live.isAlive || !(shouldDie s reg live subs).1 then s
          else
            let noHp := s.updateCreature live.id fun c => { c with currentHp := 0 }
            let reacted := dispatchConfirmedDeath (afterHpLost noHp live.id live.currentHp) reg live.id source subs onDraw
            (reacted.findCreature live.id).elim reacted fun current =>
              removePowers reacted current (shouldRemovePowerOnDeath reg current)
      | none => s) cs

def applyPreventDeathEffect (cs : CombatState) (reg : BehaviorRegistry) (targetId : CreatureId)
    (eff : PreventDeathEffect) (subs : List (ModId × ModelId) := []) : CombatState :=
  match eff with
  | .consumePotionAndHealMaxHpPercent pid slotIdx potionId percent minHeal =>
      let consumed := cs.updatePlayer pid fun p =>
        { p with potions := p.potions.zipIdx.map fun (opt, idx) => if idx == slotIdx then none else opt }
      let scale := Dec.ofScaled percent.mantissa (percent.scale + 2)
      let healAmt := Dec.max minHeal (Dec.mul (Dec.ofNat ((consumed.findCreature targetId).elim 0 (·.maxHp))) scale)
      let healed := healWithHooks consumed reg targetId healAmt subs
      if !(healed.findCreature targetId).any Creature.isAlive then healed
      else
        let potion : PotionInstance := { modelId := potionId }
        let refs := snapshotRunListeners { players := healed.players } (some healed) [] subs
        refs.foldl (fun state ref =>
          if containsRunDeckListener state ref || containsListener state ref then
            let effects := (reg ref.modelId).afterPotionUsed (resolveListenerCtx state ref)
              state pid potion (some targetId)
            effects.foldl (fun s subEff =>
              match subEff with
              | .applyPowerById tid pId amt pType allowNeg applier skipNew stackType =>
                  let tmpl : PowerInstance :=
                    { instanceId := 0, modelId := pId, ownerId := tid, powerType := pType, stackType, allowNegative := allowNeg }
                  let (next, applied) := applyPower s reg tmpl tid (Dec.ofInt amt) applier subs
                  if skipNew && !(s.findCreature tid).any (·.hasPower pId) then
                    applied.elim next fun power =>
                      next.updateCreature tid fun c =>
                        { c with powers := c.powers.map fun p =>
                            if p.instanceId == power.instanceId then { p with skipNextDurationTick := true } else p }
                  else next
              | .heal cid amount => healWithHooks s reg cid amount subs
              | _ => s) state
          else state) healed
  | .markRelicUsedAndHealMaxHpPercent pid relic usedKey percent minHeal =>
      let marked := cs.patchRelicData pid relic [(usedKey, some (.bool true))]
      let scale := Dec.ofScaled percent.mantissa (percent.scale + 2)
      let healAmt := Dec.max minHeal (Dec.mul (Dec.ofNat ((marked.findCreature targetId).elim 0 (·.maxHp))) scale)
      healWithHooks marked reg targetId healAmt subs

def tryPreventDeath (fuel : Nat) (cs : CombatState) (reg : BehaviorRegistry) (targetId : CreatureId)
    (force : Bool) (subs : List (ModId × ModelId) := []) : CombatState × Bool :=
  match fuel with
  | 0 => (cs, true)
  | k + 1 =>
      match cs.findCreature targetId with
      | none => (cs, false)
      | some c =>
          if force || c.maxHp == 0 then (cs, true)
          else
            let (allowDie, preventer?) := shouldDie cs reg c subs
            if allowDie then (cs, true)
            else match preventer? with
              | none => (cs, false)
              | some ref =>
                  if !containsListener cs ref then (cs, false)
                  else match (reg ref.modelId).afterPreventingDeath (resolveListenerCtx cs ref) cs c with
                    | none => (cs, false)
                    | some eff =>
                        let cs' := applyPreventDeathEffect cs reg targetId eff subs
                        if (cs'.findCreature targetId).any Creature.isAlive then (cs', false)
                        else tryPreventDeath k cs' reg targetId force subs

/-- Resolve post-hit hooks in source order before cleaning up dead pets. -/
def settleDamageResults (hit : CombatState × List DamageResult) (reg : BehaviorRegistry)
    (dealerId : Option CreatureId) (source : Option CardInstance)
    (modSubscribers : List (ModId × ModelId))
    (afterHpLost : CombatState → CreatureId → Nat → CombatState)
    (onDamageEnemies : CombatState → CreatureId → Dec → ValueProp → CombatState := fun s _ _ _ => s)
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none)
    (onGenerate : Option (CombatState → PlayerId → String → PileType → CardPilePosition → Nat → CombatState) := none)
    (onDamageTargets : Option (CombatState → List CreatureId → Dec → ValueProp → Option CreatureId → CombatState) := none)
    (onKill : Option (CombatState → CreatureId → CombatState) := none) :
    CombatState × List DamageResult :=
  let givenAndReceived := hit.2.foldl (fun s r =>
    let s := if r.wasBlockBroken then dispatchBlockBroken s reg r.receiverId dealerId modSubscribers else s
    let reacted := afterHpLost s r.receiverId r.unblockedDamage
    let next := dispatchDamageGiven reacted reg r dealerId source modSubscribers afterHpLost
    dispatchDamageReceived next reg r dealerId source modSubscribers onDamageEnemies onDraw onGenerate onDamageTargets onKill) hit.1
  let afterDeath := hit.2.foldl (fun state result =>
    if result.wasTargetKilled then
      let (checked, allowDie) := tryPreventDeath 10 state reg result.receiverId false modSubscribers
      if !allowDie then checked
      else
        let released := dispatchConfirmedDeath checked reg result.receiverId source modSubscribers onDraw onDamageTargets
        let primaryDied := (released.findCreature result.receiverId).any (fun c => c.isDead && c.isPrimaryEnemy)
        let finalized := finalizeDamageDeath released reg result
        if primaryDied then killRemainingSecondaries finalized reg source modSubscribers afterHpLost onDraw else finalized
    else state) givenAndReceived
  (afterDeath, hit.2)

/-- Unpowered reaction damage to a list of targets (respecting `props` for block/unblockable). -/
def dealReactionDamageToTargets (cs : CombatState) (reg : BehaviorRegistry) (targets : List CreatureId)
    (amount : Dec) (props : ValueProp) (dealer : Option CreatureId)
    (subs : List (ModId × ModelId)) : CombatState :=
  if dealer.any (fun d => (cs.findCreature d).any Creature.isDead) then cs
  else
    let batch := targets.foldl (fun (s, rs) tid =>
      let (hit, results) := resolveDamageHit s reg tid amount props
        dealer none .all subs (fun _ _ _ => none) true
      (hit, results.reverseAux rs)) (cs, [])
    (settleDamageResults (batch.1, batch.2.reverse) reg dealer none subs (fun s _ _ => s)).1

/-- Unpowered AoE reaction damage to enemies (respecting `props` for block/unblockable). -/
def dealReactionDamageToEnemies (cs : CombatState) (reg : BehaviorRegistry) (dealer : CreatureId)
    (amount : Dec) (props : ValueProp) (subs : List (ModId × ModelId)) : CombatState :=
  dealReactionDamageToTargets cs reg (cs.hittableEnemies.map (·.id)) amount props (some dealer) subs

/-- The modeled HP-loss reaction damages enemies without power or block. It cannot trigger
    Thorns or redirect damage to Osty, so it needs no nested HP-loss damage dispatch. -/
def dealHpLossReactionDamage (cs : CombatState) (reg : BehaviorRegistry) (dealer : CreatureId)
    (amount : Dec) (subs : List (ModId × ModelId)) : CombatState :=
  dealReactionDamageToEnemies cs reg dealer amount DamageProps.nonCardHpLoss subs

def dispatchHpLost (cs : CombatState) (reg : BehaviorRegistry) (target : CreatureId) (lost : Nat)
    (subs : List (ModId × ModelId)) : CombatState :=
  if lost == 0 then cs else
    let afterDmg := match cs.findCreature target with
      | none => cs
      | some creature =>
          let refs := snapshotRunListeners { players := cs.players } (some cs) [] subs
          refs.foldl (fun s ref =>
            if containsRunDeckListener s ref || containsListener s ref then
              match (reg ref.modelId).afterHpLostDamageEnemies (resolveListenerCtx s ref) s creature lost with
              | none => s
              | some (dealer, amount) => dealHpLossReactionDamage s reg dealer amount subs
            else s) cs
    dispatchCurrentHpChanged afterDmg reg target (Dec.ofInt (-(lost : Int))) subs

def confirmDeathCleanup (cs : CombatState) (reg : BehaviorRegistry) (targetId : CreatureId)
    (wasPrimary : Bool) (modSubscribers : List (ModId × ModelId))
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none) : CombatState × Bool :=
  let reacted := dispatchConfirmedDeath cs reg targetId none modSubscribers onDraw
    (some fun s tids amt props dealer => dealReactionDamageToTargets s reg tids amt props dealer modSubscribers)
  let detached := (reacted.findCreature targetId).elim reacted fun current =>
    removePowers reacted current (shouldRemovePowerOnDeath reg current)
  let finalized := detached.updateCreature targetId fun current =>
    { current with isHittableFlag := current.isHittableFlag && current.petOwnerId.isNone }
  let closed := if wasPrimary then
      killRemainingSecondaries finalized reg none modSubscribers
        (fun s receiver lost => dispatchHpLost s reg receiver lost modSubscribers) onDraw
    else finalized
  (closed, true)

/-- Ref: `CreatureCmd.Kill`. Respects `Hook.ShouldDie` unless `force = true`. -/
def kill (cs : CombatState) (reg : BehaviorRegistry) (targetId : CreatureId)
    (force : Bool := false) (modSubscribers : List (ModId × ModelId) := [])
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none) :
    CombatState × Bool :=
  match cs.findCreature targetId with
  | none => (cs, false)
  | some c =>
      let (allowDie, preventer?) :=
        if force || c.maxHp == 0 then (true, none) else shouldDie cs reg c modSubscribers
      let preventEff? :=
        if allowDie then none
        else preventer?.bind fun ref =>
          if containsListener cs ref then
            (reg ref.modelId).afterPreventingDeath (resolveListenerCtx cs ref) cs c
          else none
      if !allowDie && preventEff?.isNone then (cs, false)
      else
        let noHp := cs.updateCreature targetId fun cr => { cr with currentHp := 0 }
        let lost := dispatchHpLost noHp reg targetId c.currentHp modSubscribers
        match preventEff? with
        | none => confirmDeathCleanup lost reg targetId c.isPrimaryEnemy modSubscribers onDraw
        | some eff =>
            let prevented := applyPreventDeathEffect lost reg targetId eff modSubscribers
            if (prevented.findCreature targetId).any Creature.isAlive then (prevented, false)
            else
              let (checked, allow2) := tryPreventDeath 9 prevented reg targetId false modSubscribers
              if !allow2 then (checked, false)
              else confirmDeathCleanup checked reg targetId c.isPrimaryEnemy modSubscribers onDraw

def finishDamage (hit : CombatState × List DamageResult) (reg : BehaviorRegistry)
    (dealerId : Option CreatureId) (source : Option CardInstance)
    (modSubscribers : List (ModId × ModelId))
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none)
    (onGenerate : Option (CombatState → PlayerId → String → PileType → CardPilePosition → Nat → CombatState) := none) :
    CombatState × List DamageResult :=
  settleDamageResults hit reg dealerId source modSubscribers
    (fun s receiver lost => dispatchHpLost s reg receiver lost modSubscribers)
    (fun s dealer amt props => dealReactionDamageToEnemies s reg dealer amt props modSubscribers)
    onDraw onGenerate
    (some fun s tids amt props dealer => dealReactionDamageToTargets s reg tids amt props dealer modSubscribers)
    (some fun s tid => (kill s reg tid false modSubscribers onDraw).1)

/-- Resolve single-target damage without re-dispatching `BeforeDamageReceived`. -/
def damageSingleTargetCore (cs : CombatState) (reg : BehaviorRegistry)
    (originalTargetId : CreatureId) (amount : Dec) (props : ValueProp)
    (dealerId : Option CreatureId) (cardSource : Option CardInstance)
    (hookType : ModifyDamageHookType := ModifyDamageHookType.all)
    (modSubscribers : List (ModId × ModelId) := []) (cardPlay : Option CardPlay := none)
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none)
    (onGenerate : Option (CombatState → PlayerId → String → PileType → CardPilePosition → Nat → CombatState) := none) :
    CombatState × List DamageResult :=
  finishDamage (resolveDamageHit cs reg originalTargetId amount props dealerId cardSource hookType modSubscribers
    (fun _ _ _ => none) false cardPlay) reg dealerId cardSource modSubscribers onDraw onGenerate

/-- Resolve one hit up through recording results, without the batch's after callbacks. -/
def damageHitWithBeforeReceived (cs : CombatState) (reg : BehaviorRegistry)
    (originalTargetId : CreatureId) (amount : Dec) (props : ValueProp)
    (dealerId : Option CreatureId) (cardSource : Option CardInstance)
    (hookType : ModifyDamageHookType := ModifyDamageHookType.all)
    (modSubscribers : List (ModId × ModelId) := []) (dealerAlreadyChecked : Bool := false)
    (cardPlay : Option CardPlay := none)
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none)
    (onGenerate : Option (CombatState → PlayerId → String → PileType → CardPilePosition → Nat → CombatState) := none) :
    CombatState × List DamageResult :=
  resolveDamageHit cs reg originalTargetId amount props dealerId cardSource hookType modSubscribers
    (dealerAlreadyChecked := dealerAlreadyChecked) (cardPlay := cardPlay) fun target modifiedAmt dealer =>
    let effects := collectBeforeDamageReceivedEffects cs reg target modifiedAmt props dealer modSubscribers
    if effects.isEmpty then none
    else some (effects.foldl (fun acc eff =>
      match eff with
      | .dealDamage rDealer rTarget rAmt rProps =>
          (damageSingleTargetCore acc reg rTarget rAmt rProps rDealer none .all modSubscribers none onDraw onGenerate).1
      | _ => acc) cs)

/-- Single-target damage with before and after callbacks. -/
def damageSingleTarget (cs : CombatState) (reg : BehaviorRegistry)
    (originalTargetId : CreatureId) (amount : Dec) (props : ValueProp)
    (dealerId : Option CreatureId) (cardSource : Option CardInstance)
    (hookType : ModifyDamageHookType := ModifyDamageHookType.all)
    (modSubscribers : List (ModId × ModelId) := []) (cardPlay : Option CardPlay := none)
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none)
    (onGenerate : Option (CombatState → PlayerId → String → PileType → CardPilePosition → Nat → CombatState) := none) :
    CombatState × List DamageResult :=
  finishDamage (damageHitWithBeforeReceived cs reg originalTargetId amount props
    dealerId cardSource hookType modSubscribers false cardPlay onDraw onGenerate) reg dealerId cardSource modSubscribers onDraw onGenerate

/-- Damage multiple targets sequentially. Ref: `CreatureCmd.Damage`. -/
def damage (cs : CombatState) (reg : BehaviorRegistry)
    (targetIds : List CreatureId) (amount : Dec) (props : ValueProp)
    (dealerId : Option CreatureId := none) (cardSource : Option CardInstance := none)
    (hookType : ModifyDamageHookType := ModifyDamageHookType.all)
    (modSubscribers : List (ModId × ModelId) := []) (cardPlay : Option CardPlay := none)
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none)
    (onGenerate : Option (CombatState → PlayerId → String → PileType → CardPilePosition → Nat → CombatState) := none) :
    CombatState × List DamageResult :=
  if (dealerId.bind cs.findCreature).any Creature.isDead then
    (cs, targetIds.map (emptyDamageResult · props))
  else
    let (state, revResults) := targetIds.foldl (fun (accState, accRes) tid =>
      let (s', rs) := damageHitWithBeforeReceived accState reg tid amount props dealerId cardSource hookType modSubscribers true cardPlay onDraw onGenerate
      (s', rs.reverseAux accRes)) (cs, [])
    finishDamage (state, revResults.reverse) reg dealerId cardSource modSubscribers onDraw onGenerate

/-- Ref: `CreatureCmd.LoseBlock`. -/
def loseBlock (cs : CombatState) (reg : BehaviorRegistry) (targetId : CreatureId) (amount : Dec)
    (remover : Option CreatureId := none) (subs : List (ModId × ModelId) := []) : CombatState :=
  if !cs.isInProgress || cs.isEnding || amount ≤ Dec.zero || isCombatEnding cs reg subs then cs
  else match cs.findCreature targetId with
    | none => cs
    | some target =>
        if target.isDead || target.block == 0 then cs
        else
          let next := target.loseBlockInternal amount
          let s := cs.updateCreature targetId (fun _ => next)
          if next.block == 0 then dispatchBlockBroken s reg targetId remover subs else s

/-- Ref: `CreatureCmd.SetMaxHp`. -/
def setMaxHp (cs : CombatState) (targetId : CreatureId) (amount : Dec) : CombatState :=
  cs.updateCreature targetId (fun c => c.setMaxHpInternal amount)

/-- Ref: `CreatureCmd.SetMaxAndCurrentHp` (`CreatureCmd.cs:1000-1004`). -/
def setMaxAndCurrentHp (cs : CombatState) (targetId : CreatureId) (amount : Dec) : CombatState :=
  cs.updateCreature targetId (fun c => c.setMaxAndCurrentHpInternal amount)

/-- Bounded recursive block gain dispatching `Hook.AfterBlockGained` (`BeaconOfHopePower`, `JuggernautPower`). -/
def gainBlockFuel : Nat → CombatState → BehaviorRegistry → CreatureId → Dec → ValueProp →
    Option CardInstance → List (ModId × ModelId) → Option CardPlay → CombatState × Dec
  | 0, cs, reg, tid, amt, props, cardSource, subs, cardPlay =>
      gainBlockNoReactions cs reg tid amt props cardSource subs cardPlay
  | fuel + 1, cs, reg, tid, amt, props, cardSource, subs, cardPlay =>
      let (afterGain, modified) := gainBlockNoReactions cs reg tid amt props cardSource subs cardPlay
      match afterGain.findCreature tid with
      | none => (afterGain, modified)
      | some _receiver =>
          if !afterGain.isInProgress || afterGain.isEnding || isCombatEnding afterGain reg subs then
            (afterGain, modified)
          else
            let reacted := runSnapshotHooks (snapshotCombatListeners afterGain subs) afterGain fun s ref =>
              match s.findCreature tid with
              | none => s
              | some liveReceiver =>
                  let effects := (reg ref.modelId).afterBlockGained
                    (resolveListenerCtx s ref) s liveReceiver modified props cardSource
                  effects.foldl (fun acc eff =>
                    match eff with
                    | .damageRandomEnemy dealer dmg dProps =>
                        let targets := acc.hittableEnemies
                        if targets.isEmpty then acc
                        else
                          let (idx, rng) := acc.rng.nextInt targets.length
                          match targets[idx]? with
                          | none => { acc with rng }
                          | some enemy =>
                              (damageSingleTarget { acc with rng } reg enemy.id dmg dProps (some dealer) none .all subs).1
                    | .giveTeammatesBlock oid pid flagKey giveAmt =>
                        match acc.findCreature oid with
                        | none => acc
                        | some owner =>
                            let mates := (acc.getTeammatesOf owner.side).filter fun c =>
                              c.isAlive && c.isPlayer && c.id != oid
                            let flagged := acc.patchPowerData oid pid [(flagKey, some (.bool true))]
                            let given := mates.foldl (fun st mate =>
                              (gainBlockFuel fuel st reg mate.id giveAmt BlockProps.nonCardUnpowered none subs none).1) flagged
                            given.patchPowerData oid pid [(flagKey, none)]) s
            (reacted, modified)

/-- Ref: `CreatureCmd.GainBlock` (including `BlockGained` history and `Hook.AfterBlockGained`). -/
def gainBlock (cs : CombatState) (reg : BehaviorRegistry)
    (targetId : CreatureId) (amount : Dec) (props : ValueProp)
    (cardSource : Option CardInstance := none)
    (modSubscribers : List (ModId × ModelId) := []) (cardPlay : Option CardPlay := none) :
    CombatState × Dec :=
  gainBlockFuel 8 cs reg targetId amount props cardSource modSubscribers cardPlay

/-- Drain queued `PowerAmountReaction` entries emitted by `PowerCmd` (`Shroud`, `SleightOfFlesh`, `Vicious`). -/
def drainPowerReactionsFuel (reg : BehaviorRegistry) (subs : List (ModId × ModelId))
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState)) : Nat → CombatState → CombatState
  | 0, cs => { cs with pendingPowerReactions := [] }
  | fuel + 1, cs =>
      if cs.pendingPowerReactions.isEmpty then cs
      else
        let batch := cs.pendingPowerReactions
        let cleared := { cs with pendingPowerReactions := [] }
        let after := batch.foldl (fun s r =>
          if !s.isInProgress || s.isEnding || isCombatEnding s reg subs then s
          else match r with
            | .gainBlock tid amt props => (gainBlock s reg tid amt props none subs none).1
            | .dealDamage dealer tid amt props =>
                (damageSingleTarget s reg tid amt props dealer none .all subs none onDraw).1
            | .drawCards pid count => resolveDraw onDraw s reg pid count subs) cleared
        if after.pendingPowerReactions.isEmpty then after
        else drainPowerReactionsFuel reg subs onDraw fuel after

/-- Drain any pending `AfterPowerAmountChanged` reactions (`Shroud`, `SleightOfFlesh`, `Vicious`). -/
def drainPowerReactions (cs : CombatState) (reg : BehaviorRegistry)
    (subs : List (ModId × ModelId) := [])
    (onDraw : Option (CombatState → PlayerId → Nat → CombatState) := none) : CombatState :=
  if cs.pendingPowerReactions.isEmpty then cs
  else drainPowerReactionsFuel reg subs onDraw 16 cs

end Sts2Model.Command
