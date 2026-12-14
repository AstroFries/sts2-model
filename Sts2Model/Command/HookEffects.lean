import Sts2Model.Command.OrbCmd
import Sts2Model.Command.ArrowCmd
import Sts2Model.Command.OstyCmd

namespace Sts2Model.Command

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

/-- Remove card by `instanceId` from a list, returning `(removed?, remaining)`. -/
def removeCardById (cid : CardInstanceId) : List CardInstance → Option CardInstance × List CardInstance
  | [] => (none, [])
  | c :: cs =>
      if c.instanceId == cid then
        (some c, cs)
      else
        let (found, rest) := removeCardById cid cs
        (found, c :: rest)

/-- Insert a card into a pile list at `pos`. Ref: `CardPile.AddInternal`. -/
def insertIntoPileList (pos : CardPilePosition) (c : CardInstance) (xs : List CardInstance) :
    List CardInstance :=
  match pos with
  | .top => c :: xs
  | _    => xs ++ [c]

/-- Atomically move a card from whichever combat pile currently holds it into `destPile`.
    Preserves total card count and pile disjointness.
    Ref: `CardPileCmd.Add` + `CardModel.RemoveFromCurrentPile`. -/
def moveCard (piles : PlayerPiles) (cid : CardInstanceId) (destPile : PileType)
    (pos : CardPilePosition := .bottom) (transformCard : CardInstance → CardInstance := id) :
    PlayerPiles × Option CardInstance :=
  match piles.findPileOf cid with
  | none => (piles, none)
  | some srcPile =>
      let (optCard, srcRest) := removeCardById cid (piles.getPile srcPile)
      match optCard with
      | none => (piles, none)
      | some card =>
          let piles1 := piles.setPile srcPile srcRest
          let card' := transformCard card
          if destPile == .none || destPile == .deck then
            (piles1, some card')
          else
            let dstList := insertIntoPileList pos card' (piles1.getPile destPile)
            (piles1.setPile destPile dstList, some card')

/-- Move into discard without invoking `CardCmd.Discard`, as during hand cleanup. -/
def discardCard (cs : CombatState) (pid : PlayerId) (cid : CardInstanceId) : CombatState :=
  cs.updatePlayer pid fun p =>
    match p.combatState with
    | none => p
    | some pcs =>
        let (piles', _) := moveCard pcs.piles cid .discard .bottom
        { p with combatState := some { pcs with piles := piles' } }

/-- `NextInt(4)` is the high two bits of the next Xoshiro word: the
    53-bit fraction in `MegaRandom.NextDouble` is scaled by four then truncated. -/
private def rollEnergyCost (rng : Rng) : Int × Rng :=
  let (sample, next) := rng.nextULong
  ((sample >>> 62).toNat, next)

/-- Snecko Oil rolls only for non-X cards with a nonnegative unmodified cost,
    after its draw has resolved. Use the recipient's live hand in pile order. -/
def randomizeHandEnergyCosts (cs : CombatState) (pid : PlayerId) : CombatState := Id.run do
  let some rng := cs.combatEnergyCostsRng | return cs
  let some pcs := (cs.findPlayer pid).bind (·.combatState) | return cs
  let (last, rev) := pcs.piles.hand.foldl (fun (stream, cards) c =>
    if c.energyCost.costsX || c.energyCost.baseCost < 0 then (stream, c :: cards)
    else
      let (cost, next) := rollEnergyCost stream
      (next, { c with energyCost := c.energyCost.setThisTurnOrUntilPlayed cost } :: cards)) (rng, [])
  if last.counter == rng.counter then return cs
  return { cs.updatePlayer pid (fun p => { p with combatState := some { pcs with piles.hand := rev.reverse } }) with
    combatEnergyCostsRng := some last }

/-- `PoisonPower.Trigger` fixes its iteration budget at entry, but each hit reads the
    current stack. Decrement uses the normal power command, with no applier. -/
def triggerPoison (cs : CombatState) (reg : BehaviorRegistry) (ownerId : CreatureId)
    (iid : PowerInstanceId) (subs : List (ModId × ModelId)) : CombatState := Id.run do
  let some owner := cs.findCreature ownerId | return cs
  let some initial := owner.powers.find? (·.instanceId == iid) | return cs
  let accelerant := ModelId.mkPower "ACCELERANT_POWER"
  let count := (cs.getOpponentsOf owner.side).foldl (fun n c =>
    if c.isAlive then n + c.getPowerAmount accelerant else n) 1
  let rec tick (remaining : Nat) (state : CombatState) : CombatState :=
    match remaining with
    | 0 => state
    | n + 1 => Id.run do
        let some current := state.findCreature ownerId | return state
        if current.isDead then return state
        let some poison := current.powers.find? (·.instanceId == iid) | return state
        let damaged := (damageSingleTarget state reg ownerId (Dec.ofInt poison.amount) DamageProps.nonCardHpLoss
          none none .all subs).1
        if !(damaged.findCreature ownerId).any Creature.isAlive then return damaged
        return tick n (modifyPowerAmount damaged reg ownerId iid (Dec.ofInt (-1)) none subs).1
  return tick (min initial.amount.toNat count.toNat) cs

/-- Gameplay reactions after power detachment, which may themselves execute creature commands. -/
private def settlePowerRemoval (cs : CombatState) (reg : BehaviorRegistry)
    (power : PowerInstance) (subs : List (ModId × ModelId)) : CombatState := Id.run do
  if power.modelId != ModelId.mkPower "SANDPIT_POWER" then return cs
  let some owner := cs.findCreature power.ownerId | return cs
  let some target := power.targetId.bind cs.findCreature | return cs
  if owner.isDead || target.isDead then return cs
  let pets := cs.allies.filter (fun pet => target.playerId.isSome && pet.petOwnerId == target.playerId &&
    pet.modelId == ostyMonsterModelId)
  let victims := target :: pets
  return victims.foldl (fun s c => (kill s reg c.id true subs).1) cs

/-- Adjust a live power instance, then execute its removal reaction if the amount expired. -/
def modifyPowerCommand (cs : CombatState) (reg : BehaviorRegistry) (owner : CreatureId)
    (instanceId : PowerInstanceId) (delta : Dec) (applier : Option CreatureId := none)
    (subs : List (ModId × ModelId) := []) : CombatState :=
  let (next, amount) := modifyPowerAmount cs reg owner instanceId delta applier subs
  if amount > 0 || next.isEnding ||
      (next.findCreature owner).any (fun c => c.powers.any (·.instanceId == instanceId)) then next
  else ((cs.findCreature owner).bind (fun c => c.powers.find? (·.instanceId == instanceId))).elim next fun power =>
    settlePowerRemoval next reg power subs

/-- `PowerCmd.Remove<T>` uses the first matching instance; explicit removals match by its ID. -/
def removePowerCommand (cs : CombatState) (reg : BehaviorRegistry) (owner : CreatureId)
    (select : PowerInstance → Bool) (subs : List (ModId × ModelId) := []) : CombatState :=
  let power := (cs.findCreature owner).bind fun c => c.powers.find? select
  power.elim cs fun p => settlePowerRemoval (removePowerWithHooks cs reg owner p.instanceId) reg p subs

/-- Remove every power on `owner` whose `modelId` is not in `keep`, running detachment hooks in order.
    Ref: `ToughEgg.HatchMove` (`ToughEgg.cs:161-165`). -/
def removePowersExcept (cs : CombatState) (reg : BehaviorRegistry) (owner : CreatureId)
    (keep : List ModelId) (subs : List (ModId × ModelId) := []) : CombatState :=
  match cs.findCreature owner with
  | none => cs
  | some c =>
      let toRemove := (c.powers.filter fun p => !keep.contains p.modelId).map (·.instanceId)
      toRemove.foldl (fun s iid => removePowerCommand s reg owner (·.instanceId == iid) subs) cs

private def upgradeRandomDeckCardsCore (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (count : Nat) : CombatState := Id.run do
  if count == 0 then return cs
  let some selRng := cs.combatCardSelectionRng | return cs
  let some player := cs.findPlayer pid | return cs
  let mut avail := player.deck.filterMap fun c =>
    (tryUpgradeCard reg c).map fun _ => c.instanceId
  let mut rng := selRng
  let mut chosen : List CardInstanceId := []
  for _ in [:count] do
    if avail.isEmpty then break
    let (idx, nextRng) := rng.nextInt avail.length
    rng := nextRng
    if let some cid := avail[idx]? then
      chosen := cid :: chosen
      avail := avail.erase cid
  let next := cs.updatePlayer pid fun p =>
    { p with deck := p.deck.map fun c =>
        if chosen.contains c.instanceId then (tryUpgradeCard reg c).getD c else c }
  return { next with combatCardSelectionRng := some rng }
def stableCombatCardOrder (a b : CardInstance) : Bool :=
  let optionalId (a b : Option ModelId) : Ordering :=
    match a, b with
    | none, none => .eq
    | none, some _ => .lt
    | some _, none => .gt
    | some x, some y => compare x y
  let ord := (compare a.modelId b.modelId).then
    ((compare a.upgradeLevel b.upgradeLevel).then
      ((optionalId (a.enchantment.map (·.modelId)) (b.enchantment.map (·.modelId))).then
        ((optionalId (a.affliction.map (·.modelId)) (b.affliction.map (·.modelId))).then
          (compare (a.energyCost.getResolved a.isCanonical) (b.energyCost.getResolved b.isCanonical)))))
  ord != .gt

private def upgradeRandomDrawCardsCore (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (count : Nat) : CombatState :=
  if count == 0 then cs
  else match cs.combatCardSelectionRng, (cs.findPlayer pid).bind (·.combatState) with
    | none, _ | _, none => cs
    | some selRng, some pcs =>
        let upgradable := pcs.piles.draw.filter fun c => (tryUpgradeCard reg c).isSome
        let (shuffled, nextRng) := Rng.unstableShuffle (upgradable.mergeSort stableCombatCardOrder) selRng
        let chosenIds := (shuffled.take count).map (·.instanceId)
        let updated := cs.updatePlayer pid fun p =>
          { p with combatState := p.combatState.map fun st =>
              { st with piles.draw := st.piles.draw.map fun c =>
                  if chosenIds.contains c.instanceId then (tryUpgradeCard reg c).getD c else c } }
        { updated with combatCardSelectionRng := some nextRng }

private def upgradeHandCardsCore (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) : CombatState :=
  cs.updatePlayer pid fun p =>
    { p with combatState := p.combatState.map fun pcs =>
        { pcs with piles.hand := pcs.piles.hand.map fun c =>
            (tryUpgradeCard reg c).getD c } }

private def makeRandomHandCardFreeThisTurnCore (cs : CombatState) (reg : BehaviorRegistry)
    (pid : PlayerId) (subs : List (ModId × ModelId)) : CombatState := Id.run do
  if !cs.isInProgress || cs.isEnding || isCombatEnding cs reg subs then return cs
  let some selRng := cs.combatCardSelectionRng | return cs
  let some player := cs.findPlayer pid | return cs
  let some pcs := player.combatState | return cs
  let hand := pcs.piles.hand
  if hand.isEmpty then return cs
  let basePos (c : CardInstance) : Bool :=
    (!c.energyCost.costsX && c.energyCost.getWithModifiers c.isCanonical CostModifiers.none > 0) ||
    (!c.hasStarCostX && c.baseStarCost > 0)
  let effPos (c : CardInstance) : Bool :=
    (!c.energyCost.costsX &&
      c.energyCost.getWithModifiers c.isCanonical CostModifiers.all (fun localAmt =>
        (modifyEnergyCostInCombat cs reg c (Dec.ofInt localAmt) subs).truncate) > 0) ||
    (!c.hasStarCostX && (modifyStarCost cs reg c (Dec.ofInt c.currentStarCost) subs).truncate > 0)
  let t1 := hand.filter fun c => basePos c && effPos c
  let t2 := if t1.isEmpty then hand.filter effPos else t1
  let t3 := if t2.isEmpty then hand.filter basePos else t2
  let tier := if t3.isEmpty then hand else t3
  let (idx, nextRng) := selRng.nextInt tier.length
  match tier[idx]? with
  | none => return { cs with combatCardSelectionRng := some nextRng }
  | some picked =>
      let updated := cs.updatePlayer pid fun p =>
        { p with combatState := p.combatState.map fun st =>
            { st with piles := { st.piles with hand := st.piles.hand.map fun c =>
                if c.instanceId == picked.instanceId then c.setToFreeThisTurn else c } } }
      return { updated with combatCardSelectionRng := some nextRng }

/-- Guilty.cs:45–56: only the permanent instance ages, not its combat copies. -/
def tickDeckCard (card : CardInstance) (key : String) (limit : Nat) : Option CardInstance :=
  let seen := card.internalData.getNatD key + 1
  if seen ≥ limit then none
  else some { card with internalData := card.internalData.setNatNonZero key seen }

/-- `PlayerCmd.AddPet<T>`: summon an allied pet creature into combat, apply any
    room-entry power (such as `WUPPYS_LOYALTY_POWER`) before clamping initial HP,
    and dispatch `Hook.AfterCreatureAddedToCombat`. -/
private def summonCombatPet (cs : CombatState) (reg : BehaviorRegistry) (pid : PlayerId)
    (monsterId : ModelId) (currentHp maxHp : Nat) (isHittable : Bool)
    (initialPower : Option (ModelId × Int × PowerType × PowerStackType))
    (subs : List (ModId × ModelId)) : CombatState :=
  if cs.allies.any (fun c => c.modelId == monsterId && c.petOwnerId == some pid) then cs
  else match cs.findPlayer pid with
  | none => cs
  | some player =>
      if player.combatState.isNone then cs
      else
        let (newCid, cs1) := cs.allocInstanceId
        let pet : Creature :=
          { id := newCid
          , modelId := monsterId
          , side := .player
          , petOwnerId := some pid
          , currentHp := maxHp
          , maxHp := maxHp
          , isHittableFlag := isHittable }
        let cs2 := { cs1 with allies := cs1.allies ++ [pet] }
        let cs3 := cs2.updatePlayer pid fun p =>
          { p with combatState := p.combatState.map fun pcs =>
              { pcs with petIds := pcs.petIds ++ [newCid] } }
        let cs4 := match initialPower with
          | none => cs3
          | some (pId, amt, pType, stackType) =>
              let tmpl : PowerInstance :=
                { instanceId := 0, modelId := pId, ownerId := newCid
                , powerType := pType, stackType := stackType }
              (applyPower cs3 reg tmpl newCid (Dec.ofInt amt) none subs).1
        let cs5 :=
          if currentHp < maxHp then
            cs4.updateCreature newCid fun c => { c with currentHp := currentHp, isHittableFlag := isHittable }
          else cs4
        dispatchCreatureAddedToCombat cs5 reg newCid subs

/-- Execute a single non-batch hook effect. -/
private def executeHookEffectOne (acc : CombatState) (reg : BehaviorRegistry) (eff : HookEffect)
    (modSubscribers : List (ModId × ModelId)) (source : Option CardInstance) : CombatState :=
  match eff with
  | .tickDownDuration oid instId => tickDownDuration acc oid instId
  | .clearSkipDurationTick oid instId => clearSkipDurationTick acc oid instId
  | .decrementPower oid instId =>
      if (acc.findCreature oid).any Creature.isAlive then decrementPowerById acc oid instId else acc
  | .triggerPoison oid instId => triggerPoison acc reg oid instId modSubscribers
  | .modifyPowerAmount oid instId delta =>
      drainPowerReactions (modifyPowerCommand acc reg oid instId (Dec.ofInt delta) none modSubscribers) reg modSubscribers
  | .updatePowerData oid instId patches => acc.patchPowerData oid instId patches
  | .removePower oid instId => removePowerCommand acc reg oid (·.instanceId == instId) modSubscribers
  | .applyPowerById tid pid amt pType allowNeg applier skipNew stackType =>
      let tmpl : PowerInstance :=
        { instanceId := 0, modelId := pid, ownerId := tid, powerType := pType, stackType, allowNegative := allowNeg }
      let (next, applied) := applyPower acc reg tmpl tid (Dec.ofInt amt) applier modSubscribers
      let withSkip :=
        if skipNew && !(acc.findCreature tid).any (·.hasPower pid) then
          applied.elim next fun power =>
            next.updateCreature tid fun c =>
              { c with powers := c.powers.map fun p =>
                  if p.instanceId == power.instanceId then { p with skipNextDurationTick := true } else p }
        else next
      drainPowerReactions withSkip reg modSubscribers
  | .dealDamage dealerId targetId amt props =>
      (damageSingleTarget acc reg targetId amt props dealerId source .all modSubscribers).1
  | .damageEnemies dealer amount props =>
      (damage acc reg (acc.hittableEnemies.map (·.id)) amount props (some dealer) source .all modSubscribers).1
  | .damageRandomEnemy dealer amount props =>
      let targets := acc.hittableEnemies
      if targets.isEmpty then acc
      else
        let (index, rng) := acc.rng.nextInt targets.length
        match targets[index]? with
        | none => acc
        | some enemy =>
            (damageSingleTarget { acc with rng } reg enemy.id amount props dealer none .all modSubscribers).1
  | .setHpToOne cid => setHpToOne acc reg cid modSubscribers
  | .gainBlock targetId amt props =>
      (gainBlock acc reg targetId amt props source modSubscribers).1
  | .doomKillSide side => triggerSideDoomKill acc reg side modSubscribers
  | .channelOrb pid kind count =>
      count.fold (fun _ _ state => channelOrb state reg pid kind modSubscribers) acc
  | .activateFirstOrbPassives pid count => activateFirstOrbPassives reg pid modSubscribers count acc
  | .activateCountedOrbQueue pid => activateCountedOrbQueue acc reg pid modSubscribers
  | .addOrbSlots pid count =>
      if !acc.isInProgress || isCombatEnding acc reg modSubscribers then acc
      else addOrbSlots acc pid count
  | .gainEnergy pid amount => gainPlayerEnergy acc reg pid (Dec.ofNat amount) modSubscribers
  | .gainStars pid amount => (gainPlayerStars acc reg pid amount modSubscribers).1
  | .summonOsty pid amount =>
      (summonOsty acc reg pid amount modSubscribers).1
  | .setRelicCounter pid mid value => acc.setRelicCounter pid mid value
  | .updateRelicData pid mid patches => acc.patchRelicData pid mid patches
  | .heal cid amount => healWithHooks acc reg cid amount modSubscribers
  | .addCombatCardDamage pid cid delta =>
      modifyCardInPiles acc pid cid (·.addCombatBaseDamage delta)
  | .modifyCardEnergyCost pid cid modifier =>
      modifyCardInPiles acc pid cid fun c => { c with energyCost := c.energyCost.addModifier modifier }
  | .randomizeDrawnCardCost pid cid =>
      match acc.combatEnergyCostsRng with
      | none => acc
      | some rng =>
          let (cost, next) := rollEnergyCost rng
          modifyCardInPiles { acc with combatEnergyCostsRng := some next } pid cid fun c =>
            { c with energyCost := c.energyCost.setThisCombat cost }
  | .addCardKeyword pid cid keyword =>
      modifyCardInPiles acc pid cid (·.addKeyword keyword)
  | .disableCardEnchantment pid cid =>
      modifyCardInPiles acc pid cid fun c =>
        { c with enchantment := c.enchantment.map fun e => { e with disabled := true } }
  | .advanceMomentum pid cid amount =>
      modifyCardInPiles acc pid cid fun c =>
        { c with enchantment := c.enchantment.map fun e => { e with momentumDamage := e.momentumDamage + amount } }
  | .advanceGoopy pid cid deckVersion =>
      let grow (c : CardInstance) :=
        { c with enchantment := c.enchantment.map fun e => { e with amount := e.amount + 1 } }
      let played := modifyCardInPiles acc pid cid grow
      match deckVersion with
      | none => played
      | some id =>
          match played.players.find? (fun p => p.deck.any (·.instanceId == id)) with
          | none => played
          | some owner =>
              played.updatePlayer owner.playerId fun p =>
                { p with deck := p.deck.modify (p.deck.findIdx (·.instanceId == id)) grow }
  | .markArrowForDestruction pid slot =>
      updateArrowSlot acc pid slot fun arrow => { arrow with destroyAfterImpaled := true }
  | .moveDiscardCardToHand pid cid =>
      if !acc.isInProgress || acc.isEnding || isCombatEnding acc reg modSubscribers then acc
      else acc.updatePlayer pid fun p =>
        if !(acc.findCreature p.creatureId).any Creature.isAlive then p
        else { p with combatState := p.combatState.map fun pcs => Id.run do
          let some index := pcs.piles.discard.findIdx? (·.instanceId == cid) | return pcs
          let some card := pcs.piles.discard[index]? | return pcs
          let discard := pcs.piles.discard.eraseIdx index
          if pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then
            return { pcs with piles.discard := discard ++ [card] }
          else
            return { pcs with piles := { pcs.piles with discard, hand := pcs.piles.hand ++ [card] } } }
  | .moveCombatCardToHand pid cid =>
      if !acc.isInProgress || acc.isEnding || isCombatEnding acc reg modSubscribers then acc
      else acc.updatePlayer pid fun p =>
        if !(acc.findCreature p.creatureId).any Creature.isAlive then p
        else { p with combatState := p.combatState.map fun pcs =>
          match pcs.piles.findPileOf cid with
          | none | some .hand => pcs
          | some _ =>
              let dest := if pcs.piles.hand.length ≥ PlayerPiles.maxCardsInHand then .discard else .hand
              { pcs with piles := (moveCard pcs.piles cid dest .bottom).1 } }
  | .discardHandCards .. => acc
  | .loseEnergy pid amount =>
      losePlayerEnergy acc reg pid amount modSubscribers
  | .loseGold pid amount =>
      losePlayerGold acc pid amount
  | .patchCardData pid cid patches =>
      modifyCardInPiles acc pid cid fun c => { c with internalData := c.internalData.patch patches }
  | .tickDeckCard pid cid key limit =>
      acc.updatePlayer pid fun p =>
        { p with deck := p.deck.filterMap fun c =>
            if c.instanceId == cid then tickDeckCard c key limit else some c }
  | .upgradeRandomDeckCards pid count =>
      upgradeRandomDeckCardsCore acc reg pid count
  | .upgradeHandCards pid =>
      upgradeHandCardsCore acc reg pid
  | .makeRandomHandCardFreeThisTurn pid =>
      makeRandomHandCardFreeThisTurnCore acc reg pid modSubscribers
  | .procurePotion .. => acc
  | .upgradeRandomDrawCards pid count =>
      upgradeRandomDrawCardsCore acc reg pid count
  | .gainMaxHp target amount =>
      gainMaxHp acc target amount
  | .afflictCard pid cid aff =>
      modifyCardInPiles acc pid cid fun c =>
        if c.affliction.isNone then { c with affliction := some aff } else c
  | .clearPlayerAffliction pid affId =>
      clearPlayerAffliction acc pid affId
  | .removePowerById oid pid =>
      removePowerCommand acc reg oid (·.modelId == pid) modSubscribers
  | .summonPet pid monsterId curHp maxHp isHittable initPower =>
      summonCombatPet acc reg pid monsterId curHp maxHp isHittable initPower modSubscribers
  | .escapeCreature target =>
      escapeCreature acc reg target modSubscribers
  | .evokeLastOrb pid count =>
      count.fold (fun _ _ state => evokeLastOrb state reg pid true modSubscribers) acc
  | .channelRandomOrb pid count =>
      count.fold (fun _ _ state => channelRandomOrb state reg pid modSubscribers) acc
  | .applyPowerToRandomEnemy dealer pid amt pType =>
      let targets := acc.hittableEnemies
      if targets.isEmpty then acc
      else
        let (idx, rng) := acc.rng.nextInt targets.length
        match targets[idx]? with
        | none => { acc with rng }
        | some enemy =>
            let tmpl : PowerInstance :=
              { instanceId := 0, modelId := pid, ownerId := enemy.id, powerType := pType, stackType := .counter }
            let applied := (applyPower { acc with rng } reg tmpl enemy.id (Dec.ofInt amt) (some dealer) modSubscribers).1
            drainPowerReactions applied reg modSubscribers
  | .setPowerAmount oid instId newAmt =>
      setPowerAmountDirect acc oid instId newAmt
  | .addExtraGoldReward pid amount =>
      acc.recordExtraGoldReward pid amount
  | .addExtraCardRemovalReward pid count =>
      acc.recordExtraCardRemovalReward pid count
  | .killCreature target force =>
      (kill acc reg target force modSubscribers).1

/-- Execute emitted hook commands in order. A card callback can attribute damage to its source. -/
def executeHookEffects (cs : CombatState) (reg : BehaviorRegistry) (effects : List HookEffect)
    (modSubscribers : List (ModId × ModelId) := []) (source : Option CardInstance := none) : CombatState :=
  effects.foldl (fun acc eff =>
    match eff with
    | .discardHandCards pid cids =>
        if cids.isEmpty || !acc.isInProgress || acc.isEnding || isCombatEnding acc reg modSubscribers then acc
        else cids.foldl (fun state cid =>
          let ongoing := state.isInProgress && !state.isEnding && !isCombatEnding state reg modSubscribers
          let player := state.findPlayer pid
          let alive := (player.bind (state.findCreature ∘ Player.creatureId)).any Creature.isAlive
          let handCard := (player.bind (·.combatState)).bind fun pcs => pcs.piles.hand.find? (·.instanceId == cid)
          match handCard with
          | none => state
          | some card =>
              let moved := if ongoing && alive then discardCard state pid cid else state
              let logged := moved.recordHistory (.cardDiscarded moved.turnStamp pid cid)
              if !ongoing then logged
              else runSnapshotHooks (snapshotCombatListeners logged modSubscribers) logged fun s ref =>
                let react := (reg ref.modelId).afterCardDiscarded (resolveListenerCtx s ref) s card
                react.foldl (fun s' subEff => executeHookEffectOne s' reg subEff modSubscribers source) s) acc
    | .procurePotion pid mid =>
        let potion : PotionInstance := { modelId := mid }
        match acc.findPlayer pid with
        | none => acc
        | some player =>
            let allowed := (snapshotRunListeners { players := acc.players } (some acc) [] modSubscribers).all fun ref =>
              if containsRunDeckListener acc ref || containsListener acc ref then
                (reg ref.modelId).shouldProcurePotion (resolveListenerCtx acc ref) acc potion player
              else true
            if !allowed then acc
            else match player.addPotionToFirstEmptySlot potion with
              | none => acc
              | some updatedPlayer =>
                  let placed := acc.updatePlayer pid fun _ => updatedPlayer
                  let refs := snapshotRunListeners { players := placed.players } (some placed) [] modSubscribers
                  refs.foldl (fun s ref =>
                    if containsRunDeckListener s ref || containsListener s ref then
                      let react := (reg ref.modelId).afterPotionProcured (resolveListenerCtx s ref) s pid potion
                      react.foldl (fun s' subEff => executeHookEffectOne s' reg subEff modSubscribers source) s
                    else s) placed
    | _ => executeHookEffectOne acc reg eff modSubscribers source) cs

/-- `PotionCmd.TryToProcure`: check `ShouldProcurePotion`, place in first empty slot, and dispatch `AfterPotionProcured`. -/
def procurePotion (cs : CombatState) (behaviorReg : CombatState → BehaviorRegistry) (pid : PlayerId)
    (potion : PotionInstance) (modSubscribers : List (ModId × ModelId) := []) : CombatState × Bool :=
  match cs.findPlayer pid with
  | none => (cs, false)
  | some player =>
      let reg0 := behaviorReg cs
      let allowed := (snapshotRunListeners { players := cs.players } (some cs) [] modSubscribers).all fun ref =>
        if containsRunDeckListener cs ref || containsListener cs ref then
          (reg0 ref.modelId).shouldProcurePotion (resolveListenerCtx cs ref) cs potion player
        else true
      if !allowed then (cs, false)
      else match player.addPotionToFirstEmptySlot potion with
        | none => (cs, false)
        | some updatedPlayer =>
            let placed := cs.updatePlayer pid fun _ => updatedPlayer
            let refs := snapshotRunListeners { players := placed.players } (some placed) [] modSubscribers
            let afterHook := refs.foldl (fun s ref =>
              if containsRunDeckListener s ref || containsListener s ref then
                let reg := behaviorReg s
                executeHookEffects s reg
                  ((reg ref.modelId).afterPotionProcured (resolveListenerCtx s ref) s pid potion)
                  modSubscribers
              else s) placed
            (afterHook, true)

/-- `PotionCmd.Discard`: empty slot, then snapshot and dispatch `AfterPotionDiscarded`. -/
def discardCombatPotion (cs : CombatState) (behaviorReg : CombatState → BehaviorRegistry) (pid : PlayerId)
    (slotIdx : Nat) (modSubscribers : List (ModId × ModelId) := []) : CombatState × Bool :=
  match cs.findPlayer pid with
  | none => (cs, false)
  | some player =>
      match (player.potions[slotIdx]?).join with
      | none => (cs, false)
      | some potion =>
          let cleared := cs.updatePlayer pid fun p =>
            { p with potions := p.potions.zipIdx.map fun (opt, idx) => if idx == slotIdx then none else opt }
          let refs := snapshotRunListeners { players := cleared.players } (some cleared) [] modSubscribers
          let afterHook := refs.foldl (fun s ref =>
            if containsRunDeckListener s ref || containsListener s ref then
              let reg := behaviorReg s
              executeHookEffects s reg
                ((reg ref.modelId).afterPotionDiscarded (resolveListenerCtx s ref) s pid potion)
                modSubscribers
            else s) cleared
          (afterHook, true)

/-- `PlayerCmd.GainGold`: apply `ModifyGoldGained` hooks multiplicatively, truncate via `(int)amount`,
    update player gold, then dispatch `AfterGoldGained` hooks (`BowlerHat`, `DragonFruit`). -/
def gainPlayerGoldWithHooks (cs : CombatState) (behaviorReg : CombatState → BehaviorRegistry)
    (pid : PlayerId) (amount : Nat) (modSubscribers : List (ModId × ModelId) := []) : CombatState :=
  match cs.findPlayer pid with
  | none => cs
  | some player =>
      let refs := snapshotRunListeners { players := cs.players } (some cs) [] modSubscribers
      let finalAmt := refs.foldl (fun acc ref =>
        if containsRunDeckListener cs ref || containsListener cs ref then
          (behaviorReg cs ref.modelId).modifyGoldGained (resolveListenerCtx cs ref) player acc
        else acc) (Dec.ofNat amount)
      if !(Dec.zero < finalAmt) then cs
      else
        let added := finalAmt.truncate.toNat
        let updated := cs.updatePlayer pid fun p => { p with gold := p.gold + added }
        let afterRefs := snapshotRunListeners { players := updated.players } (some updated) [] modSubscribers
        afterRefs.foldl (fun s ref =>
          if containsRunDeckListener s ref || containsListener s ref then
            match s.findPlayer pid with
            | none => s
            | some pNow =>
                let reg := behaviorReg s
                executeHookEffects s reg
                  ((reg ref.modelId).afterGoldGained (resolveListenerCtx s ref) s pNow)
                  modSubscribers
          else s) updated

end Sts2Model.Command
