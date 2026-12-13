/-
  Encoders from internal Lean simulation state/events to `Wire*` DTOs and JSON text.
-/
import Sts2Model.Replay.TraceCodec.Wire

namespace Sts2Model.Replay

open Lean
open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Multiplayer
open Sts2Model.Combat

def encodeModelId (m : ModelId) : WireModelId :=
  { category := m.category, entry := m.entry }

def encodeChoiceResult : ChoiceResult → WireChoiceResult
  | .cards ids   => { «type» := "cards", ids := ids }
  | .creature c  => { «type» := "creature", creatureId := some c }
  | .index idx   => { «type» := "index", index := some idx }
  | .skipped     => { «type» := "skipped" }

def encodeActionPayload : ReplayActionPayload → WireActionPayload
  | .playCard cid tid          => { «type» := "playCard", cardId := some cid, targetId := tid }
  | .usePotion slot tid        => { «type» := "usePotion", slotIdx := some slot, targetId := tid }
  | .discardPotion slot        => { «type» := "discardPotion", slotIdx := some slot }
  | .endPlayerTurn cbo         => { «type» := "endPlayerTurn", canBackOut := cbo }
  | .undoEndPlayerTurn         => { «type» := "undoEndPlayerTurn" }
  | .readyToBeginEnemyTurn     => { «type» := "readyToBeginEnemyTurn" }
  | .hookAction hid            => { «type» := "hookAction", hookId := some hid }
  | .voteMapCoord r c          => { «type» := "voteMapCoord", row := some r, col := some c }
  | .moveMapCoord r c          => { «type» := "moveMapCoord", row := some r, col := some c }
  | .pickRelic mid             => { «type» := "pickRelic", relicId := some (encodeModelId mid) }
  | .voteNextAct               => { «type» := "voteNextAct" }

def encodeCombatReplayEvent (ce : CombatReplayEvent) : WireCombatReplayEvent :=
  { eventType := encodeCombatReplayEventType ce.eventType
  , playerId := ce.playerId
  , payload := ce.payload.map encodeActionPayload
  , hookId := ce.hookId
  , actionId := ce.actionId
  , choiceId := ce.choiceId
  , choiceResult := ce.choiceResult.map encodeChoiceResult }

def encodeOutOfCombatSync : OutOfCombatSyncEvent → WireOutOfCombatSyncEvent
  | .mapVote r c =>
      { «type» := "mapVote", row := r, col := c }
  | .mapMove r c pt rt =>
      { «type» := "mapMove", row := r, col := c
      , pointType := some (encodeMapPointType pt), roomType := some (encodeRoomType rt) }
  | .eventChoice key gd hd =>
      { «type» := "eventChoice", optionKey := some key, goldDelta := gd, hpDelta := hd }
  | .merchantBuy cardOpt cost =>
      { «type» := "merchantBuy", cardModel := cardOpt.map encodeModelId, goldCost := cost }
  | .restSiteHeal amt =>
      { «type» := "restSiteHeal", healAmt := amt }
  | .rewardPick cardOpt gain =>
      { «type» := "rewardPick", cardModel := cardOpt.map encodeModelId, goldGain := gain }
  | .treasureRelicPick rid rar =>
      { «type» := "treasureRelicPick", relicId := some (encodeModelId rid), rarity := encodeRelicRarity rar }
  | .actAdvance =>
      { «type» := "actAdvance" }

def encodeOpaqueDelta (d : OpaqueStateDelta) : WireOpaqueDelta :=
  { label := d.label
  , hpDeltas := d.hpDeltas.map fun p => { id := p.1, delta := p.2 }
  , blockDeltas := d.blockDeltas.map fun p => { id := p.1, delta := p.2 }
  , powerDeltas := d.powerDeltas.map fun p =>
      { creatureId := p.1, category := p.2.1.category, entry := p.2.1.entry, delta := p.2.2 }
  , energyDeltas := d.energyDeltas.map fun p => { id := p.1, delta := p.2 }
  , starsDeltas := d.starsDeltas.map fun p => { id := p.1, delta := p.2 } }

def encodeTimelineEvent (ev : TimelineEvent) : WireTimelineEvent :=
  let base : WireTimelineEvent :=
    { seqIdx := ev.seqIdx
    , actIndex := ev.actIndex
    , floor := ev.floor
    , roundNumber := ev.roundNumber
    , actorPlayerId := ev.actorPlayerId
    , kind := "" }
  match ev.kind with
  | .combat ce =>
      { base with kind := "combat", combat := some (encodeCombatReplayEvent ce) }
  | .pauseActionForChoice aid opts =>
      { base with kind := "pauseActionForChoice", pauseActionId := some aid
                , cancelPlayCardActions := opts.cancelPlayCardActions }
  | .endRoundAndRunEnemies =>
      { base with kind := "endRoundAndRunEnemies" }
  | .runSync rEv =>
      { base with kind := "runSync", runSync := some (encodeOutOfCombatSync rEv) }
  | .opaqueStep delta =>
      { base with kind := "opaqueStep", opaqueDelta := some (encodeOpaqueDelta delta) }

def encodePower (p : PowerInstance) : WirePower :=
  { instanceId := p.instanceId
  , modelEntry := p.modelId.entry
  , applierId := p.applierId
  , targetId := p.targetId
  , powerType := encodePowerType p.powerType
  , stackType := encodePowerStackType p.stackType
  , allowNegative := p.allowNegative
  , amount := p.amount
  , impaled := ImpaledArrows.fromData p.internalData
  , yahTriggered := p.internalData.getBoolD InternalKey.yahTriggered false
  , skittishTriggered := p.internalData.getBoolD InternalKey.skittishTriggered false
  , lullabyTriggered := p.internalData.getBoolD InternalKey.lullabyTriggered false
  , darkEmbraceEtherealCount := p.internalData.getNatD InternalKey.darkEmbraceEtherealCount 0
  , drawsUntilTrigger := p.internalData.getNat? InternalKey.drawsUntilTrigger
  , stolenGold := p.internalData.getNat? "stolenGold"
  , stolenStats := p.internalData.entries.filterMap fun (key, val) => do
      let .dec amount := val | none
      return (← key.toNat?, amount.mantissa, amount.scale)
  , damageReceivedThisTurn := p.internalData.getNat? "damageReceivedThisTurn"
  , playsUntilTrigger := p.internalData.getNat? InternalKey.playsUntilTrigger }

private def encodeLocalCost (m : LocalCostModifier) : WireLocalCost :=
  let kind := match m.costType with | .none => "none" | .absolute => "absolute" | .relative => "relative"
  ⟨m.amount, kind, m.expiration.endOfTurn, m.expiration.whenPlayed, m.isReduceOnly⟩

def encodeCard (c : CardInstance) : WireCard :=
  { instanceId := c.instanceId
  , modelEntry := c.modelId.entry
  , ownerId := c.ownerId
  , deckVersionId := c.deckVersionId
  , deckVersionKnown := c.enchantment.any (·.modelId == ModelId.mkEnchantment "GOOPY")
  , cardType := encodeCardType c.cardType
  , rarity := encodeCardRarity c.rarity
  , targetType := encodeTargetType c.targetType
  , baseCost := c.energyCost.baseCost
  , costsX := c.energyCost.costsX
  , canonicalCost := if c.energyCost.canonical == c.energyCost.baseCost then none else some c.energyCost.canonical
  , energyCostModifiers := c.energyCost.localModifiers.map encodeLocalCost
  , temporaryStarCosts := c.temporaryStarCosts.map (fun m => ⟨m.cost, m.clearsWhenTurnEnds, m.clearsWhenCardIsPlayed⟩)
  , starCost := c.baseStarCost
  , starCostX := c.hasStarCostX
  , upgradeLevel := c.upgradeLevel
  , baseReplayCount := c.baseReplayCount
  , extraReplayThisTurn := c.extraReplayThisTurn
  , enchantment := c.enchantment.bind fun e =>
      if e.modelId.category == ModelCategory.enchantment.slug && isModeledWireEnchantment e.modelId.entry then
        some { modelEntry := e.modelId.entry, amount := e.amount, momentumDamage := e.momentumDamage
               disabled := e.disabled }
      else none
  , baseDamage := c.baseDamage.truncate
  , baseBlock := c.baseBlock.truncate
  , unknownPointQuest := c.unknownPointQuest.map fun q =>
      ⟨q.visits, q.reward, q.finalBlacklist.map encodeRoomType, c.internalData.getNatD InternalKey.questRoomsEntered⟩
  , florescenceExhausted := c.internalData.getNat? InternalKey.florescenceExhausted
  , gainsBlock := c.gainsBlock
  , singleTurnSly := c.singleTurnSly
  , keywords := c.keywords.filterMap fun kw => (cardKeywordNames.find? (·.2 == kw)).map (·.1)
  , tags := c.tags.filterMap fun tag => (cardTagNames.find? (·.2 == tag)).map (·.1) }

def encodeRelic (r : RelicInstance) : WireRelic :=
  { modelEntry := r.modelId.entry
  , rarity := encodeRelicRarity r.rarity
  , isMelted := r.isMelted
  , isWax := r.isWax
  , waxCombats := r.internalData.getNatD InternalKey.waxCombats
  , storedCards := r.storedCards.map encodeCard
  , counter := r.counter
  , attackToDoubleCardId := r.internalData.getNat? InternalKey.attackToDoubleCardId
  , treasureRoomsEntered := r.internalData.getNatD InternalKey.treasureRoomsEntered 0
  , jossPaperEtherealCount := r.internalData.getNatD InternalKey.jossPaperEtherealCount 0
  , pocketwatchPlayedLastTurn := r.internalData.getNatD InternalKey.pocketwatchPlayedLastTurn 0 }

def encodePotion : Option PotionInstance → WirePotion
  | none   => { modelEntry := none }
  | some p => { modelEntry := some p.modelId.entry }

def encodeCreature (c : Creature) : WireCreature :=
  { id := c.id
  , modelEntry := c.modelId.entry
  , modelCategory := c.modelId.category
  , side := encodeCombatSide c.side
  , playerId := c.playerId
  , petOwnerId := c.petOwnerId
  , currentHp := c.currentHp
  , maxHp := c.maxHp
  , block := c.block
  , powers := c.powers.map encodePower
  , monsterMoveId := c.monster.map (·.currentMoveId)
  , monsterStateLog := (c.monster.map (·.stateLog)).getD []
  , monsterNextMoveId := (c.monster.map (·.nextMoveId)).filter (· != "")
  , monsterStunFollowUp := c.monster.bind (·.stunFollowUp)
  , monsterStunMoveId := c.monster.bind (·.stunMoveId)
  , monsterLastSpawned := c.monster.bind (·.lastSpawned)
  , monsterMovesPerformed := c.monster.elim 0 (·.movesPerformed)
  , monsterSlotName := c.monster.elim "" (·.slotName)
  , monsterIntendsToAttack := c.monster.any (·.intendsToAttack)
  , monsterSpawnedThisTurn := c.monster.any (·.spawnedThisTurn)
  , monsterShouldDisappearFromDoom := c.monster.all (·.shouldDisappearFromDoom)
  , monsterEscalation := c.monster.bind fun m =>
      if c.modelId == ModelId.mkMonster "AEONGLASS" || m.escalation != 0 then some m.escalation else none }

private def encodeArrowSlot (slot : ArrowSlot) : WireArrowSlot :=
  let status := match slot.status with
    | .retrieved => "retrieved"
    | .away => "away"
    | .destroyed => "destroyed"
  { status, destroyAfterImpaled := slot.destroyAfterImpaled }

def encodeRng (r : Rng) : WireRng :=
  { counter := r.counter
  , s0 := uInt64ToStr r.state.s0
  , s1 := uInt64ToStr r.state.s1
  , s2 := uInt64ToStr r.state.s2
  , s3 := uInt64ToStr r.state.s3 }

def encodePlayer (p : Player) : WirePlayer :=
  let (eng, bme, strs, tn, hd, dr, ds, ex) :=
    match p.combatState with
    | none => (0, 3, 0, 1, [], [], [], [])
    | some pcs =>
        ( pcs.energy, pcs.baseMaxEnergy, pcs.stars, pcs.turnNumber
        , pcs.piles.hand.map encodeCard
        , pcs.piles.draw.map encodeCard
        , pcs.piles.discard.map encodeCard
        , pcs.piles.exhaust.map encodeCard )
  { playerId := p.playerId
  , creatureId := p.creatureId
  , characterEntry := p.characterId.entry
  , energy := eng
  , baseMaxEnergy := bme
  , stars := strs
  , turnNumber := tn
  , hand := hd
  , draw := dr
  , discard := ds
  , exhaust := ex
  , deck := p.deck.map encodeCard
  , relics := p.relics.map encodeRelic
  , potions := p.potions.map encodePotion
  , arrows := p.combatState.elim [] (fun pcs => pcs.arrows.map encodeArrowSlot)
  , unlockedEpochIds := p.unlockedEpochIds
  , nonCombatGenerationRng := p.nonCombatGenerationRng.map encodeRng }

def encodeCombatSnapshot (cs : CombatState) : WireCombatSnapshot :=
  { combatId := cs.combatId
  , roundNumber := cs.roundNumber
  , currentSide := encodeCombatSide cs.currentSide
  , isInProgress := cs.isInProgress
  , isEnding := cs.isEnding
  , nextInstanceId := cs.nextInstanceId
  , ascensionLevel := some cs.ascensionLevel
  , rng := encodeRng cs.rng
  , monsterAiRng := cs.monsterAiRng.map encodeRng
  , shuffleRng := cs.shuffleRng.map encodeRng
  , combatEnergyCostsRng := cs.combatEnergyCostsRng.map encodeRng
  , combatCardSelectionRng := cs.combatCardSelectionRng.map encodeRng
  , combatOrbsRng := cs.combatOrbsRng.map encodeRng
  , combatCardGenerationRng := cs.combatCardGenerationRng.map encodeRng
  , combatPotionGenerationRng := cs.combatPotionGenerationRng.map encodeRng
  , nicheRng := cs.nicheRng.map encodeRng
  , allies := cs.allies.map encodeCreature
  , enemies := cs.enemies.map encodeCreature
  , returnedGold := cs.returnedGold, isBlitz := cs.isBlitz, isDread := cs.isDread
  , escapedCreatures := cs.escapedCreatures.map encodeCreature
  , players := cs.players.map encodePlayer }

def encodeRunSnapshot (rs : RunState) : WireRunSnapshot :=
  { runSeed := uInt64ToStr rs.runSeed
  , currentActIndex := rs.currentActIndex
  , ascensionLevel := rs.ascensionLevel
  , gold := rs.gold
  , totalFloors := rs.totalFloors
  , currentRoom := encodeRoomType rs.currentRoom }

def encodeTimelineState (st : TimelineState) : WireInitialState :=
  let pids :=
    if !st.queueSet.queues.isEmpty then st.queueSet.queues.map (·.ownerId)
    else match st.combat with
      | some cs => cs.players.map (·.playerId)
      | none    => [1]
  { run := encodeRunSnapshot st.runState
  , combat := st.combat.map encodeCombatSnapshot
  , playerIds := pids
  , nextActionId := st.queueSet.nextActionId
  , nextHookId := st.queueSet.nextHookId
  , nextChecksumId := st.counters.nextChecksumId
  , isInCombat := st.queueSet.isInCombat
  , canceledCount := st.queueSet.canceledCount }

def encodeArchiveBundle (archive : TimelineArchive) (keyframeStride : Nat := 2) :
    WireTraceBundle :=
  let csums := archive.keyframes.map fun kf =>
    { eventIndex := kf.eventIndex, checksum := uInt64ToStr kf.checksum }
  { schemaVersion := traceSchemaVersion
  , viewerPlayerId := archive.viewerPlayerId
  , keyframeStride := max 1 keyframeStride
  , initialState := encodeTimelineState archive.initialState
  , events := archive.events.map encodeTimelineEvent
  , expectedChecksums := csums }

def serializeTraceJson (bundle : WireTraceBundle) (pretty : Bool := false) : String :=
  let j := toJson bundle
  if pretty then j.pretty else j.compress

end Sts2Model.Replay
