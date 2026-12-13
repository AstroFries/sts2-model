/-
  Validated decoders from `Wire*` DTOs / JSON text into `TimelineArchive` & snapshots.
-/
import Std.Data.HashMap
import Sts2Model.Replay.TraceCodec.Wire
import Sts2Model.Catalog.Powers

namespace Sts2Model.Replay

open Lean
open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Multiplayer
open Sts2Model.Combat

def decodeModelId (w : WireModelId) : ModelId :=
  { category := w.category, entry := w.entry }

def decodeChoiceResult (w : WireChoiceResult) : Except String ChoiceResult :=
  match w.«type» with
  | "cards"    => .ok (.cards w.ids)
  | "creature" =>
      match w.creatureId with
      | some cid => .ok (.creature cid)
      | none     => .error "ChoiceResult 'creature' missing creatureId"
  | "index"    =>
      match w.index with
      | some idx => .ok (.index idx)
      | none     => .error "ChoiceResult 'index' missing index"
  | "skipped"  => .ok .skipped
  | t          => .error s!"Unknown ChoiceResult type: {t}"

def decodeActionPayload (w : WireActionPayload) : Except String ReplayActionPayload :=
  match w.«type» with
  | "playCard" =>
      match w.cardId with
      | some cid => .ok (.playCard cid w.targetId)
      | none     => .error "ActionPayload 'playCard' missing cardId"
  | "usePotion" =>
      match w.slotIdx with
      | some slot => .ok (.usePotion slot w.targetId)
      | none      => .error "ActionPayload 'usePotion' missing slotIdx"
  | "discardPotion" =>
      match w.slotIdx with
      | some slot => .ok (.discardPotion slot)
      | none      => .error "ActionPayload 'discardPotion' missing slotIdx"
  | "endPlayerTurn"         => .ok (.endPlayerTurn w.canBackOut)
  | "undoEndPlayerTurn"     => .ok .undoEndPlayerTurn
  | "readyToBeginEnemyTurn" => .ok .readyToBeginEnemyTurn
  | "hookAction" =>
      match w.hookId with
      | some hid => .ok (.hookAction hid)
      | none     => .error "ActionPayload 'hookAction' missing hookId"
  | "voteMapCoord" =>
      match w.row, w.col with
      | some r, some c => .ok (.voteMapCoord r c)
      | _, _           => .error "ActionPayload 'voteMapCoord' missing row/col"
  | "moveMapCoord" =>
      match w.row, w.col with
      | some r, some c => .ok (.moveMapCoord r c)
      | _, _           => .error "ActionPayload 'moveMapCoord' missing row/col"
  | "pickRelic" =>
      match w.relicId with
      | some rid => .ok (.pickRelic (decodeModelId rid))
      | none     => .error "ActionPayload 'pickRelic' missing relicId"
  | "voteNextAct"           => .ok .voteNextAct
  | t                       => .error s!"Unknown ActionPayload type: {t}"

def decodeCombatReplayEvent (w : WireCombatReplayEvent) : Except String CombatReplayEvent := do
  let et ← decodeCombatReplayEventType w.eventType
  let pl ← match w.payload with
    | none => .ok none
    | some wp => (decodeActionPayload wp).map some
  let cr ← match w.choiceResult with
    | none => .ok none
    | some wc => (decodeChoiceResult wc).map some
  .ok { eventType := et, playerId := w.playerId, payload := pl
      , hookId := w.hookId, actionId := w.actionId, choiceId := w.choiceId, choiceResult := cr }

def decodeOutOfCombatSync (w : WireOutOfCombatSyncEvent) : Except String OutOfCombatSyncEvent :=
  match w.«type» with
  | "mapVote" => .ok (.mapVote w.row w.col)
  | "mapMove" => do
      let pt ← match w.pointType with
        | some s => decodeMapPointType s
        | none   => .error "OutOfCombatSync 'mapMove' missing pointType"
      let rt ← match w.roomType with
        | some s => decodeRoomType s
        | none   => .error "OutOfCombatSync 'mapMove' missing roomType"
      .ok (.mapMove w.row w.col pt rt)
  | "eventChoice" =>
      match w.optionKey with
      | some k => .ok (.eventChoice k w.goldDelta w.hpDelta)
      | none   => .error "OutOfCombatSync 'eventChoice' missing optionKey"
  | "merchantBuy" =>
      .ok (.merchantBuy (w.cardModel.map decodeModelId) w.goldCost)
  | "restSiteHeal" =>
      .ok (.restSiteHeal w.healAmt)
  | "rewardPick" =>
      .ok (.rewardPick (w.cardModel.map decodeModelId) w.goldGain)
  | "treasureRelicPick" => do
      let rid ← match w.relicId with
        | some wm => .ok (decodeModelId wm)
        | none    => .error "OutOfCombatSync 'treasureRelicPick' missing relicId"
      let rar ← decodeRelicRarity w.rarity
      .ok (.treasureRelicPick rid rar)
  | "actAdvance" => .ok .actAdvance
  | t            => .error s!"Unknown OutOfCombatSync type: {t}"

def decodeOpaqueDelta (w : WireOpaqueDelta) : Except String OpaqueStateDelta :=
  .ok { label := w.label
      , hpDeltas := w.hpDeltas.map fun d => (d.id, d.delta)
      , blockDeltas := w.blockDeltas.map fun d => (d.id, d.delta)
      , powerDeltas := w.powerDeltas.map fun d => (d.creatureId, { category := d.category, entry := d.entry }, d.delta)
      , energyDeltas := w.energyDeltas.map fun d => (d.id, d.delta)
      , starsDeltas := w.starsDeltas.map fun d => (d.id, d.delta) }

def decodeTimelineEvent (w : WireTimelineEvent) : Except String TimelineEvent := do
  let kind ← match w.kind with
    | "combat" =>
        match w.combat with
        | some ce => (decodeCombatReplayEvent ce).map TimelineEventKind.combat
        | none    => .error s!"Event #{w.seqIdx} kind 'combat' missing combat payload"
    | "pauseActionForChoice" =>
        match w.pauseActionId with
        | some aid => .ok (.pauseActionForChoice aid { cancelPlayCardActions := w.cancelPlayCardActions })
        | none     => .error s!"Event #{w.seqIdx} kind 'pauseActionForChoice' missing pauseActionId"
    | "endRoundAndRunEnemies" =>
        .ok .endRoundAndRunEnemies
    | "runSync" =>
        match w.runSync with
        | some rEv => (decodeOutOfCombatSync rEv).map TimelineEventKind.runSync
        | none     => .error s!"Event #{w.seqIdx} kind 'runSync' missing runSync payload"
    | "opaqueStep" =>
        match w.opaqueDelta with
        | some opq => (decodeOpaqueDelta opq).map TimelineEventKind.opaqueStep
        | none     => .error s!"Event #{w.seqIdx} kind 'opaqueStep' missing opaque payload"
    | k => .error s!"Unknown TimelineEvent kind at #{w.seqIdx}: {k}"
  .ok { seqIdx := w.seqIdx
      , actIndex := w.actIndex
      , floor := w.floor
      , roundNumber := w.roundNumber
      , actorPlayerId := w.actorPlayerId
      , kind := kind }

private def nonSingletonPowers : List Sts2Model.Catalog.PowerCatalogEntry :=
  Sts2Model.Catalog.allPowers.filter (·.instanceType != .none)

def decodePower (ownerId : CreatureId) (w : WirePower) : Except String PowerInstance := do
  let pt ← decodePowerType w.powerType
  let st ← decodePowerStackType w.stackType
  let impaled := w.modelEntry == "IMPALED_POWER"
  let sicEm := w.modelEntry == "SIC_EM_POWER"
  if sicEm && w.applierId.isNone then throw s!"missing applierId for Sic 'Em power {w.instanceId}"
  if w.modelEntry == "SHRINK_POWER" && (w.applierId.isNone || w.amount == 0 ||
      !w.allowNegative || pt != .debuff || st != (if w.amount < 0 then .single else .counter)) then
    throw s!"invalid Shrink state for power {w.instanceId}"
  if impaled && (w.applierId.isNone || w.amount != 1 ||
      !w.impaled.any (fun a => !a.slots.isEmpty && a.hitCounter ≥ 1 && a.hitCounter ≤ 3)) then
    throw s!"invalid Impaled state for power {w.instanceId}"
  if w.modelEntry == "SANDPIT_POWER" && w.targetId.isNone then
    throw s!"missing targetId for Sandpit power {w.instanceId}"
  if w.modelEntry == "WITHERING_PRESENCE_POWER" &&
      (w.targetId.isNone || !w.playsUntilTrigger.any (fun n => n > 0 && n ≤ 6)) then
    throw s!"missing target or invalid play counter for Withering Presence power {w.instanceId}"
  if (w.modelEntry == "THIEVERY_POWER" || w.modelEntry == "HEIST_POWER") && w.targetId.isNone then
    throw s!"missing theft target for power {w.instanceId}"
  let d := InternalData.empty
    |> (·.setOptNat "stolenGold" w.stolenGold)
    |> (·.setOptNat "damageReceivedThisTurn" w.damageReceivedThisTurn)
    |> (fun d => ImpaledArrows.writeTo d (if impaled then w.impaled else none))
    |> (·.setBool InternalKey.yahTriggered w.yahTriggered)
    |> (·.setBool InternalKey.skittishTriggered w.skittishTriggered)
    |> (·.setBool InternalKey.lullabyTriggered w.lullabyTriggered)
    |> (·.setNatNonZero InternalKey.darkEmbraceEtherealCount
          (if w.modelEntry == "DARK_EMBRACE_POWER" then w.darkEmbraceEtherealCount else 0))
    |> (·.setOptNat InternalKey.drawsUntilTrigger
          (if w.modelEntry == "AUTOMATION_POWER" || w.modelEntry == "CACOPHONY_POWER" then
             w.drawsUntilTrigger else none))
    |> (·.setOptNat InternalKey.playsUntilTrigger
          (if w.modelEntry == "PANACHE_POWER" || w.modelEntry == "WITHERING_PRESENCE_POWER" then
             w.playsUntilTrigger else none))
  let d ← w.stolenStats.foldlM (fun data (cid, value, scale) => do
    if (data.get? (toString cid)).isSome || value ≤ 0 || scale > 28 then
      throw s!"invalid stolen stat for creature {cid}"
    return data.set (toString cid) (.dec (Dec.ofScaled value scale))) d
  .ok { instanceId := w.instanceId
      , modelId := ModelId.mkPower w.modelEntry
      , ownerId := ownerId
      , applierId := w.applierId
      , targetId := w.targetId
      , instanceType := (nonSingletonPowers.find? (·.id == w.modelEntry)).elim .none (·.instanceType)
      , powerType := pt
      , stackType := st
      , allowNegative := w.allowNegative
      , amount := w.amount
      , ownerIsSecondaryEnemy := w.modelEntry == "MINION_POWER"
      , internalData := d }

private def decodeLocalCost (w : WireLocalCost) : Except String LocalCostModifier := do
  let kind ← match w.type with
    | "none" => pure LocalCostType.none
    | "absolute" => pure .absolute
    | "relative" => pure .relative
    | tag => throw s!"Unknown local cost type: {tag}"
  pure ⟨w.amount, kind, ⟨w.endOfTurn, w.whenPlayed⟩, w.reduceOnly⟩

def decodeCard (w : WireCard) : Except String CardInstance := do
  let ct ← decodeCardType w.cardType
  let rar ← decodeCardRarity w.rarity
  let tt ← decodeTargetType w.targetType
  let kws ← decodeCardNames cardKeywordNames "keyword" w.keywords
  let tags ← decodeCardNames cardTagNames "tag" w.tags
  let modifiers ← w.energyCostModifiers.mapM decodeLocalCost
  if let some e := w.enchantment then
    unless isModeledWireEnchantment e.modelEntry do throw s!"unsupported enchantment: {e.modelEntry}"
    if e.modelEntry == "GOOPY" && !w.deckVersionKnown && w.deckVersionId.isNone then
      throw s!"missing deckVersionId for Goopy card {w.instanceId}"
  let unknownPointQuest ← w.unknownPointQuest.mapM fun q => do
    return UnknownPointQuest.mk q.visits q.reward (← q.finalBlacklist.mapM decodeRoomType)
  .ok { instanceId := w.instanceId
      , modelId := ModelId.mkCard w.modelEntry
      , ownerId := w.ownerId
      , deckVersionId := w.deckVersionId
      , cardType := ct
      , rarity := rar
      , targetType := tt
      , keywords := kws
      , singleTurnSly := w.singleTurnSly
      , tags := tags
      , energyCost := { CardEnergyCost.mkCanonical w.baseCost w.costsX with
          canonical := w.canonicalCost.getD (if w.costsX then 0 else w.baseCost)
          localModifiers := modifiers }
      , baseStarCost := w.starCost
      , temporaryStarCosts := w.temporaryStarCosts.map (fun m => ⟨m.cost, m.endOfTurn, m.whenPlayed⟩)
      , hasStarCostX := w.starCostX
      , upgradeLevel := w.upgradeLevel
      , baseReplayCount := w.baseReplayCount
      , extraReplayThisTurn := w.extraReplayThisTurn
      , enchantment := w.enchantment.map fun e =>
          { modelId := ModelId.mkEnchantment e.modelEntry, amount := e.amount, momentumDamage := e.momentumDamage
            disabled := e.disabled }
      , baseDamage := Dec.ofInt w.baseDamage
      , baseBlock := Dec.ofInt w.baseBlock
      , unknownPointQuest
      , internalData := InternalData.empty.setOptNat InternalKey.florescenceExhausted w.florescenceExhausted
          |> (·.setNatNonZero InternalKey.questRoomsEntered (w.unknownPointQuest.elim 0 (·.roomsEntered)))
      , gainsBlock := w.gainsBlock }

def decodeRelic (w : WireRelic) : Except String RelicInstance := do
  let rar ← decodeRelicRarity w.rarity
  let d := InternalData.empty
    |> (·.setNatNonZero InternalKey.waxCombats w.waxCombats)
    |> (·.setNatNonZero InternalKey.jossPaperEtherealCount
          (if w.modelEntry == "JOSS_PAPER" then w.jossPaperEtherealCount else 0))
    |> (·.setNatNonZero InternalKey.pocketwatchPlayedLastTurn
          (if w.modelEntry == "POCKETWATCH" then w.pocketwatchPlayedLastTurn else 0))
    |> (·.setNatNonZero InternalKey.treasureRoomsEntered
          (if w.modelEntry == "SILVER_CRUCIBLE" then w.treasureRoomsEntered else 0))
    |> (·.setOptNat InternalKey.attackToDoubleCardId
          (if w.modelEntry == "PEN_NIB" then w.attackToDoubleCardId else none))
  .ok { modelId := ModelId.mkRelic w.modelEntry
      , rarity := rar
      , isMelted := w.isMelted
      , isWax := w.isWax
      , storedCards := ← w.storedCards.mapM decodeCard
      , counter := w.counter
      , internalData := d }

def decodePotion (w : WirePotion) : Option PotionInstance :=
  w.modelEntry.map fun ent => { modelId := ModelId.mkPotion ent }

def decodeCreature (w : WireCreature) : Except String Creature := do
  let sd ← decodeCombatSide w.side
  let pows ← w.powers.mapM (decodePower w.id)
  let mid : ModelId := { category := w.modelCategory, entry := w.modelEntry }
  if (w.monsterNextMoveId == some "STUNNED") != w.monsterStunFollowUp.isSome ||
      (w.monsterMoveId == some "STUNNED" && w.monsterNextMoveId.isNone) ||
      (w.monsterMoveId.isNone && w.monsterNextMoveId.isSome) then
    throw "incomplete monster forced-move state"
  if mid == ModelId.mkMonster "AEONGLASS" && (w.monsterMoveId.isNone || w.monsterEscalation.isNone) then
    throw "missing Aeonglass move or escalation state"
  let monsterOpt : Option MonsterInfo :=
    w.monsterMoveId.map fun mv =>
      { modelId := mid, currentMoveId := mv, stateLog := w.monsterStateLog
        nextMoveId := w.monsterNextMoveId.getD "", stunFollowUp := w.monsterStunFollowUp
        stunMoveId := w.monsterStunMoveId
        lastSpawned := w.monsterLastSpawned
        movesPerformed := w.monsterMovesPerformed
        slotName := w.monsterSlotName
        intendsToAttack := w.monsterIntendsToAttack
        spawnedThisTurn := w.monsterSpawnedThisTurn
        shouldDisappearFromDoom := w.monsterShouldDisappearFromDoom
        escalation := w.monsterEscalation.getD 0 }
  .ok { id := w.id
      , modelId := mid
      , side := sd
      , playerId := w.playerId
      , petOwnerId := w.petOwnerId
      , currentHp := w.currentHp
      , maxHp := w.maxHp
      , block := w.block
      , powers := pows
      , isHittableFlag := w.petOwnerId.isNone || w.currentHp > 0
      , monster := monsterOpt }

private def decodeArrowSlot (w : WireArrowSlot) : Except String ArrowSlot := do
  let status ← match w.status with
    | "retrieved" => .ok ArrowStatus.retrieved
    | "away" => .ok .away
    | "destroyed" => .ok .destroyed
    | _ => .error s!"unknown arrow status: {w.status}"
  return { status, destroyAfterImpaled := w.destroyAfterImpaled }

def decodeRng (w : WireRng) : Except String Rng :=
  if w.s0 == "" && w.s1 == "" && w.s2 == "" && w.s3 == "" then
    match w.seed with
    | some sdStr => do
        let sd ← parseUInt64Str sdStr
        .ok { (Rng.ofSeed sd) with counter := w.counter }
    | none => .error "WireRng missing s0..s3 and seed"
  else do
    let s0 ← parseUInt64Str w.s0
    let s1 ← parseUInt64Str w.s1
    let s2 ← parseUInt64Str w.s2
    let s3 ← parseUInt64Str w.s3
    .ok { counter := w.counter, state := { s0 := s0, s1 := s1, s2 := s2, s3 := s3 } }

def decodePlayer (w : WirePlayer) : Except String Player := do
  let hd ← w.hand.mapM decodeCard
  let dr ← w.draw.mapM decodeCard
  let ds ← w.discard.mapM decodeCard
  let ex ← w.exhaust.mapM decodeCard
  let deck ← w.deck.mapM decodeCard
  let arrows ← w.arrows.mapM decodeArrowSlot
  let rels ← w.relics.mapM decodeRelic
  let pots := w.potions.map decodePotion
  let nonCombatGenerationRng ← w.nonCombatGenerationRng.mapM decodeRng
  -- Legacy v1 starts with an empty queue; the native character still supplies its base capacity.
  let baseOrbSlots := if w.characterEntry == "DEFECT" then 3 else 0
  .ok { playerId := w.playerId
      , creatureId := w.creatureId
      , characterId := ModelId.mkCharacter w.characterEntry
      , deck
      , relics := rels
      , potions := pots
      , baseOrbSlots
      , unlockedEpochIds := w.unlockedEpochIds
      , nonCombatGenerationRng
      , combatState := some
          { turnNumber := w.turnNumber
          , energy := w.energy
          , baseMaxEnergy := w.baseMaxEnergy
          , stars := w.stars
          , arrows := arrows
          , orbQueue := { capacity := baseOrbSlots }
          , piles := { hand := hd, draw := dr, discard := ds, exhaust := ex } } }

/-- A combat card can link to a teammate's original deck card after being transferred. -/
def validateCombatDeckVersions (players : List Player) : Except String Unit := do
  let mut deck : Std.HashMap Nat CardInstance := {}
  for p in players do
    for c in p.deck do
      if c.ownerId != p.playerId || c.deckVersionId.isSome || deck.contains c.instanceId then
        throw s!"invalid deck card {c.instanceId}"
      deck := deck.insert c.instanceId c
  for p in players do
    if let some pcs := p.combatState then
      for c in pcs.piles.allCards do
        if let some id := c.deckVersionId then
          let invalid := s!"invalid deckVersionId for card {c.instanceId}"
          let some original := deck[id]? | throw invalid
          unless original.modelId == c.modelId do throw invalid
          let goopy := ModelId.mkEnchantment "GOOPY"
          if c.enchantment.any (·.modelId == goopy) && !original.enchantment.any (·.modelId == goopy) then
            throw invalid

def decodeCombatSnapshot (w : WireCombatSnapshot) (fallbackAsc : Nat := 0) : Except String CombatState := do
  let sd ← decodeCombatSide w.currentSide
  if w.historyStartsAtCombatStart && (w.roundNumber != 1 || sd != .player) then
    throw "combat history baseline is not at the start of combat"
  let rng ← decodeRng w.rng
  let al ← w.allies.mapM decodeCreature
  let en ← w.enemies.mapM decodeCreature
  for c in en do
    for p in c.powers do
      if p.modelId == ModelId.mkPower "SANDPIT_POWER" &&
          !p.targetId.any (fun id => al.any (fun target => target.id == id && target.isPlayer)) then
        throw s!"unknown Sandpit player target for power {p.instanceId}"
      if p.modelId == ModelId.mkPower "WITHERING_PRESENCE_POWER" &&
          !p.targetId.any (fun id => al.any (·.id == id)) then
        throw s!"unknown Withering Presence target for power {p.instanceId}"
  let pl ← w.players.mapM fun wire => do
    let p ← decodePlayer wire
    let needsCounter := fun (r : RelicInstance) =>
      !r.isMelted && r.counter < 0 &&
        (r.modelId == ModelId.mkRelic "DEMON_TONGUE" || r.modelId == ModelId.mkRelic "BEATING_REMNANT")
    if !p.relics.any needsCounter then return p
    let relics ← p.relics.mapM fun r =>
      if !needsCounter r then pure r
      else if w.historyStartsAtCombatStart then pure { r with counter := 0 }
      else throw s!"missing {r.modelId.entry} counter for player {p.playerId}"
    return { p with relics }
  validateCombatDeckVersions pl
  let monsterAiRng ← w.monsterAiRng.mapM decodeRng
  let shuffleRng ← w.shuffleRng.mapM decodeRng
  let combatEnergyCostsRng ← w.combatEnergyCostsRng.mapM decodeRng
  let combatCardSelectionRng ← w.combatCardSelectionRng.mapM decodeRng
  let combatOrbsRng ← w.combatOrbsRng.mapM decodeRng
  let combatCardGenerationRng ← w.combatCardGenerationRng.mapM decodeRng
  let combatPotionGenerationRng ← w.combatPotionGenerationRng.mapM decodeRng
  let nicheRng ← w.nicheRng.mapM decodeRng
  if combatEnergyCostsRng.isNone &&
      ((al ++ en).any (·.hasPower (ModelId.mkPower "CONFUSED_POWER")) ||
       pl.any (fun p => p.potions.any (·.any (fun pot => pot.modelId == ModelId.mkPotion "SNECKO_OIL")))) then
    throw "missing combat energy cost RNG"
  for c in al do
    match c.petOwnerId with
    | none =>
        if c.modelId == ModelId.mkMonster "OSTY" then throw s!"missing petOwnerId for Osty {c.id}"
    | some owner =>
        unless c.side == .player && c.playerId.isNone && pl.any (·.playerId == owner) do
          throw s!"invalid petOwnerId for creature {c.id}"
  for c in en do
    if c.petOwnerId.isSome then throw s!"invalid petOwnerId for creature {c.id}"
  let mut seen := (al ++ en).map Creature.id
  for c in w.escapedCreatures do
    if c.currentHp == 0 || !c.powers.isEmpty || seen.contains c.id then
      throw s!"invalid escaped creature {c.id}"
    seen := c.id :: seen
  let escaped ← w.escapedCreatures.mapM decodeCreature
  let mut bound : List (CreatureId × Nat) := []
  for target in al ++ en do
    let mut attachedBy : List CreatureId := []
    for p in target.powers do
      if let some impaled := ImpaledArrows.fromData p.internalData then
        let invalid := s!"invalid Impaled state for power {p.instanceId}"
        let some applier := p.applierId | throw invalid
        if attachedBy.contains applier then throw invalid
        attachedBy := applier :: attachedBy
        unless al.any (fun c => c.id == applier && c.playerId.isSome &&
            pl.any (fun p => c.playerId == some p.playerId && p.creatureId == applier)) do throw invalid
        let some pcs := (pl.find? (·.creatureId == applier)).bind (·.combatState) | throw invalid
        for slot in impaled.slots do
          if bound.contains (applier, slot) || !pcs.arrows[slot]?.any (·.status == .away) then throw invalid
          bound := (applier, slot) :: bound
  let pl := pl.map fun p =>
    let petIds := al.filterMap fun c => if c.petOwnerId == some p.playerId then some c.id else none
    { p with combatState := p.combatState.map fun pcs => { pcs with petIds } }
  .ok { combatId := w.combatId
      , roundNumber := w.roundNumber
      , currentSide := sd
      , isInProgress := w.isInProgress
      , isEnding := w.isEnding
      , nextInstanceId := w.nextInstanceId
      , ascensionLevel := w.ascensionLevel.getD fallbackAsc
      , isDread := w.isDread
      , historyComplete := w.historyStartsAtCombatStart
      , historyLoadedDuringTurns := if w.historyStartsAtCombatStart then [] else
          pl.filterMap (fun p => p.combatState.map fun pcs => (p.playerId, pcs.turnNumber))
      , rng := rng
      , monsterAiRng, shuffleRng
      , combatEnergyCostsRng
      , combatCardSelectionRng
      , combatOrbsRng
      , combatCardGenerationRng
      , combatPotionGenerationRng
      , nicheRng
      , allies := al
      , enemies := en
      , returnedGold := w.returnedGold, isBlitz := w.isBlitz
      , escapedCreatures := escaped.map fun c => { c with isHittableFlag := false }
      , players := pl }

def decodeRunSnapshot (w : WireRunSnapshot) : Except String RunState := do
  let rs ← parseUInt64Str w.runSeed
  let rm ← decodeRoomType w.currentRoom
  .ok { runSeed := rs
      , currentActIndex := w.currentActIndex
      , ascensionLevel := w.ascensionLevel
      , gold := w.gold
      , totalFloors := w.totalFloors
      , currentRoom := rm
      , rngSet := RunRngSet.ofSeed rs }

def decodeTimelineState (w : WireInitialState) : Except String TimelineState := do
  let rs ← decodeRunSnapshot w.run
  let cmb ← match w.combat with
    | none => .ok none
    | some wc => (decodeCombatSnapshot wc rs.ascensionLevel).map some
  let baseQs := ActionQueueSet.init w.playerIds w.nextActionId w.nextHookId
  let qs0 := if w.isInCombat then baseQs.combatStarted else baseQs
  let qs := { qs0 with canceledCount := w.canceledCount }
  let ctrs : SyncCounters :=
    { nextActionId := w.nextActionId
    , nextHookId := w.nextHookId
    , nextChecksumId := w.nextChecksumId }
  .ok { runState := rs
      , combat := cmb
      , queueSet := qs
      , choiceSync := PlayerChoiceSynchronizer.init w.playerIds
      , counters := ctrs }

def decodeArchiveBundle (env : EffectEnv) (bundle : WireTraceBundle) :
    Except String TimelineArchive :=
  if bundle.schemaVersion != traceSchemaVersion then
    .error s!"Unsupported trace schemaVersion={bundle.schemaVersion} (expected {traceSchemaVersion})"
  else do
    let initSt ← decodeTimelineState bundle.initialState
    let evs ← bundle.events.mapM decodeTimelineEvent
    .ok (buildArchive env initSt evs bundle.keyframeStride bundle.viewerPlayerId)

def parseTraceJson (raw : String) : Except String WireTraceBundle := do
  let j ← Json.parse raw
  fromJson? j

end Sts2Model.Replay
