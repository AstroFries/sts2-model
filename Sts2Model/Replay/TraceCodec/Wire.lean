/-
  Wire schema definitions (`WireTraceBundle`, enum codecs, JSON field helpers)
  for External Trace JSON Wire Protocol (`schemaVersion = 1`).
-/
import Lean.Data.Json
import Sts2Model.Replay.Timeline

namespace Sts2Model.Replay

open Lean
open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Multiplayer
open Sts2Model.Combat

def traceSchemaVersion : Nat := 1

-- ============================================================================
-- Forgiving JSON Helpers & 64-bit Decimal-String Serialization
-- ============================================================================

def getFieldReq [FromJson α] (j : Json) (k : String) : Except String α := do
  let v ← j.getObjVal? k
  fromJson? v

def getFieldOpt [FromJson α] (j : Json) (k : String) : Except String (Option α) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v => (fromJson? v).map some

def getFieldD [FromJson α] (j : Json) (k : String) (defaultVal : α) : Except String α :=
  match j.getObjVal? k with
  | .error _ => .ok defaultVal
  | .ok .null => .ok defaultVal
  | .ok v => fromJson? v

@[inline] def uInt64ToStr (u : UInt64) : String :=
  toString u.toNat

def parseUInt64Str (s : String) : Except String UInt64 :=
  match s.toNat? with
  | some n => .ok (UInt64.ofNat n)
  | none   => .error s!"Invalid UInt64 decimal string: {s}"

-- ============================================================================
-- Lossless Bidirectional Enum Codecs
-- ============================================================================

def encodeCombatSide : CombatSide → String
  | .none   => "none"
  | .player => "player"
  | .enemy  => "enemy"

def decodeCombatSide : String → Except String CombatSide
  | "none"   => .ok .none
  | "player" => .ok .player
  | "enemy"  => .ok .enemy
  | s        => .error s!"Unknown CombatSide: {s}"

def encodeCardType : CardType → String
  | .none   => "none"
  | .attack => "attack"
  | .skill  => "skill"
  | .power  => "power"
  | .status => "status"
  | .curse  => "curse"
  | .quest  => "quest"

def decodeCardType : String → Except String CardType
  | "none"   => .ok .none
  | "attack" => .ok .attack
  | "skill"  => .ok .skill
  | "power"  => .ok .power
  | "status" => .ok .status
  | "curse"  => .ok .curse
  | "quest"  => .ok .quest
  | s        => .error s!"Unknown CardType: {s}"

def encodeCardRarity : CardRarity → String
  | .none     => "none"
  | .basic    => "basic"
  | .common   => "common"
  | .uncommon => "uncommon"
  | .rare     => "rare"
  | .ancient  => "ancient"
  | .event    => "event"
  | .token    => "token"
  | .status   => "status"
  | .curse    => "curse"
  | .quest    => "quest"

def decodeCardRarity : String → Except String CardRarity
  | "none"     => .ok .none
  | "basic"    => .ok .basic
  | "common"   => .ok .common
  | "uncommon" => .ok .uncommon
  | "rare"     => .ok .rare
  | "ancient"  => .ok .ancient
  | "event"    => .ok .event
  | "token"    => .ok .token
  | "status"   => .ok .status
  | "curse"    => .ok .curse
  | "quest"    => .ok .quest
  | s          => .error s!"Unknown CardRarity: {s}"

def encodeTargetType : TargetType → String
  | .none               => "none"
  | .self               => "self"
  | .anyEnemy           => "anyEnemy"
  | .allEnemies         => "allEnemies"
  | .randomEnemy        => "randomEnemy"
  | .anyPlayer          => "anyPlayer"
  | .anyAlly            => "anyAlly"
  | .allAllies          => "allAllies"
  | .targetedNoCreature => "targetedNoCreature"
  | .osty               => "osty"

def decodeTargetType : String → Except String TargetType
  | "none"               => .ok .none
  | "self"               => .ok .self
  | "anyEnemy"           => .ok .anyEnemy
  | "allEnemies"         => .ok .allEnemies
  | "randomEnemy"        => .ok .randomEnemy
  | "anyPlayer"          => .ok .anyPlayer
  | "anyAlly"            => .ok .anyAlly
  | "allAllies"          => .ok .allAllies
  | "targetedNoCreature" => .ok .targetedNoCreature
  | "osty"               => .ok .osty
  | s                    => .error s!"Unknown TargetType: {s}"

def encodePowerType : PowerType → String
  | .none   => "none"
  | .buff   => "buff"
  | .debuff => "debuff"

def decodePowerType : String → Except String PowerType
  | "none"   => .ok .none
  | "buff"   => .ok .buff
  | "debuff" => .ok .debuff
  | s        => .error s!"Unknown PowerType: {s}"

def encodePowerStackType : PowerStackType → String
  | .none    => "none"
  | .counter => "counter"
  | .single  => "single"

def decodePowerStackType : String → Except String PowerStackType
  | "none"    => .ok .none
  | "counter" => .ok .counter
  | "single"  => .ok .single
  | s         => .error s!"Unknown PowerStackType: {s}"

def encodeRelicRarity : RelicRarity → String
  | .none     => "none"
  | .starter  => "starter"
  | .common   => "common"
  | .uncommon => "uncommon"
  | .rare     => "rare"
  | .shop     => "shop"
  | .event    => "event"
  | .ancient  => "ancient"

def decodeRelicRarity : String → Except String RelicRarity
  | "none"     => .ok .none
  | "starter"  => .ok .starter
  | "common"   => .ok .common
  | "uncommon" => .ok .uncommon
  | "rare"     => .ok .rare
  | "shop"     => .ok .shop
  | "event"    => .ok .event
  | "ancient"  => .ok .ancient
  | s          => .error s!"Unknown RelicRarity: {s}"

def encodeRoomType : RoomType → String
  | .unassigned => "unassigned"
  | .monster    => "monster"
  | .elite      => "elite"
  | .boss       => "boss"
  | .treasure   => "treasure"
  | .shop       => "shop"
  | .event      => "event"
  | .restSite   => "restSite"
  | .map        => "map"

def decodeRoomType : String → Except String RoomType
  | "unassigned" => .ok .unassigned
  | "monster"    => .ok .monster
  | "elite"      => .ok .elite
  | "boss"       => .ok .boss
  | "treasure"   => .ok .treasure
  | "shop"       => .ok .shop
  | "event"      => .ok .event
  | "restSite"   => .ok .restSite
  | "map"        => .ok .map
  | s            => .error s!"Unknown RoomType: {s}"

def encodeMapPointType : MapPointType → String
  | .unassigned => "unassigned"
  | .unknown    => "unknown"
  | .shop       => "shop"
  | .treasure   => "treasure"
  | .restSite   => "restSite"
  | .monster    => "monster"
  | .elite      => "elite"
  | .boss       => "boss"
  | .ancient    => "ancient"

def decodeMapPointType : String → Except String MapPointType
  | "unassigned" => .ok .unassigned
  | "unknown"    => .ok .unknown
  | "shop"       => .ok .shop
  | "treasure"   => .ok .treasure
  | "restSite"   => .ok .restSite
  | "monster"    => .ok .monster
  | "elite"      => .ok .elite
  | "boss"       => .ok .boss
  | "ancient"    => .ok .ancient
  | s            => .error s!"Unknown MapPointType: {s}"

def encodeCombatReplayEventType : CombatReplayEventType → String
  | .none         => "none"
  | .gameAction   => "gameAction"
  | .hookAction   => "hookAction"
  | .resumeAction => "resumeAction"
  | .playerChoice => "playerChoice"

def decodeCombatReplayEventType : String → Except String CombatReplayEventType
  | "none"         => .ok .none
  | "gameAction"   => .ok .gameAction
  | "hookAction"   => .ok .hookAction
  | "resumeAction" => .ok .resumeAction
  | "playerChoice" => .ok .playerChoice
  | s              => .error s!"Unknown CombatReplayEventType: {s}"

-- ============================================================================
-- Wire Data Transfer Objects (camelCase JSON matching C# System.Text.Json)
-- ============================================================================

structure WireModelId where
  category : String
  entry    : String
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireModelId where
  toJson m := Json.mkObj [("category", toJson m.category), ("entry", toJson m.entry)]

instance : FromJson WireModelId where
  fromJson? j := do
    let cat ← getFieldReq j "category"
    let ent ← getFieldReq j "entry"
    .ok { category := cat, entry := ent }

private instance : ToJson ImpaledArrows where
  toJson a := Json.mkObj [("slots", toJson a.slots), ("hitCounter", toJson a.hitCounter)]

private instance : FromJson ImpaledArrows where
  fromJson? j := do
    let slots ← getFieldReq j "slots"
    let hitCounter ← getFieldReq j "hitCounter"
    return ⟨slots, hitCounter⟩

structure WirePower where
  instanceId    : Nat := 0
  modelEntry    : String
  applierId     : Option Nat := none
  targetId      : Option Nat := none
  powerType     : String := "buff"
  stackType     : String := "counter"
  allowNegative : Bool := false
  amount        : Int := 0
  impaled       : Option ImpaledArrows := none
  yahTriggered  : Bool := false
  skittishTriggered : Bool := false
  lullabyTriggered : Bool := false
  darkEmbraceEtherealCount : Nat := 0
  drawsUntilTrigger : Option Nat := none
  stolenGold : Option Nat := none
  stolenStats : List (Nat × Int × Nat) := []
  damageReceivedThisTurn : Option Nat := none
  playsUntilTrigger : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WirePower where
  toJson p := Json.mkObj (
    [ ("instanceId", toJson p.instanceId)
    , ("modelEntry", toJson p.modelEntry)
    , ("powerType", toJson p.powerType)
    , ("stackType", toJson p.stackType)
    , ("allowNegative", toJson p.allowNegative)
    , ("amount", toJson p.amount) ] ++
    (p.applierId.elim [] fun applier => [("applierId", toJson applier)]) ++
    (p.targetId.elim [] fun target => [("targetId", toJson target)]) ++
    (p.impaled.elim [] fun arrows => [("impaled", toJson arrows)]) ++
    (if p.yahTriggered then [("yahTriggered", toJson true)] else []) ++
    (if p.skittishTriggered then [("skittishTriggered", toJson true)] else []) ++
    (if p.lullabyTriggered then [("lullabyTriggered", toJson true)] else []) ++
    (if p.darkEmbraceEtherealCount != 0 then [("darkEmbraceEtherealCount", toJson p.darkEmbraceEtherealCount)] else []) ++
    (p.drawsUntilTrigger.elim [] fun left => [("drawsUntilTrigger", toJson left)]) ++
    (p.stolenGold.elim [] fun n => [("stolenGold", toJson n)]) ++
    (if p.stolenStats.isEmpty then [] else [("stolenStats", toJson p.stolenStats)]) ++
    (p.damageReceivedThisTurn.elim [] fun n => [("damageReceivedThisTurn", toJson n)]) ++
    (p.playsUntilTrigger.elim [] fun left => [("playsUntilTrigger", toJson left)]))

instance : FromJson WirePower where
  fromJson? j := do
    let iid ← getFieldD j "instanceId" 0
    let ent ← getFieldReq j "modelEntry"
    let applier ← getFieldOpt j "applierId"
    let target ← getFieldOpt j "targetId"
    let pt ← getFieldD j "powerType" "buff"
    let st ← getFieldD j "stackType" "counter"
    let an ← getFieldD j "allowNegative" false
    let amt ← getFieldD j "amount" 0
    let impaled ← match getFieldOpt j "impaled" with
      | .ok state => pure state
      | .error err => if ent == "IMPALED_POWER" then throw s!"invalid Impaled state for power {iid}" else throw err
    let yah ← getFieldD j "yahTriggered" false
    let skittishTriggered ← getFieldD j "skittishTriggered" false
    let lullabyTriggered ← getFieldD j "lullabyTriggered" false
    let darkEmbraceEtherealCount ← getFieldD j "darkEmbraceEtherealCount" 0
    let drawsUntilTrigger ← getFieldOpt j "drawsUntilTrigger"
    let stolenGold ← getFieldOpt j "stolenGold"
    let stolenStats ← getFieldD j "stolenStats" []
    let damageReceivedThisTurn ← getFieldOpt j "damageReceivedThisTurn"
    let playsUntilTrigger ← getFieldOpt j "playsUntilTrigger"
    .ok { instanceId := iid, modelEntry := ent, applierId := applier, targetId := target, powerType := pt, stackType := st,
          allowNegative := an, amount := amt, impaled, yahTriggered := yah, skittishTriggered, lullabyTriggered,
          darkEmbraceEtherealCount, drawsUntilTrigger, playsUntilTrigger, stolenGold, stolenStats, damageReceivedThisTurn }

def cardKeywordNames : List (String × CardKeyword) :=
  [ ("none", .none), ("exhaust", .exhaust), ("ethereal", .ethereal), ("innate", .innate)
  , ("unplayable", .unplayable), ("retain", .retain), ("sly", .sly), ("eternal", .eternal) ]

def cardTagNames : List (String × CardTag) :=
  [ ("none", .none), ("strike", .strike), ("defend", .defend), ("minion", .minion)
  , ("ostyAttack", .ostyAttack), ("shiv", .shiv), ("wah", .wah), ("cho", .cho), ("ki", .ki), ("shoot", .shoot) ]

def decodeCardNames (names : List (String × α))
    (kind : String) (values : List String) : Except String (List α) :=
  values.mapM fun name =>
    match names.lookup name with
    | some value => .ok value
    | none => .error s!"unknown card {kind}: {name}"

structure WireLocalCost where
  amount : Int
  «type» : String := "none"
  endOfTurn : Bool := false
  whenPlayed : Bool := false
  reduceOnly : Bool := false
  deriving Repr, DecidableEq, Inhabited, ToJson

instance : FromJson WireLocalCost where
  fromJson? j := do
    let amount ← getFieldReq j "amount"
    let kind ← getFieldD j "type" "none"
    let endOfTurn ← getFieldD j "endOfTurn" false
    let whenPlayed ← getFieldD j "whenPlayed" false
    let reduceOnly ← getFieldD j "reduceOnly" false
    pure ⟨amount, kind, endOfTurn, whenPlayed, reduceOnly⟩

structure WireStarCost where
  cost : Nat
  endOfTurn : Bool := false
  whenPlayed : Bool := false
  deriving Repr, DecidableEq, Inhabited, ToJson

instance : FromJson WireStarCost where
  fromJson? j := do
    let cost ← getFieldReq j "cost"
    let endOfTurn ← getFieldD j "endOfTurn" false
    let whenPlayed ← getFieldD j "whenPlayed" false
    pure ⟨cost, endOfTurn, whenPlayed⟩

/-- Behavior-bearing enchantment state supported by the v1 snapshot. -/
structure WireEnchantment where
  modelEntry : String
  amount : Int := 0
  momentumDamage : Int := 0
  disabled : Bool := false
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireEnchantment where
  toJson e := Json.mkObj ([("modelEntry", toJson e.modelEntry)] ++
    (if e.amount != 0 then [("amount", toJson e.amount)] else []) ++
    (if e.momentumDamage != 0 then [("momentumDamage", toJson e.momentumDamage)] else []) ++
    (if e.disabled then [("disabled", toJson true)] else []))

instance : FromJson WireEnchantment where
  fromJson? j := do
    let modelEntry ← getFieldReq j "modelEntry"
    let amount ← getFieldD j "amount" 0
    let momentumDamage ← getFieldD j "momentumDamage" 0
    let disabled ← getFieldD j "disabled" false
    return { modelEntry, amount, momentumDamage, disabled }

def isReplayEnchantment (entry : String) : Bool :=
  entry == "GLAM" || entry == "SPIRAL"

def isModeledWireEnchantment (entry : String) : Bool :=
  isReplayEnchantment entry ||
    entry == "SLUMBERING_ESSENCE" || entry == "ADROIT" || entry == "SHARP" || entry == "NIMBLE" || entry == "INSTINCT"
    || entry == "CORRUPTED" || entry == "MOMENTUM" || entry == "VIGOROUS"
    || entry == "SWIFT" || entry == "SOWN" || entry == "GOOPY" || entry == "SLITHER" || entry == "STEADY"
    || entry == "PERFECT_FIT" || entry == "SOULS_POWER"

structure WireUnknownPointQuest where
  visits : Nat
  reward : String
  finalBlacklist : List String
  roomsEntered : Nat
  deriving Repr, DecidableEq, Inhabited, FromJson, ToJson

structure WireCard where
  instanceId   : Nat
  modelEntry   : String
  ownerId      : Nat := 1
  deckVersionId : Option Nat := none
  deckVersionKnown : Bool := false
  cardType     : String := "attack"
  rarity       : String := "common"
  targetType   : String := "anyEnemy"
  baseCost     : Int := 1
  costsX       : Bool := false
  canonicalCost : Option Int := none
  energyCostModifiers : List WireLocalCost := []
  temporaryStarCosts : List WireStarCost := []
  starCost     : Int := 0
  starCostX    : Bool := false
  upgradeLevel : Nat := 0
  baseReplayCount : Int := 0
  extraReplayThisTurn : Int := 0
  enchantment : Option WireEnchantment := none
  baseDamage   : Int := 0
  baseBlock    : Int := 0
  unknownPointQuest : Option WireUnknownPointQuest := none
  florescenceExhausted : Option Nat := none
  gainsBlock   : Bool := false
  singleTurnSly : Bool := false
  keywords     : List String := []
  tags         : List String := []
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireCard where
  toJson c := Json.mkObj (
    [ ("instanceId", toJson c.instanceId)
    , ("modelEntry", toJson c.modelEntry)
    , ("ownerId", toJson c.ownerId)
    , ("cardType", toJson c.cardType)
    , ("rarity", toJson c.rarity)
    , ("targetType", toJson c.targetType)
    , ("baseCost", toJson c.baseCost)
    , ("costsX", toJson c.costsX)
    , ("starCost", toJson c.starCost)
    , ("upgradeLevel", toJson c.upgradeLevel)
    , ("baseDamage", toJson c.baseDamage)
    , ("baseBlock", toJson c.baseBlock)
    , ("gainsBlock", toJson c.gainsBlock) ] ++
    (c.unknownPointQuest.toList.map fun quest => ("unknownPointQuest", toJson quest)) ++
    (c.florescenceExhausted.toList.map fun count => ("florescenceExhausted", toJson count)) ++
    (if c.deckVersionKnown || c.deckVersionId.isSome then [("deckVersionId", toJson c.deckVersionId)] else []) ++
    (c.canonicalCost.toList.map fun cost => ("canonicalCost", toJson cost)) ++
    (if c.energyCostModifiers.isEmpty then [] else [("energyCostModifiers", toJson c.energyCostModifiers)]) ++
    (if c.temporaryStarCosts.isEmpty then [] else [("temporaryStarCosts", toJson c.temporaryStarCosts)]) ++
    (if c.starCostX then [("starCostX", toJson true)] else []) ++
    (if c.singleTurnSly then [("singleTurnSly", toJson true)] else []) ++
    (if c.baseReplayCount != 0 then [("baseReplayCount", toJson c.baseReplayCount)] else []) ++
    (if c.extraReplayThisTurn != 0 then [("extraReplayThisTurn", toJson c.extraReplayThisTurn)] else []) ++
    (c.enchantment.toList.map fun e =>
      (if isReplayEnchantment e.modelEntry then "replayEnchantment" else "enchantment", toJson e)) ++
    (if c.keywords.isEmpty then [] else [("keywords", toJson c.keywords)]) ++
    (if c.tags.isEmpty then [] else [("tags", toJson c.tags)]))

instance : FromJson WireCard where
  fromJson? j := do
    let iid ← getFieldReq j "instanceId"
    let ent ← getFieldReq j "modelEntry"
    let oid ← getFieldD j "ownerId" 1
    let deckVersionId ← getFieldOpt j "deckVersionId"
    let deckVersionKnown := (j.getObjVal? "deckVersionId").isOk
    let ct ← getFieldD j "cardType" "attack"
    let rar ← getFieldD j "rarity" "common"
    let tt ← getFieldD j "targetType" "anyEnemy"
    let bc ← getFieldD j "baseCost" 1
    let cx ← getFieldD j "costsX" false
    let canonical ← getFieldOpt j "canonicalCost"
    let energyModifiers ← getFieldD j "energyCostModifiers" []
    let starModifiers ← getFieldD j "temporaryStarCosts" []
    let sc ← getFieldD j "starCost" 0
    let sx ← getFieldD j "starCostX" false
    let upg ← getFieldD j "upgradeLevel" 0
    let bd ← getFieldD j "baseDamage" 0
    let bb ← getFieldD j "baseBlock" 0
    let unknownPointQuest ← getFieldOpt j "unknownPointQuest"
    let florescenceExhausted ← getFieldOpt j "florescenceExhausted"
    let gb ← getFieldD j "gainsBlock" false
    let singleTurnSly ← getFieldD j "singleTurnSly" false
    let baseReplayCount ← getFieldD j "baseReplayCount" 0
    let extraReplayThisTurn ← getFieldD j "extraReplayThisTurn" 0
    let general : Option WireEnchantment ← getFieldOpt j "enchantment"
    let legacy : Option WireEnchantment ← getFieldOpt j "replayEnchantment"
    if general.isSome && legacy.isSome then throw "card has both enchantment and replayEnchantment"
    if let some e := legacy then
      unless isReplayEnchantment e.modelEntry do throw s!"unsupported replay enchantment: {e.modelEntry}"
    let enchantment := general.orElse (fun _ => legacy)
    let kw ← getFieldD j "keywords" []
    let tags ← getFieldD j "tags" []
    .ok { instanceId := iid, modelEntry := ent, ownerId := oid, cardType := ct
        , deckVersionId, deckVersionKnown
        , rarity := rar, targetType := tt, baseCost := bc, costsX := cx
        , canonicalCost := canonical, energyCostModifiers := energyModifiers, temporaryStarCosts := starModifiers
        , starCost := sc, starCostX := sx, upgradeLevel := upg, baseDamage := bd, baseBlock := bb, gainsBlock := gb
        , baseReplayCount, extraReplayThisTurn, enchantment
        , unknownPointQuest, florescenceExhausted, singleTurnSly, keywords := kw, tags }

structure WireRelic where
  modelEntry : String
  rarity     : String := "common"
  isMelted   : Bool := false
  isWax      : Bool := false
  waxCombats : Nat := 0
  storedCards : List WireCard := []
  counter    : Int := -1
  jossPaperEtherealCount : Nat := 0
  pocketwatchPlayedLastTurn : Nat := 0
  attackToDoubleCardId : Option Nat := none
  treasureRoomsEntered : Nat := 0
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireRelic where
  toJson r := Json.mkObj (
    [("modelEntry", toJson r.modelEntry), ("rarity", toJson r.rarity)] ++
    (if r.isMelted then [("isMelted", toJson true)] else []) ++
    (if r.isWax then [("isWax", toJson true)] else []) ++
    (if r.waxCombats != 0 then [("waxCombats", toJson r.waxCombats)] else []) ++
    (if r.storedCards.isEmpty then [] else [("storedCards", toJson r.storedCards)]) ++
    (if r.counter != -1 then [("counter", toJson r.counter)] else []) ++
    (if r.jossPaperEtherealCount != 0 then [("jossPaperEtherealCount", toJson r.jossPaperEtherealCount)] else []) ++
    (if r.pocketwatchPlayedLastTurn != 0 then [("pocketwatchPlayedLastTurn", toJson r.pocketwatchPlayedLastTurn)] else []) ++
    (if r.treasureRoomsEntered != 0 then [("treasureRoomsEntered", toJson r.treasureRoomsEntered)] else []) ++
    (r.attackToDoubleCardId.elim [] fun id => [("attackToDoubleCardId", toJson id)]))

instance : FromJson WireRelic where
  fromJson? j := do
    let ent ← getFieldReq j "modelEntry"
    let rar ← getFieldD j "rarity" "common"
    let melted ← getFieldD j "isMelted" false
    let isWax ← getFieldD j "isWax" false
    let waxCombats ← getFieldD j "waxCombats" 0
    let storedCards ← getFieldD j "storedCards" []
    let counter ← getFieldD j "counter" (-1 : Int)
    let jossPaperEtherealCount ← getFieldD j "jossPaperEtherealCount" 0
    let pocketwatchPlayedLastTurn ← getFieldD j "pocketwatchPlayedLastTurn" 0
    let treasureRoomsEntered ← getFieldD j "treasureRoomsEntered" 0
    let attackToDoubleCardId ← getFieldOpt j "attackToDoubleCardId"
    .ok { modelEntry := ent, rarity := rar, isMelted := melted, counter, jossPaperEtherealCount, pocketwatchPlayedLastTurn,
          attackToDoubleCardId, treasureRoomsEntered, isWax, waxCombats, storedCards }

structure WirePotion where
  modelEntry : Option String := none
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WirePotion where
  toJson p := Json.mkObj [("modelEntry", toJson p.modelEntry)]

instance : FromJson WirePotion where
  fromJson? j := do
    let ent ← getFieldOpt j "modelEntry"
    .ok { modelEntry := ent }

structure WireCreature where
  id              : Nat
  modelEntry      : String
  modelCategory   : String := "MONSTER"
  side            : String := "enemy"
  playerId        : Option Nat := none
  petOwnerId      : Option Nat := none
  currentHp       : Nat
  maxHp           : Nat
  block           : Nat := 0
  powers          : List WirePower := []
  monsterMoveId   : Option String := none
  monsterStateLog : List String := []
  monsterNextMoveId : Option String := none
  monsterStunFollowUp : Option String := none
  monsterStunMoveId : Option String := none
  monsterEscalation : Option Nat := none
  monsterMovesPerformed : Nat := 0
  monsterLastSpawned : Option String := none
  monsterSlotName : String := ""
  monsterIntendsToAttack : Bool := false
  monsterSpawnedThisTurn : Bool := false
  monsterShouldDisappearFromDoom : Bool := true
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireCreature where
  toJson c := Json.mkObj <|
    [ ("id", toJson c.id)
    , ("modelEntry", toJson c.modelEntry)
    , ("modelCategory", toJson c.modelCategory)
    , ("side", toJson c.side)
    , ("playerId", toJson c.playerId)
    , ("currentHp", toJson c.currentHp)
    , ("maxHp", toJson c.maxHp)
    , ("block", toJson c.block)
    , ("powers", toJson c.powers)
    , ("monsterMoveId", toJson c.monsterMoveId)
    , ("monsterStateLog", toJson c.monsterStateLog)
    , ("petOwnerId", toJson c.petOwnerId) ]
    ++ (c.monsterNextMoveId.toList.map fun mv => ("monsterNextMoveId", toJson mv))
    ++ (c.monsterStunFollowUp.toList.map fun mv => ("monsterStunFollowUp", toJson mv))
    ++ (c.monsterStunMoveId.toList.map fun mv => ("monsterStunMoveId", toJson mv))
    ++ (c.monsterEscalation.toList.map fun n => ("monsterEscalation", toJson n))
    ++ (c.monsterLastSpawned.toList.map fun entry => ("monsterLastSpawned", toJson entry))
    ++ (if c.monsterMovesPerformed == 0 then [] else [("monsterMovesPerformed", toJson c.monsterMovesPerformed)])
    ++ (if c.monsterSlotName == "" then [] else [("monsterSlotName", toJson c.monsterSlotName)])
    ++ (if c.monsterIntendsToAttack then [("monsterIntendsToAttack", toJson true)] else [])
    ++ (if c.monsterSpawnedThisTurn then [("monsterSpawnedThisTurn", toJson true)] else [])
    ++ (if c.monsterShouldDisappearFromDoom then [] else [("monsterShouldDisappearFromDoom", toJson false)])

instance : FromJson WireCreature where
  fromJson? j := do
    let cid ← getFieldReq j "id"
    let ent ← getFieldReq j "modelEntry"
    let cat ← getFieldD j "modelCategory" "MONSTER"
    let sd ← getFieldD j "side" "enemy"
    let pid ← getFieldOpt j "playerId"
    let petOwner ← getFieldOpt j "petOwnerId"
    let hp ← getFieldReq j "currentHp"
    let mhp ← getFieldReq j "maxHp"
    let blk ← getFieldD j "block" 0
    let pows ← getFieldD j "powers" []
    let mm ← getFieldOpt j "monsterMoveId"
    let mlog ← getFieldD j "monsterStateLog" []
    let next ← getFieldOpt j "monsterNextMoveId"
    let recover ← getFieldOpt j "monsterStunFollowUp"
    let stunMove ← getFieldOpt j "monsterStunMoveId"
    let escalation ← getFieldOpt j "monsterEscalation"
    let lastSpawned ← getFieldOpt j "monsterLastSpawned"
    let movesPerformed ← getFieldD j "monsterMovesPerformed" 0
    let slotName ← getFieldD j "monsterSlotName" ""
    let intendsToAttack ← getFieldD j "monsterIntendsToAttack" false
    let spawnedThisTurn ← getFieldD j "monsterSpawnedThisTurn" false
    let monsterShouldDisappearFromDoom ← getFieldD j "monsterShouldDisappearFromDoom" true
    .ok { id := cid, modelEntry := ent, modelCategory := cat, side := sd, playerId := pid
        , currentHp := hp, maxHp := mhp, block := blk, powers := pows
        , petOwnerId := petOwner
        , monsterMoveId := mm, monsterStateLog := mlog
        , monsterNextMoveId := next, monsterStunFollowUp := recover, monsterStunMoveId := stunMove
        , monsterLastSpawned := lastSpawned
        , monsterEscalation := escalation, monsterMovesPerformed := movesPerformed, monsterSlotName := slotName
        , monsterIntendsToAttack := intendsToAttack, monsterSpawnedThisTurn := spawnedThisTurn
        , monsterShouldDisappearFromDoom }

structure WireArrowSlot where
  status : String
  destroyAfterImpaled : Bool
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

structure WireRng where
  counter : Nat := 0
  s0      : String := ""
  s1      : String := ""
  s2      : String := ""
  s3      : String := ""
  seed    : Option String := none
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireRng where
  toJson r := Json.mkObj
    [ ("counter", toJson r.counter)
    , ("s0", toJson r.s0)
    , ("s1", toJson r.s1)
    , ("s2", toJson r.s2)
    , ("s3", toJson r.s3)
    , ("seed", toJson r.seed) ]

instance : FromJson WireRng where
  fromJson? j := do
    let cnt ← getFieldD j "counter" 0
    let s0 ← getFieldD j "s0" ""
    let s1 ← getFieldD j "s1" ""
    let s2 ← getFieldD j "s2" ""
    let s3 ← getFieldD j "s3" ""
    let sd ← getFieldOpt j "seed"
    .ok { counter := cnt, s0 := s0, s1 := s1, s2 := s2, s3 := s3, seed := sd }

structure WirePlayer where
  playerId       : Nat
  creatureId     : Nat
  characterEntry : String := "IRONCLAD"
  energy         : Nat := 3
  baseMaxEnergy  : Nat := 3
  stars          : Nat := 0
  turnNumber     : Nat := 1
  hand           : List WireCard := []
  draw           : List WireCard := []
  discard        : List WireCard := []
  exhaust        : List WireCard := []
  deck           : List WireCard := []
  relics         : List WireRelic := []
  potions          : List WirePotion := []
  arrows           : List WireArrowSlot := []
  unlockedEpochIds : Option (List String) := none
  nonCombatGenerationRng : Option WireRng := none
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WirePlayer where
  toJson p := Json.mkObj (
    [ ("playerId", toJson p.playerId)
    , ("creatureId", toJson p.creatureId)
    , ("characterEntry", toJson p.characterEntry)
    , ("energy", toJson p.energy)
    , ("baseMaxEnergy", toJson p.baseMaxEnergy)
    , ("stars", toJson p.stars)
    , ("turnNumber", toJson p.turnNumber)
    , ("hand", toJson p.hand)
    , ("draw", toJson p.draw)
    , ("discard", toJson p.discard)
    , ("exhaust", toJson p.exhaust)
    , ("relics", toJson p.relics)
    , ("potions", toJson p.potions) ] ++
    (if p.deck.isEmpty then [] else [("deck", toJson p.deck)]) ++
    (if p.arrows.isEmpty then [] else [("arrows", toJson p.arrows)]) ++
    (p.unlockedEpochIds.elim [] fun ids => [("unlockedEpochIds", toJson ids)]) ++
    (p.nonCombatGenerationRng.elim [] fun rng => [("nonCombatGenerationRng", toJson rng)]))

instance : FromJson WirePlayer where
  fromJson? j := do
    let pid ← getFieldReq j "playerId"
    let cid ← getFieldReq j "creatureId"
    let ch ← getFieldD j "characterEntry" "IRONCLAD"
    let eng ← getFieldD j "energy" 3
    let bme ← getFieldD j "baseMaxEnergy" 3
    let strs ← getFieldD j "stars" 0
    let tn ← getFieldD j "turnNumber" 1
    let hd ← getFieldD j "hand" []
    let dr ← getFieldD j "draw" []
    let ds ← getFieldD j "discard" []
    let ex ← getFieldD j "exhaust" []
    let deck ← getFieldD j "deck" []
    let rel ← getFieldD j "relics" []
    let pot ← getFieldD j "potions" []
    let arrows ← getFieldD j "arrows" []
    let unlockedEpochIds ← getFieldOpt j "unlockedEpochIds"
    let nonCombatGenerationRng ← getFieldOpt j "nonCombatGenerationRng"
    .ok { playerId := pid, creatureId := cid, characterEntry := ch
        , energy := eng, baseMaxEnergy := bme, stars := strs, turnNumber := tn
        , hand := hd, draw := dr, discard := ds, exhaust := ex, deck, relics := rel, potions := pot
        , arrows, unlockedEpochIds, nonCombatGenerationRng }

structure WireCombatSnapshot where
  combatId       : Nat := 1
  roundNumber    : Nat := 1
  currentSide    : String := "player"
  isInProgress   : Bool := true
  isEnding       : Bool := false
  nextInstanceId : Nat := 1000
  ascensionLevel : Option Nat := none
  rng            : WireRng := {}
  monsterAiRng : Option WireRng := none
  shuffleRng : Option WireRng := none
  combatEnergyCostsRng : Option WireRng := none
  combatCardSelectionRng    : Option WireRng := none
  combatOrbsRng             : Option WireRng := none
  combatCardGenerationRng   : Option WireRng := none
  combatPotionGenerationRng : Option WireRng := none
  nicheRng                  : Option WireRng := none
  allies         : List WireCreature := []
  enemies        : List WireCreature := []
  returnedGold : List (Nat × Nat) := []
  isBlitz : Bool := false
  isDread : Bool := false
  escapedCreatures : List WireCreature := []
  players        : List WirePlayer := []
  /-- Opt-in assertion that the trace omits no combat history before its initial snapshot. -/
  historyStartsAtCombatStart : Bool := false
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireCombatSnapshot where
  toJson c := Json.mkObj (
    [ ("combatId", toJson c.combatId)
    , ("roundNumber", toJson c.roundNumber)
    , ("currentSide", toJson c.currentSide)
    , ("isInProgress", toJson c.isInProgress)
    , ("isEnding", toJson c.isEnding)
    , ("nextInstanceId", toJson c.nextInstanceId)
    , ("ascensionLevel", toJson c.ascensionLevel)
    , ("rng", toJson c.rng)
    , ("allies", toJson c.allies)
    , ("enemies", toJson c.enemies)
    , ("players", toJson c.players) ] ++
    (c.monsterAiRng.elim [] fun rng => [("monsterAiRng", toJson rng)]) ++
    (c.shuffleRng.elim [] fun rng => [("shuffleRng", toJson rng)]) ++
    (c.combatEnergyCostsRng.elim [] fun rng => [("combatEnergyCostsRng", toJson rng)]) ++
    (c.combatCardSelectionRng.elim [] fun rng => [("combatCardSelectionRng", toJson rng)]) ++
    (c.combatOrbsRng.elim [] fun rng => [("combatOrbsRng", toJson rng)]) ++
    (c.combatCardGenerationRng.elim [] fun rng => [("combatCardGenerationRng", toJson rng)]) ++
    (c.combatPotionGenerationRng.elim [] fun rng => [("combatPotionGenerationRng", toJson rng)]) ++
    (c.nicheRng.elim [] fun rng => [("nicheRng", toJson rng)]) ++
    (if c.returnedGold.isEmpty then [] else [("returnedGold", toJson c.returnedGold)]) ++
    (if c.isBlitz then [("isBlitz", toJson true)] else []) ++
    (if c.isDread then [("isDread", toJson true)] else []) ++
    (if c.escapedCreatures.isEmpty then [] else [("escapedCreatures", toJson c.escapedCreatures)]) ++
    (if c.historyStartsAtCombatStart then [("historyStartsAtCombatStart", toJson true)] else []))

instance : FromJson WireCombatSnapshot where
  fromJson? j := do
    let cid ← getFieldD j "combatId" 1
    let rn ← getFieldD j "roundNumber" 1
    let cs ← getFieldD j "currentSide" "player"
    let ip ← getFieldD j "isInProgress" true
    let ie ← getFieldD j "isEnding" false
    let nid ← getFieldD j "nextInstanceId" 1000
    let asc ← getFieldOpt j "ascensionLevel"
    let rng ← getFieldD j "rng" {}
    let monsterAiRng ← getFieldOpt j "monsterAiRng"
    let shuffleRng ← getFieldOpt j "shuffleRng"
    let combatEnergyCostsRng ← getFieldOpt j "combatEnergyCostsRng"
    let combatCardSelectionRng ← getFieldOpt j "combatCardSelectionRng"
    let combatOrbsRng ← getFieldOpt j "combatOrbsRng"
    let combatCardGenerationRng ← getFieldOpt j "combatCardGenerationRng"
    let combatPotionGenerationRng ← getFieldOpt j "combatPotionGenerationRng"
    let nicheRng ← getFieldOpt j "nicheRng"
    let al ← getFieldD j "allies" []
    let en ← getFieldD j "enemies" []
    let returnedGold ← getFieldD j "returnedGold" []
    let isBlitz ← getFieldD j "isBlitz" false
    let isDread ← getFieldD j "isDread" false
    let escaped ← getFieldD j "escapedCreatures" []
    let pl ← getFieldD j "players" []
    let historyStartsAtCombatStart ← getFieldD j "historyStartsAtCombatStart" false
    .ok { combatId := cid, roundNumber := rn, currentSide := cs, isInProgress := ip
        , isEnding := ie, nextInstanceId := nid, ascensionLevel := asc
        , rng := rng, monsterAiRng, shuffleRng, combatEnergyCostsRng, allies := al, enemies := en, escapedCreatures := escaped, returnedGold, isBlitz, players := pl
        , combatCardSelectionRng, combatOrbsRng, combatCardGenerationRng, combatPotionGenerationRng, nicheRng
        , historyStartsAtCombatStart, isDread }

structure WireRunSnapshot where
  runSeed         : String := "0"
  currentActIndex : Nat := 0
  ascensionLevel  : Nat := 0
  gold            : Nat := 99
  totalFloors     : Nat := 0
  currentRoom     : String := "unassigned"
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireRunSnapshot where
  toJson r := Json.mkObj
    [ ("runSeed", toJson r.runSeed)
    , ("currentActIndex", toJson r.currentActIndex)
    , ("ascensionLevel", toJson r.ascensionLevel)
    , ("gold", toJson r.gold)
    , ("totalFloors", toJson r.totalFloors)
    , ("currentRoom", toJson r.currentRoom) ]

instance : FromJson WireRunSnapshot where
  fromJson? j := do
    let rs ← getFieldD j "runSeed" "0"
    let act ← getFieldD j "currentActIndex" 0
    let asc ← getFieldD j "ascensionLevel" 0
    let g ← getFieldD j "gold" 99
    let fl ← getFieldD j "totalFloors" 0
    let rm ← getFieldD j "currentRoom" "unassigned"
    .ok { runSeed := rs, currentActIndex := act, ascensionLevel := asc
        , gold := g, totalFloors := fl, currentRoom := rm }

structure WireInitialState where
  run            : WireRunSnapshot := {}
  combat         : Option WireCombatSnapshot := none
  playerIds      : List Nat := [1]
  nextActionId   : Nat := 0
  nextHookId     : Nat := 0
  nextChecksumId : Nat := 0
  isInCombat     : Bool := true
  canceledCount  : Nat := 0
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireInitialState where
  toJson s := Json.mkObj
    [ ("run", toJson s.run)
    , ("combat", toJson s.combat)
    , ("playerIds", toJson s.playerIds)
    , ("nextActionId", toJson s.nextActionId)
    , ("nextHookId", toJson s.nextHookId)
    , ("nextChecksumId", toJson s.nextChecksumId)
    , ("isInCombat", toJson s.isInCombat)
    , ("canceledCount", toJson s.canceledCount) ]

instance : FromJson WireInitialState where
  fromJson? j := do
    let run ← getFieldD j "run" {}
    let cmb ← getFieldOpt j "combat"
    let pids ← getFieldD j "playerIds" [1]
    let na ← getFieldD j "nextActionId" 0
    let nh ← getFieldD j "nextHookId" 0
    let nc ← getFieldD j "nextChecksumId" 0
    let ic ← getFieldD j "isInCombat" true
    let cc ← getFieldD j "canceledCount" 0
    .ok { run := run, combat := cmb, playerIds := pids, nextActionId := na
        , nextHookId := nh, nextChecksumId := nc, isInCombat := ic, canceledCount := cc }

structure WireChoiceResult where
  «type»     : String
  ids        : List Nat := []
  creatureId : Option Nat := none
  index      : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireChoiceResult where
  toJson c := Json.mkObj
    [ ("type", toJson c.«type»)
    , ("ids", toJson c.ids)
    , ("creatureId", toJson c.creatureId)
    , ("index", toJson c.index) ]

instance : FromJson WireChoiceResult where
  fromJson? j := do
    let t ← getFieldReq j "type"
    let ids ← getFieldD j "ids" []
    let cid ← getFieldOpt j "creatureId"
    let idx ← getFieldOpt j "index"
    .ok { «type» := t, ids := ids, creatureId := cid, index := idx }

structure WireActionPayload where
  «type»     : String
  cardId     : Option Nat := none
  targetId   : Option Nat := none
  slotIdx    : Option Nat := none
  canBackOut : Bool := true
  hookId     : Option Nat := none
  row        : Option Nat := none
  col        : Option Nat := none
  relicId    : Option WireModelId := none
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireActionPayload where
  toJson p := Json.mkObj
    [ ("type", toJson p.«type»)
    , ("cardId", toJson p.cardId)
    , ("targetId", toJson p.targetId)
    , ("slotIdx", toJson p.slotIdx)
    , ("canBackOut", toJson p.canBackOut)
    , ("hookId", toJson p.hookId)
    , ("row", toJson p.row)
    , ("col", toJson p.col)
    , ("relicId", toJson p.relicId) ]

instance : FromJson WireActionPayload where
  fromJson? j := do
    let t ← getFieldReq j "type"
    let cid ← getFieldOpt j "cardId"
    let tid ← getFieldOpt j "targetId"
    let si ← getFieldOpt j "slotIdx"
    let cbo ← getFieldD j "canBackOut" true
    let hid ← getFieldOpt j "hookId"
    let r ← getFieldOpt j "row"
    let c ← getFieldOpt j "col"
    let rid ← getFieldOpt j "relicId"
    .ok { «type» := t, cardId := cid, targetId := tid, slotIdx := si
        , canBackOut := cbo, hookId := hid, row := r, col := c, relicId := rid }

structure WireCombatReplayEvent where
  eventType    : String
  playerId     : Option Nat := none
  payload      : Option WireActionPayload := none
  hookId       : Option Nat := none
  actionId     : Option Nat := none
  choiceId     : Option Nat := none
  choiceResult : Option WireChoiceResult := none
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireCombatReplayEvent where
  toJson e := Json.mkObj
    [ ("eventType", toJson e.eventType)
    , ("playerId", toJson e.playerId)
    , ("payload", toJson e.payload)
    , ("hookId", toJson e.hookId)
    , ("actionId", toJson e.actionId)
    , ("choiceId", toJson e.choiceId)
    , ("choiceResult", toJson e.choiceResult) ]

instance : FromJson WireCombatReplayEvent where
  fromJson? j := do
    let et ← getFieldReq j "eventType"
    let pid ← getFieldOpt j "playerId"
    let pl ← getFieldOpt j "payload"
    let hid ← getFieldOpt j "hookId"
    let aid ← getFieldOpt j "actionId"
    let cid ← getFieldOpt j "choiceId"
    let cr ← getFieldOpt j "choiceResult"
    .ok { eventType := et, playerId := pid, payload := pl, hookId := hid
        , actionId := aid, choiceId := cid, choiceResult := cr }

structure WireOutOfCombatSyncEvent where
  «type»    : String
  row       : Nat := 0
  col       : Nat := 0
  pointType : Option String := none
  roomType  : Option String := none
  optionKey : Option String := none
  goldDelta : Int := 0
  hpDelta   : Int := 0
  cardModel : Option WireModelId := none
  goldCost  : Nat := 0
  healAmt   : Nat := 0
  goldGain  : Nat := 0
  relicId   : Option WireModelId := none
  rarity    : String := "common"
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireOutOfCombatSyncEvent where
  toJson e := Json.mkObj
    [ ("type", toJson e.«type»)
    , ("row", toJson e.row)
    , ("col", toJson e.col)
    , ("pointType", toJson e.pointType)
    , ("roomType", toJson e.roomType)
    , ("optionKey", toJson e.optionKey)
    , ("goldDelta", toJson e.goldDelta)
    , ("hpDelta", toJson e.hpDelta)
    , ("cardModel", toJson e.cardModel)
    , ("goldCost", toJson e.goldCost)
    , ("healAmt", toJson e.healAmt)
    , ("goldGain", toJson e.goldGain)
    , ("relicId", toJson e.relicId)
    , ("rarity", toJson e.rarity) ]

instance : FromJson WireOutOfCombatSyncEvent where
  fromJson? j := do
    let t ← getFieldReq j "type"
    let r ← getFieldD j "row" 0
    let c ← getFieldD j "col" 0
    let pt ← getFieldOpt j "pointType"
    let rt ← getFieldOpt j "roomType"
    let ok ← getFieldOpt j "optionKey"
    let gd ← getFieldD j "goldDelta" 0
    let hd ← getFieldD j "hpDelta" 0
    let cm ← getFieldOpt j "cardModel"
    let gc ← getFieldD j "goldCost" 0
    let ha ← getFieldD j "healAmt" 0
    let gg ← getFieldD j "goldGain" 0
    let rid ← getFieldOpt j "relicId"
    let rar ← getFieldD j "rarity" "common"
    .ok { «type» := t, row := r, col := c, pointType := pt, roomType := rt
        , optionKey := ok, goldDelta := gd, hpDelta := hd, cardModel := cm
        , goldCost := gc, healAmt := ha, goldGain := gg, relicId := rid, rarity := rar }

structure WireIdDelta where
  id    : Nat
  delta : Int
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireIdDelta where
  toJson d := Json.mkObj [("id", toJson d.id), ("delta", toJson d.delta)]

instance : FromJson WireIdDelta where
  fromJson? j := do
    let i ← getFieldReq j "id"
    let d ← getFieldReq j "delta"
    .ok { id := i, delta := d }

structure WirePowerDelta where
  creatureId : Nat
  category   : String := "POWER"
  entry      : String
  delta      : Int
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WirePowerDelta where
  toJson d := Json.mkObj
    [ ("creatureId", toJson d.creatureId)
    , ("category", toJson d.category)
    , ("entry", toJson d.entry)
    , ("delta", toJson d.delta) ]

instance : FromJson WirePowerDelta where
  fromJson? j := do
    let cid ← getFieldReq j "creatureId"
    let cat ← getFieldD j "category" "POWER"
    let ent ← getFieldReq j "entry"
    let dlt ← getFieldReq j "delta"
    .ok { creatureId := cid, category := cat, entry := ent, delta := dlt }

structure WireOpaqueDelta where
  label        : String := "opaque"
  hpDeltas     : List WireIdDelta := []
  blockDeltas  : List WireIdDelta := []
  powerDeltas  : List WirePowerDelta := []
  energyDeltas : List WireIdDelta := []
  starsDeltas  : List WireIdDelta := []
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireOpaqueDelta where
  toJson o := Json.mkObj
    [ ("label", toJson o.label)
    , ("hpDeltas", toJson o.hpDeltas)
    , ("blockDeltas", toJson o.blockDeltas)
    , ("powerDeltas", toJson o.powerDeltas)
    , ("energyDeltas", toJson o.energyDeltas)
    , ("starsDeltas", toJson o.starsDeltas) ]

instance : FromJson WireOpaqueDelta where
  fromJson? j := do
    let lbl ← getFieldD j "label" "opaque"
    let hp ← getFieldD j "hpDeltas" []
    let blk ← getFieldD j "blockDeltas" []
    let pow ← getFieldD j "powerDeltas" []
    let eng ← getFieldD j "energyDeltas" []
    let str ← getFieldD j "starsDeltas" []
    .ok { label := lbl, hpDeltas := hp, blockDeltas := blk, powerDeltas := pow
        , energyDeltas := eng, starsDeltas := str }

structure WireTimelineEvent where
  seqIdx                : Nat
  actIndex              : Nat := 0
  floor                 : Nat := 1
  roundNumber           : Nat := 1
  actorPlayerId         : Nat := 1
  kind                  : String
  combat                : Option WireCombatReplayEvent := none
  pauseActionId         : Option Nat := none
  cancelPlayCardActions : Bool := false
  runSync               : Option WireOutOfCombatSyncEvent := none
  opaqueDelta           : Option WireOpaqueDelta := none
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireTimelineEvent where
  toJson e := Json.mkObj
    [ ("seqIdx", toJson e.seqIdx)
    , ("actIndex", toJson e.actIndex)
    , ("floor", toJson e.floor)
    , ("roundNumber", toJson e.roundNumber)
    , ("actorPlayerId", toJson e.actorPlayerId)
    , ("kind", toJson e.kind)
    , ("combat", toJson e.combat)
    , ("pauseActionId", toJson e.pauseActionId)
    , ("cancelPlayCardActions", toJson e.cancelPlayCardActions)
    , ("runSync", toJson e.runSync)
    , ("opaque", toJson e.opaqueDelta) ]

instance : FromJson WireTimelineEvent where
  fromJson? j := do
    let si ← getFieldReq j "seqIdx"
    let act ← getFieldD j "actIndex" 0
    let fl ← getFieldD j "floor" 1
    let rn ← getFieldD j "roundNumber" 1
    let ap ← getFieldD j "actorPlayerId" 1
    let k ← getFieldReq j "kind"
    let cmb ← getFieldOpt j "combat"
    let pai ← getFieldOpt j "pauseActionId"
    let cpc ← getFieldD j "cancelPlayCardActions" false
    let rs ← getFieldOpt j "runSync"
    let opq ← getFieldOpt j "opaque"
    .ok { seqIdx := si, actIndex := act, floor := fl, roundNumber := rn
        , actorPlayerId := ap, kind := k, combat := cmb, pauseActionId := pai
        , cancelPlayCardActions := cpc, runSync := rs, opaqueDelta := opq }

structure WireChecksumEntry where
  eventIndex : Nat
  checksum   : String
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireChecksumEntry where
  toJson c := Json.mkObj [("eventIndex", toJson c.eventIndex), ("checksum", toJson c.checksum)]

instance : FromJson WireChecksumEntry where
  fromJson? j := do
    let idx ← getFieldReq j "eventIndex"
    let cs ← getFieldReq j "checksum"
    .ok { eventIndex := idx, checksum := cs }

structure WireTraceBundle where
  schemaVersion     : Nat := traceSchemaVersion
  viewerPlayerId    : Nat := 1
  keyframeStride    : Nat := 2
  initialState      : WireInitialState
  events            : List WireTimelineEvent := []
  expectedChecksums : List WireChecksumEntry := []
  deriving Repr, DecidableEq, Inhabited

instance : ToJson WireTraceBundle where
  toJson b := Json.mkObj
    [ ("schemaVersion", toJson b.schemaVersion)
    , ("viewerPlayerId", toJson b.viewerPlayerId)
    , ("keyframeStride", toJson b.keyframeStride)
    , ("initialState", toJson b.initialState)
    , ("events", toJson b.events)
    , ("expectedChecksums", toJson b.expectedChecksums) ]

instance : FromJson WireTraceBundle where
  fromJson? j := do
    let sv ← getFieldD j "schemaVersion" traceSchemaVersion
    let vp ← getFieldD j "viewerPlayerId" 1
    let ks ← getFieldD j "keyframeStride" 2
    let init ← getFieldReq j "initialState"
    let evs ← getFieldD j "events" []
    let cs ← getFieldD j "expectedChecksums" []
    .ok { schemaVersion := sv, viewerPlayerId := vp, keyframeStride := ks
        , initialState := init, events := evs, expectedChecksums := cs }

end Sts2Model.Replay
