/-
  Unified O(1) HashMap-backed Content registries (`CardDef`, `PotionDef`, `MonsterDef`,
  `vanillaBehaviorRegistry`, and `vanillaEffectEnv`) with kernel-verified `Nodup` key lists.
-/
import Std.Data.HashMap
import Std.Data.HashSet.Basic
import Sts2Model.Content.Powers.Character
import Sts2Model.Content.Powers.Temporary
import Sts2Model.Content.Powers.Hive
import Sts2Model.Content.Relics.Opening
import Sts2Model.Content.Relics.CardFlow
import Sts2Model.Content.Relics.Run
import Sts2Model.Content.Events.Quests
import Sts2Model.Content.Cards.Verify
import Sts2Model.Content.Potions.Verify
import Sts2Model.Content.Potions.Hooks
import Sts2Model.Content.Monsters.Verify
import Sts2Model.Content.Enchantments
import Sts2Model.Content.Monsters.Hooks
import Sts2Model.Content.CombatPools
import Sts2Model.Content.Characters.Verify
import Sts2Model.Content.Powers.Underdocks
import Sts2Model.Content.Powers.Glory
import Sts2Model.Content.Relics.EventAncient
import Sts2Model.Content.Events.Overgrowth
import Sts2Model.Content.Events.Underdocks
import Sts2Model.Content.Events.Hive
import Sts2Model.Content.Events.Glory
import Sts2Model.Content.Events.SharedA
import Sts2Model.Content.Events.SharedB
import Sts2Model.Content.Powers.Wave6Core
import Sts2Model.Content.Powers.Wave6Combat
import Sts2Model.Content.Powers.Wave6CardFlow

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Combat

def powerEntries : List (String × (CombatState → HookBehavior)) :=
  corePowerEntries ++ combatPowerEntries ++ characterPowerEntries ++ hivePowerEntries ++ underdocksPowerEntries ++ gloryPowerEntries ++ wave6CorePowerEntries ++ wave6CombatPowerEntries ++ wave6CardFlowPowerEntries

private theorem nodup_append_of_check {xs ys : List String}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hdisj : xs.all (fun x => !ys.contains x) = true) : (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨hx, hy, ?_⟩
  intro a ha b hb hab
  subst hab
  have h := List.all_eq_true.mp hdisj a ha
  simp at h
  exact h hb

theorem powerEntries_nodup : (powerEntries.map Prod.fst).Nodup := by
  unfold powerEntries
  rw [List.map_append, wave6CardFlowPowerEntries_ids]
  refine nodup_append_of_check ?_ (isStrictlySorted_implies_nodup _ (by decide)) ?_
  · rw [List.map_append, wave6CombatPowerEntries_ids]
    refine nodup_append_of_check ?_ (isStrictlySorted_implies_nodup _ (by decide)) ?_
    · rw [List.map_append, wave6CorePowerEntries_ids]
      refine nodup_append_of_check ?_ (isStrictlySorted_implies_nodup _ (by decide)) (by decide)
      rw [List.map_append]
      refine nodup_append_of_check ?_ (nodup_of_sortStr _ (by decide)) (by decide)
      rw [List.map_append]
      refine nodup_append_of_check ?_ (nodup_of_sortStr _ (by decide)) (by decide)
      rw [List.map_append, List.map_append, List.map_append, List.append_assoc, List.append_assoc]
      have hCore : (corePowerEntries.map Prod.fst).Nodup := nodup_of_sortStr _ (by decide)
      have hCombat : (combatPowerEntries.map Prod.fst).Nodup := nodup_of_sortStr _ (by decide)
      have hChar : (characterPowerEntries.map Prod.fst).Nodup := nodup_of_sortStr _ (by decide)
      have hHive : (hivePowerEntries.map Prod.fst).Nodup := nodup_of_sortStr _ (by decide)
      have h34 : (characterPowerEntries.map Prod.fst ++ hivePowerEntries.map Prod.fst).Nodup :=
        nodup_append_of_check hChar hHive (by decide)
      have h234 : (combatPowerEntries.map Prod.fst ++ (characterPowerEntries.map Prod.fst ++ hivePowerEntries.map Prod.fst)).Nodup :=
        nodup_append_of_check hCombat h34 (by decide)
      exact nodup_append_of_check hCore h234 (by decide)
    · simp only [List.map_append, List.all_append, Bool.and_eq_true, wave6CorePowerEntries_ids]
      exact ⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
  · simp only [List.map_append, List.all_append, Bool.and_eq_true, wave6CorePowerEntries_ids, wave6CombatPowerEntries_ids]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
theorem cardHookEntries_nodup : (cardHookEntries.map Prod.fst).Nodup := by decide
theorem enchantmentEntries_nodup : (enchantmentEntries.map Prod.fst).Nodup := by decide
theorem monsterHookEntries_nodup : (monsterHookEntries.map Prod.fst).Nodup := by decide
theorem potionHookEntries_nodup : (potionHookEntries.map Prod.fst).Nodup := by decide

private def powerMap : Std.HashMap String (CombatState → HookBehavior) :=
  Std.HashMap.ofList powerEntries
private def lookupPowerFast (k : String) : Option (CombatState → HookBehavior) := powerMap[k]?

@[implemented_by lookupPowerFast]
def lookupPowerBehavior (k : String) : Option (CombatState → HookBehavior) :=
  powerEntries.lookup k

private def cardHookMap : Std.HashMap String (CombatState → HookBehavior) :=
  Std.HashMap.ofList cardHookEntries
private def lookupCardHookFast (k : String) : Option (CombatState → HookBehavior) := cardHookMap[k]?

@[implemented_by lookupCardHookFast]
def lookupCardHookBehavior (k : String) : Option (CombatState → HookBehavior) :=
  cardHookEntries.lookup k

private def enchantmentMap : Std.HashMap String (CombatState → HookBehavior) :=
  Std.HashMap.ofList enchantmentEntries
private def lookupEnchantmentFast (k : String) : Option (CombatState → HookBehavior) := enchantmentMap[k]?

@[implemented_by lookupEnchantmentFast]
def lookupEnchantmentBehavior (k : String) : Option (CombatState → HookBehavior) :=
  enchantmentEntries.lookup k

private def monsterHookMap : Std.HashMap String (CombatState → HookBehavior) :=
  Std.HashMap.ofList monsterHookEntries
private def lookupMonsterHookFast (k : String) : Option (CombatState → HookBehavior) := monsterHookMap[k]?

@[implemented_by lookupMonsterHookFast]
def lookupMonsterHookBehavior (k : String) : Option (CombatState → HookBehavior) :=
  monsterHookEntries.lookup k

private def potionHookMap : Std.HashMap String (CombatState → HookBehavior) :=
  Std.HashMap.ofList potionHookEntries
private def lookupPotionHookFast (k : String) : Option (CombatState → HookBehavior) := potionHookMap[k]?

@[implemented_by lookupPotionHookFast]
def lookupPotionHookBehavior (k : String) : Option (CombatState → HookBehavior) :=
  potionHookEntries.lookup k

private def cardDefEntries : List (String × CardDef) :=
  allCardDefs.map fun d => (d.id, d)

private def cardDefMap : Std.HashMap String CardDef :=
  Std.HashMap.ofList cardDefEntries
private def lookupCardDefFast (k : String) : Option CardDef := cardDefMap[k]?

private def lookupCardDefPool (pool : List CardDef) (k : String) : Option CardDef :=
  pool.find? (·.id == k)

@[implemented_by lookupCardDefFast]
def lookupCardDef (k : String) : Option CardDef :=
  match lookupCardDefPool ironcladCards k with
  | some d => some d
  | none => match lookupCardDefPool silentCards k with
  | some d => some d
  | none => match lookupCardDefPool defectCards k with
  | some d => some d
  | none => match lookupCardDefPool necrobinderCards k with
  | some d => some d
  | none => match lookupCardDefPool regentCards k with
  | some d => some d
  | none => match lookupCardDefPool foolCards k with
  | some d => some d
  | none => match lookupCardDefPool colorlessCards k with
  | some d => some d
  | none => match lookupCardDefPool tokensCards k with
  | some d => some d
  | none => lookupCardDefPool specialCards k

private def poolRelicEntries : List (String × (CombatState → HookBehavior)) :=
  let pool := vanillaCombatCardPool lookupCardDef
  [ ("BIG_HAT", fun _ => distinctPoolSideStartRelic (fun p mp => pool .character p mp (.hasKeyword .ethereal)) 2)
  , ("ORANGE_DOUGH", fun _ => distinctPoolSideStartRelic (fun p mp => pool .colorless p mp .all) 2)
  , ("OCARINA", fun _ => distinctPoolBeforeDrawRelic (fun p mp => pool .allCharacters p mp (.hasAnyTag [.wah, .cho, .ki])) 1)
  , ("VEXING_PUZZLEBOX", fun _ =>
      { afterPlayerTurnStartPile := fun ctx cs player =>
          if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber == 1) then
            let entries := pool .character player (cs.players.length > 1) .all
            if entries.isEmpty then [] else [.generateDistinctFromList player.playerId entries 1 .hand .bottom true]
          else [] })
  , ("TOOLBOX", fun _ =>
      { beforeHandDraw := fun ctx cs player =>
          if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber == 1) then
            let entries := pool .colorless player (cs.players.length > 1) .all
            if entries.isEmpty then [] else [.chooseDistinctFromListToHand entries 3 false]
          else [] })
  , ("CROSSBOW", fun _ =>
      { afterSideTurnStartPile := fun ctx cs _ participants =>
          match ctx.playerId.bind cs.findPlayer with
          | some p =>
              if !participants.contains p.creatureId then []
              else
                let attacks := pool .character p (cs.players.length > 1) (.cardType .attack)
                if attacks.isEmpty then [] else [.generateDistinctFromList p.playerId attacks 1 .hand .bottom true]
          | none => [] })
  ]

def relicEntries : List (String × (CombatState → HookBehavior)) :=
  openingRelicEntries ++ poolRelicEntries ++ combatRelicEntries ++ cardFlowRelicEntries ++
    eventAncientRelicEntries

theorem relicEntries_nodup : (relicEntries.map Prod.fst).Nodup := by
  unfold relicEntries
  rw [List.map_append]
  refine nodup_append_of_check ?_ (nodup_of_sortStr _ (by decide)) (by decide)
  rw [List.map_append, List.map_append, List.map_append, List.append_assoc, List.append_assoc]
  have hOpen : (openingRelicEntries.map Prod.fst).Nodup := nodup_of_sortStr _ (by decide)
  have hPool : (poolRelicEntries.map Prod.fst).Nodup := nodup_of_sortStr _ (by decide)
  have hCombat : (combatRelicEntries.map Prod.fst).Nodup := nodup_of_sortStr _ (by decide)
  have hCardFlow : (cardFlowRelicEntries.map Prod.fst).Nodup := nodup_of_sortStr _ (by decide)
  have h34 : (combatRelicEntries.map Prod.fst ++ cardFlowRelicEntries.map Prod.fst).Nodup :=
    nodup_append_of_check hCombat hCardFlow (by decide)
  have h234 : (poolRelicEntries.map Prod.fst ++ (combatRelicEntries.map Prod.fst ++ cardFlowRelicEntries.map Prod.fst)).Nodup :=
    nodup_append_of_check hPool h34 (by decide)
  exact nodup_append_of_check hOpen h234 (by decide)

theorem allCharacterStarterRelics_modeled :
    allCharacterPoolData.all (fun d => d.startingRelics.all (fun m => (relicEntries.map Prod.fst).contains m.entry)) = true := by
  decide

theorem allCharacterClassRelics_modeled :
    allCharacterPoolData.all (fun d => d.relicPoolRows.all (fun r => (relicEntries.map Prod.fst).contains r.1)) = true := by
  decide

set_option maxRecDepth 4096 in
theorem allSharedRelics_modeled :
    sharedRelicPoolRows.all (fun r =>
      (runRelicEntries.map Prod.fst).contains r.1 || (relicEntries.map Prod.fst).contains r.1) = true := by
  decide

/-- Each resolved event/ancient pickup has an acquisition, room, reward or combat effect. -/
theorem eventAncientPickups_modeled :
    eventAncientRunEntries.all (fun (id, behavior) =>
      behavior.pickup != .none || behavior.afterRestHealMaxHp > 0 || behavior.upgradeDeckOnVictory.isSome ||
      behavior.upgradeDeckEveryNCombats.isSome || behavior.addsRestSiteOption.isSome ||
      !behavior.roomEntered.isEmpty || behavior.freeTravelMaxUses.isSome ||
      !behavior.onDeckCardAdded.isEmpty || behavior.fillPotionsBeforeCombat || behavior.combatRelicBonus.isSome ||
      behavior.sacrificeCardsForRelicEvery.isSome || behavior.rerollCardRewards ||
      behavior.replaceOnVictory.isSome || !behavior.restSiteHealRewards.isEmpty || behavior.purchaseAllOnShopEntry ||
      (relicEntries.map Prod.fst).contains id) = true := by
  decide

private def relicMap : Std.HashMap String (CombatState → HookBehavior) :=
  Std.HashMap.ofList relicEntries
private def lookupRelicFast (k : String) : Option (CombatState → HookBehavior) := relicMap[k]?

@[implemented_by lookupRelicFast]
def lookupRelicBehavior (k : String) : Option (CombatState → HookBehavior) :=
  relicEntries.lookup k

private def potionEntries : List (String × PotionProgram) :=
  allPotionDefs.map fun p => (p.id, p.program)

private def potionMap : Std.HashMap String PotionProgram :=
  Std.HashMap.ofList potionEntries
private def lookupPotionFast (k : String) : Option PotionProgram := potionMap[k]?

@[implemented_by lookupPotionFast]
def lookupPotionProgram (k : String) : Option PotionProgram :=
  potionEntries.lookup k

private def monsterBlueprintEntries : List (String × MonsterBlueprint) :=
  allMonsterDefs.map fun m => (m.id, m.toBlueprint)

private def monsterMap : Std.HashMap String MonsterBlueprint :=
  Std.HashMap.ofList monsterBlueprintEntries
private def lookupMonsterFast (k : String) : Option MonsterBlueprint := monsterMap[k]?

@[implemented_by lookupMonsterFast]
def lookupMonsterBlueprintByEntry (k : String) : Option MonsterBlueprint :=
  monsterBlueprintEntries.lookup k

/-- Instantiate any vanilla `CardDef` (all 717 cards) into a mutable `CardInstance`. -/
def instantiateCard (entry : String) (owner : PlayerId) (id : CardInstanceId) : Option CardInstance :=
  (lookupCardDef entry).map (·.instantiate owner id)

/-- Upgrade lookup table over all 717 vanilla cards. -/
def lookupCardUpgrade : CardUpgradeLookup :=
  fun entry => (lookupCardDef entry).map fun d => (d.maxUpgradeLevel, d.upgradeOps)

def vanillaUpgradeCard (card : CardInstance) : Except String CardInstance :=
  Sts2Model.Command.upgradeCardWith lookupCardUpgrade card

def vanillaCanOfferCardUpgrade (card : CardInstance) : Bool :=
  Sts2Model.Command.canOfferCardUpgradeWith lookupCardUpgrade card

/-- Missing OnPlay behavior (`none`) is distinct from an explicitly empty program. -/
def vanillaCardEffect (card : CardInstance) : Option CardPlaySpec :=
  if card.modelId.category != ModelCategory.card.slug then none
  else match lookupCardDef card.modelId.entry with
    | none => none
    | some defn =>
        if defn.costsX != card.energyCost.costsX then none
        else defn.onPlay.map (· (card.upgradeLevel > 0))

def lookupVanillaPotion (mid : ModelId) : Option PotionProgram :=
  if mid.category == ModelCategory.potion.slug then lookupPotionProgram mid.entry else none

def lookupVanillaMonster (mid : ModelId) : Option MonsterBlueprint :=
  if mid.category == ModelCategory.monster.slug then lookupMonsterBlueprintByEntry mid.entry else none

def colorlessSpecialCardIds : List String :=
  [ "ABUNDANCE", "APOTHEOSIS", "APPARITION", "BRIGHTEST_FLAME", "BYRD_SWOOP"
  , "DEPRECATED_CARD", "DINGY_DAGGER", "ENLIGHTENMENT", "EXTERMINATE"
  , "FEEDING_FRENZY", "GOD_BYRD", "MAD_SCIENCE", "MAUL", "METAMORPHOSIS"
  , "MIGHTY_SHIELD", "MIGHTY_WEAPON", "NEOWS_FURY", "PECK", "RELAX"
  , "SQUASH", "TORIC_TOUGHNESS", "WHISTLE", "WISH" ]

private def visualColorlessCardIds : List String :=
  colorlessCards.map (·.id) ++ tokensCards.map (·.id) ++ colorlessSpecialCardIds

private def visualColorlessCardSet : Std.HashSet String :=
  Std.HashSet.ofList visualColorlessCardIds

private def isVisualColorlessFast (k : String) : Bool :=
  visualColorlessCardSet.contains k

@[implemented_by isVisualColorlessFast]
def isVisualColorlessCard (k : String) : Bool :=
  visualColorlessCardIds.contains k

/-- Complete original-game hook behavior registry dispatched by `ModelCategory` & `entry`. -/
def vanillaBehaviorRegistry (cs : CombatState) : BehaviorRegistry := fun mid =>
  if mid.category == ModelCategory.power.slug then
    match lookupPowerBehavior mid.entry with
    | some mk => mk cs
    | none => (lookupTemporaryPower mid.entry).getD HookBehavior.neutral
  else if mid.category == ModelCategory.relic.slug then
    (lookupRelicBehavior mid.entry).elim HookBehavior.neutral (· cs)
  else if mid.category == ModelCategory.card.slug then
    let hooks := (lookupCardHookBehavior mid.entry).elim HookBehavior.neutral (· cs)
    { hooks with
      instantiateCard := (lookupCardDef mid.entry).map CardDef.instantiate
      cardUpgradeSpec := (lookupCardDef mid.entry).map fun d => (d.maxUpgradeLevel, d.upgradeOps)
      isColorlessCard := isVisualColorlessCard mid.entry }
  else if mid.category == ModelCategory.enchantment.slug then
    (lookupEnchantmentBehavior mid.entry).elim HookBehavior.neutral (· cs)
  else if mid.category == ModelCategory.monster.slug then
    (lookupMonsterHookBehavior mid.entry).elim HookBehavior.neutral (· cs)
  else if mid.category == ModelCategory.potion.slug then
    (lookupPotionHookBehavior mid.entry).elim HookBehavior.neutral (· cs)
  else if mid == ModelId.mkDominion "KNOWLEDGE_DEMON_DOMINION" then knowledgeDemonDominionBehavior
  else HookBehavior.neutral

def vanillaEventEntries : List (String × EventSpec) :=
  questEventEntries ++ overgrowthEventEntries ++ underdocksEventEntries ++ hiveEventEntries ++
    gloryEventEntries ++ sharedAEventEntries ++ sharedBEventEntries

theorem vanillaEventEntries_length : vanillaEventEntries.length = 62 := rfl

theorem vanillaEventEntries_nodup : (vanillaEventEntries.map Prod.fst).Nodup := by
  decide

def vanillaEventRegistry : EventRegistry :=
  fun id => vanillaEventEntries.lookup id

/-- Exact 51 relics overriding `HasUponPickupEffect => true` (`MegaCrit.Sts2.Core.Models.Relics/*.cs`). -/
private def uponPickupRelicIds : Std.HashSet String :=
  Std.HashSet.ofList
    [ "ALCHEMICAL_COFFER", "ASTROLABE", "BIG_MUSHROOM", "BLOOD_SOAKED_ROSE", "BYRDINE"
    , "BYRDPIP", "CALLING_BELL", "CAULDRON", "DISTINGUISHED_CAPE", "DOLLYS_MIRROR"
    , "DOWSING_ROD", "ELECTRIC_SHRYMP", "EMPTY_CAGE", "FAKE_LEES_WAFFLE", "FAKE_MANGO"
    , "FRAGRANT_MUSHROOM", "GNARLED_HAMMER", "GOLDEN_COMPASS", "GOLDEN_PEARL", "HEFTY_TABLET"
    , "JEWELRY_BOX", "KALEIDOSCOPE", "KIFUDA", "LEES_WAFFLE", "LOOMING_FRUIT", "LOST_COFFER"
    , "MANGO", "NEOWS_SACRIFICE", "NEOWS_TALISMAN", "NEOWS_TORMENT", "NEW_LEAF"
    , "NUTRITIOUS_OYSTER", "OLD_COIN", "ORRERY", "PAELS_TOOTH", "PANDORAS_BOX", "PEAR"
    , "PHIAL_HOLSTER", "POTION_BELT", "PRECARIOUS_SHEARS", "PRECISE_SCISSORS", "PUNCH_DAGGER"
    , "ROYAL_STAMP", "SAND_CASTLE", "SEA_GLASS", "SERE_TALON", "STRAWBERRY", "TOY_BOX"
    , "WAR_PAINT", "WHETSTONE", "YUMMY_COOKIE" ]

/-- Exact 4 relics overriding `SpawnsPets => true` (`RelicModel.cs:194`). -/
private def petSpawningRelicIds : List String :=
  ["BOUND_PHYLACTERY", "BYRDINE", "BYRDPIP", "PHYLACTERY_UNBOUND"]

/-- Exact 5 relics overriding `IsAllowedInShops => false` (`RelicModel.cs:207`). -/
private def disallowedInShopRelicIds : List String :=
  ["AMETHYST_AUBERGINE", "BOWLER_HAT", "LUCKY_FYSH", "OLD_COIN", "THE_COURIER"]

/-- `RelicModel.IsTradable` (`RelicModel.cs:178–205`). -/
def vanillaIsRelicTradable (r : RelicInstance) : Bool :=
  let usedUp := r.modelId == ModelId.mkRelic "LIZARD_TAIL" &&
    r.internalData.getBoolD InternalKey.lizardTailUsed false
  !r.isMelted && !usedUp &&
    !uponPickupRelicIds.contains r.modelId.entry &&
    !petSpawningRelicIds.contains r.modelId.entry &&
    r.rarity != .starter && r.rarity != .event && r.rarity != .ancient

/-- `RelicModel.IsAllowedInShops` (`RelicModel.cs:207`). -/
def vanillaIsRelicAllowedInShops (mid : ModelId) : Bool :=
  !disallowedInShopRelicIds.contains mid.entry

/-- Exact 10 `CurseCardPool` cards with `CanBeGeneratedByModifiers == true`, ordered by `Id`
    (`CurseCardPool.cs:18–41`, `MuseumOfTorture.cs:99–103`). -/
def vanillaCurseModifierPool : List String :=
  ["CLUMSY", "DEBT", "DECAY", "DOUBT", "GUILTY", "INJURY", "NORMALITY", "REGRET", "SHAME", "WRITHE"]

/-- Default original-game simulation environment over unified `Content`. -/
def vanillaEffectEnv : EffectEnv :=
  { behaviorReg := vanillaBehaviorRegistry
  , cardFactory := instantiateCard
  , upgradeSpec := lookupCardUpgrade
  , combatCardPool := vanillaCombatCardPool lookupCardDef
  , transformationPool := vanillaTransformationPool lookupCardDef
  , unlockedClasses := unlockedClassIds
  , multiplayerRewardCards := multiplayerRewardCards lookupCardDef
  , eligibleStartingRelic := fun p mid => do
      match mid.entry with
      | "KALEIDOSCOPE" => return allCharacterPoolsUnlocked p
      | "SCROLL_BOXES" =>
          let pool ← vanillaClassRewardCards lookupCardDef p p.characterId
          return pool.countP (·.2 == .common) ≥ 4 && pool.countP (·.2 == .uncommon) ≥ 2
      | _ =>
          unless (vanillaRunRelicRegistry mid).rarity == some .ancient do
            throw s!"unknown starting relic: {mid.entry}"
          return true
  , classRewardCards := vanillaClassRewardCards lookupCardDef
  , combatPotionPool := vanillaCombatPotionPool
  , outOfCombatPotionPool := vanillaOutOfCombatPotionPool
  , cardEffect := vanillaCardEffect
  , potionEffect := lookupVanillaPotion
  , monsterBlueprint := lookupVanillaMonster
  , runRelic := vanillaRunRelicRegistry
  , eventSpec := vanillaEventRegistry
  , isRelicTradable := vanillaIsRelicTradable
  , isRelicAllowedInShops := vanillaIsRelicAllowedInShops
  , curseModifierPool := vanillaCurseModifierPool }

private def approximateCardEffect (card : CardInstance) : Option CardPlaySpec :=
  if card.cardType == .attack && Dec.zero < card.baseDamage then
    some { effect := EffectM.dealDamage .chosenTarget card.baseDamage }
  else if card.gainsBlock && Dec.zero < card.baseBlock then
    some { effect := EffectM.gainBlock .self card.baseBlock }
  else none

/-- Opt in to damage/block approximations from explicit card instance data. -/
def exploratoryVanillaEffectEnv : EffectEnv :=
  { vanillaEffectEnv with cardEffect := fun card =>
      (vanillaCardEffect card).orElse fun _ => approximateCardEffect card }

/-- Fixed relic grants must resolve to executable special cards, including explicit empty plays. -/
theorem relicDeckGrants_modeled :
    eventAncientRunEntries.all (fun (_, b) => match b.pickup with
      | .grantDeckCards id count _ => count > 0 && specialCards.any (fun d => d.id == id && d.onPlay.isSome)
      | _ => true) = true := by
  decide

/-- An in-place victory replacement may not silently skip a pickup program. -/
theorem victoryReplacements_modeled :
    eventAncientRunEntries.all (fun (_, b) => match b.replaceOnVictory with
      | some (_, n, mid) => n > 0 && eventAncientRunEntries.any (fun (id, next) =>
          mid == ModelId.mkRelic id && next.rarity.isSome && next.pickup == .none)
      | none => true) = true := by
  decide

set_option maxRecDepth 4096 in
/-- Both the personal and shared reward bags must be claimable, including wax
    drops and the direct pickups in Large Capsule. Shops use a different pool. -/
theorem allRewardRelics_obtainable :
    (sharedRelicPoolRows ++ allCharacterPoolData.flatMap (·.relicPoolRows)).all (fun row =>
      ![RelicRarity.common, .uncommon, .rare].contains row.2.1 || (runRelicEntries.lookup row.1).any (fun b =>
        b.rarity == some row.2.1 && b.modeledInStandardReward && b.modeledInStandardRoom)) = true := by
  decide

set_option maxRecDepth 4096 in
/-- All shop-exclusive entries can be picked up without disabling the rest of the shop. -/
theorem allShopRelics_obtainable :
    (sharedRelicPoolRows ++ allCharacterPoolData.flatMap (·.relicPoolRows)).all (fun row =>
      row.2.1 != .shop || (runRelicEntries.lookup row.1).any (fun b =>
        b.rarity == some .shop && b.modeledInStandardReward && b.modeledInStandardRoom)) = true := by
  decide

end Sts2Model.Content
