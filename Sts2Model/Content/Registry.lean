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
import Sts2Model.Content.Powers.Wave6Pools
import Sts2Model.Catalog.Verify

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Combat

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

private def corePowerIds : List String :=
  [ "STRENGTH_POWER", "DEXTERITY_POWER", "VULNERABLE_POWER", "WEAK_POWER", "SHRINK_POWER", "FRAIL_POWER"
  , "INTANGIBLE_POWER", "ARTIFACT_POWER", "BUFFER_POWER", "BARRICADE_POWER", "BURROWED_POWER", "SANDPIT_POWER"
  , "BLUR_POWER", "POISON_POWER", "NOXIOUS_FUMES_POWER", "ENVENOM_POWER", "CONCOCT_POWER", "DOOM_POWER", "THORNS_POWER"
  , "PLATING_POWER", "RITUAL_POWER", "ACCURACY_POWER", "FOCUS_POWER", "MINION_POWER", "REATTACH_POWER"
  , "NO_ENERGY_GAIN_POWER", "NO_DRAW_POWER", "CONFUSED_POWER" ]

private def combatPowerIds : List String :=
  [ "VIGOR_POWER", "GIGANTIFICATION_POWER", "SKITTISH_POWER", "SUCK_POWER", "PAINFUL_STABS_POWER", "CONQUEROR_POWER"
  , "DOUBLE_DAMAGE_POWER", "SHADOW_STEP_POWER", "SLIPPERY_POWER", "MACHINE_LEARNING_POWER", "SENTRY_MODE_POWER"
  , "DRAW_CARDS_NEXT_TURN_POWER", "CLARITY_POWER", "SUMMON_NEXT_TURN_POWER", "HIBERNATE_POWER", "LOOP_POWER"
  , "RETAIN_HAND_POWER", "WELL_LAID_PLANS_POWER", "BLOCK_NEXT_TURN_POWER", "SELF_FORMING_CLAY_POWER", "DEMESNE_POWER"
  , "PYRE_POWER", "SPINNER_POWER", "ENERGY_NEXT_TURN_POWER", "STAR_NEXT_TURN_POWER", "BLACK_HOLE_POWER"
  , "DUPLICATION_POWER", "BURST_POWER", "ONE_TWO_PUNCH_POWER", "KI_VERSE_POWER", "SIGNAL_BOOST_POWER", "ECHO_FORM_POWER"
  , "TAG_TEAM_POWER", "AFTERIMAGE_POWER", "ENRAGE_POWER", "MASTER_PLANNER_POWER", "SNEAKY_POWER", "REBOUND_POWER"
  , "CORRUPTION_POWER", "RADIANCE_POWER", "LIGHTNING_ROD_POWER", "ARSENAL_POWER", "PILLAR_OF_CREATION_POWER"
  , "SMOKESTACK_POWER", "ALL_IS_WELL_POWER", "THUNDER_POWER", "FEEL_NO_PAIN_POWER", "DARK_EMBRACE_POWER"
  , "SPEEDSTER_POWER", "CORROSIVE_WAVE_POWER", "AUTOMATION_POWER", "CACOPHONY_POWER", "PANACHE_POWER"
  , "WITHERING_PRESENCE_POWER", "CRIMSON_MANTLE_POWER", "INFERNO_POWER", "THE_BOMB_POWER", "TORIC_TOUGHNESS_POWER"
  , "MONOLOGUE_POWER", "VOID_FORM_POWER", "ONE_FOR_ALL_POWER", "IMITATION_LEARNING_POWER", "MAYHEM_POWER"
  , "STAMPEDE_POWER", "SIMPLETON_POWER", "CURIOUS_POWER", "IMPROVEMENT_POWER", "EXTRA_TURN_POWER", "TERRITORIAL_POWER"
  , "SLOW_POWER", "RINGING_POWER", "PLOW_POWER", "INFESTED_POWER", "ILLUSION_POWER", "WUPPYS_LOYALTY_POWER"
  , "GOD_BYRD_POWER" ]

private def characterPowerIds : List String :=
  [ "DIE_FOR_YOU_POWER", "SIC_EM_POWER", "NECRO_MASTERY_POWER", "HAUNT_POWER", "DEVOUR_LIFE_POWER", "HANG_POWER"
  , "CHILD_OF_THE_STARS_POWER", "STRETCH_POWER", "IMPALED_POWER", "COVERING_FIRE_POWER", "EXPLOSIVE_ARROWS_POWER"
  , "YAH_POWER", "AIM_POWER", "QUIETUS_POWER", "HONING_POWER", "DISLIKE_YOU_POWER", "FREE_CARD_POWER", "FREE_SKILL_POWER"
  , "NIGHTMARE_POWER", "THE_HUNT_POWER", "FLANKING_POWER", "INFINITE_BLADES_POWER", "PHANTOM_BLADES_POWER"
  , "SERPENT_FORM_POWER", "SHADOWMELD_POWER", "STRANGLE_POWER", "TOOLS_OF_THE_TRADE_POWER", "TRACKING_POWER"
  , "WRAITH_FORM_POWER", "TUNE_POWER", "LOST_LUTE_POWER", "VIOLENT_CHORD_POWER", "LULLABY_POWER", "ENNUI_POWER"
  , "MYTHIC_FORM_POWER", "SHOW_OFF_POWER", "CONDUCTORS_BATON_POWER" ]

private def hivePowerIds : List String :=
  [ "AMNESIA_POWER", "BACK_ATTACK_LEFT_POWER", "BACK_ATTACK_RIGHT_POWER", "CRAB_RAGE_POWER", "CURL_UP_POWER"
  , "DISINTEGRATION_POWER", "ESCAPE_ARTIST_POWER", "FLUTTER_POWER", "HARD_TO_KILL_POWER", "HATCH_POWER"
  , "IMBALANCED_POWER", "MIND_ROT_POWER", "PERSONAL_HIVE_POWER", "SLOTH_POWER", "SLUMBER_POWER", "SURROUNDED_POWER"
  , "SWIPE_POWER", "TAINTED_POWER", "TENDER_POWER", "VITAL_SPARK_POWER", "WASTE_AWAY_POWER" ]

private def underdocksPowerIds : List String :=
  [ "ASLEEP_POWER", "HARDENED_SHELL_POWER", "HEIST_POWER", "RAVENOUS_POWER", "SHRIEK_POWER", "SMOGGY_POWER"
  , "STEAM_ERUPTION_POWER", "SURPRISE_POWER" ]

private def gloryPowerIds : List String :=
  [ "ADAPTABLE_POWER", "BATTLEWORN_DUMMY_TIME_LIMIT_POWER", "HIGH_VOLTAGE_POWER", "NEMESIS_POWER", "PAPER_CUTS_POWER"
  , "POSSESS_SPEED_POWER", "POSSESS_STRENGTH_POWER", "RAMPART_POWER", "SOAR_POWER", "STOCK_POWER"
  , "CHAINS_OF_BINDING_POWER", "DAMPEN_POWER", "GALVANIC_POWER", "HEX_POWER" ]

private def temporaryPowerIds : List String :=
  [ "ANTICIPATE_POWER", "CHO_BARBS_POWER", "COORDINATE_POWER", "CRUSH_UNDER_POWER", "DARK_SHACKLES_POWER"
  , "DYING_STAR_POWER", "ENFEEBLING_TOUCH_POWER", "FADE_POWER", "FEEDING_FRENZY_POWER", "FLEX_POTION_POWER"
  , "FOCUSED_STRIKE_POWER", "HELICAL_DART_POWER", "HOTFIX_POWER", "HYPERBEAM_FOCUS_DOWN_POWER", "MANGLE_POWER"
  , "MONARCHS_GAZE_STRENGTH_DOWN_POWER", "PIERCING_WAIL_POWER", "REPTILE_TRINKET_POWER", "SETUP_STRIKE_POWER"
  , "SHACKLING_POTION_POWER", "SPEED_POTION_POWER", "SYNCHRONIZE_POWER" ]

private theorem corePowerEntries_ids : corePowerEntries.map Prod.fst = corePowerIds := rfl
private theorem combatPowerEntries_ids : combatPowerEntries.map Prod.fst = combatPowerIds := rfl
private theorem characterPowerEntries_ids : characterPowerEntries.map Prod.fst = characterPowerIds := rfl
private theorem hivePowerEntries_ids : hivePowerEntries.map Prod.fst = hivePowerIds := rfl
private theorem underdocksPowerEntries_ids : underdocksPowerEntries.map Prod.fst = underdocksPowerIds := rfl
private theorem gloryPowerEntries_ids : gloryPowerEntries.map Prod.fst = gloryPowerIds := rfl

private theorem temporaryPowerIds_all_linked :
    temporaryPowerIds.all (fun id => (Sts2Model.Catalog.temporaryPowerLink id).isSome) = true := by
  decide

def powerEntries : List (String × (CombatState → HookBehavior)) :=
  corePowerEntries ++ combatPowerEntries ++ characterPowerEntries ++ hivePowerEntries ++ underdocksPowerEntries ++ gloryPowerEntries ++
    wave6CorePowerEntries ++ wave6CombatPowerEntries ++ wave6CardFlowPowerEntries ++ wave6PoolPowerEntries lookupCardDef

private def allPowerEntryIds : List String :=
  corePowerIds ++ combatPowerIds ++ characterPowerIds ++ hivePowerIds ++ underdocksPowerIds ++ gloryPowerIds ++
    wave6CorePowerIds ++ wave6CombatPowerIds ++ wave6CardFlowPowerIds ++ wave6PoolPowerIds

private theorem powerEntries_ids_eq : powerEntries.map Prod.fst = allPowerEntryIds := by
  simp only [powerEntries, allPowerEntryIds, List.map_append,
    corePowerEntries_ids, combatPowerEntries_ids, characterPowerEntries_ids,
    hivePowerEntries_ids, underdocksPowerEntries_ids, gloryPowerEntries_ids,
    wave6CorePowerEntries_ids, wave6CombatPowerEntries_ids,
    wave6CardFlowPowerEntries_ids, wave6PoolPowerEntries_ids]

private def mergeStrGo (x : String) (recXs : List String → List String) : List String → List String
  | [] => x :: recXs []
  | y :: ys =>
      if x ≤ y then x :: recXs (y :: ys)
      else y :: mergeStrGo x recXs ys

private def mergeStr : List String → List String → List String
  | [], ys => ys
  | x :: xs, ys => mergeStrGo x (mergeStr xs) ys

private theorem mergeStrGo_perm (x : String) (xs : List String)
    (hRec : ∀ ys, (mergeStr xs ys).Perm (xs ++ ys)) :
    ∀ ys, (mergeStrGo x (mergeStr xs) ys).Perm (x :: (xs ++ ys))
  | [] => List.Perm.cons x (hRec [])
  | y :: ys => by
      unfold mergeStrGo
      split
      · exact List.Perm.cons x (hRec (y :: ys))
      · exact (List.Perm.cons y (mergeStrGo_perm x xs hRec ys)).trans
          (List.perm_middle (l₁ := x :: xs) (a := y) (l₂ := ys)).symm

private theorem mergeStr_perm : ∀ xs ys, (mergeStr xs ys).Perm (xs ++ ys)
  | [], ys => List.Perm.refl ys
  | x :: xs, ys => mergeStrGo_perm x xs (mergeStr_perm xs) ys

private def mergeSortStrFuel : Nat → List String → List String
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | k + 1, xs =>
      let mid := xs.length / 2
      mergeStr (mergeSortStrFuel k (xs.take mid)) (mergeSortStrFuel k (xs.drop mid))

private theorem mergeSortStrFuel_perm : ∀ k xs, (mergeSortStrFuel k xs).Perm xs
  | 0, _ => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [_] => List.Perm.refl _
  | k + 1, a :: b :: rest => by
      unfold mergeSortStrFuel
      dsimp only
      have h1 := mergeStr_perm
        (mergeSortStrFuel k ((a :: b :: rest).take ((a :: b :: rest).length / 2)))
        (mergeSortStrFuel k ((a :: b :: rest).drop ((a :: b :: rest).length / 2)))
      have h2 := List.Perm.append
        (mergeSortStrFuel_perm k ((a :: b :: rest).take ((a :: b :: rest).length / 2)))
        (mergeSortStrFuel_perm k ((a :: b :: rest).drop ((a :: b :: rest).length / 2)))
      have h12 := h1.trans h2
      rw [List.take_append_drop] at h12
      exact h12

set_option maxRecDepth 4096 in
private theorem powerIds_sorted_eq_catalog :
    mergeSortStrFuel 9 (allPowerEntryIds ++ temporaryPowerIds) =
      Sts2Model.Catalog.allPowers.map (·.id) := by
  decide

theorem powerEntries_length : powerEntries.length = 282 := by
  rw [← List.length_map Prod.fst, powerEntries_ids_eq]
  simp only [allPowerEntryIds, List.length_append]
  rfl

/-- Pure-kernel 1:1 bijection witness: all 304 vanilla `Catalog.allPowers` are partitioned
    exact 1:1 between `powerEntries` (282) and `Temporary.lean` (22). Zero `native_decide`. -/
theorem allCatalogPowers_perm :
    (powerEntries.map Prod.fst ++ temporaryPowerIds).Perm (Sts2Model.Catalog.allPowers.map (·.id)) := by
  rw [powerEntries_ids_eq]
  have h := mergeSortStrFuel_perm 9 (allPowerEntryIds ++ temporaryPowerIds)
  rw [powerIds_sorted_eq_catalog] at h
  exact h.symm

theorem powerEntries_nodup : (powerEntries.map Prod.fst).Nodup := by
  have hAll : (powerEntries.map Prod.fst ++ temporaryPowerIds).Nodup :=
    allCatalogPowers_perm.nodup_iff.mpr Sts2Model.Catalog.allPowers_nodup
  exact (List.nodup_append.mp hAll).1

private theorem nodup_append_of_check {xs ys : List String}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hdisj : xs.all (fun x => !ys.contains x) = true) : (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨hx, hy, ?_⟩
  intro a ha b hb hab
  subst hab
  have h := List.all_eq_true.mp hdisj a ha
  simp at h
  exact h hb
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

def multiplayerScalingId : ModelId := ⟨"RUN", "MULTIPLAYER_SCALING_MODEL"⟩

/-- DominionModel.AfterRoomEntered applies the initial batch before monster setup.
    AfterCreatureAddedToCombat is a separate notification for later summons. -/
private def enemyDominion (entry : String) (amount : CombatState → Nat)
    (summonAmount : CombatState → Creature → Option Nat) : HookBehavior :=
  let power := mkGenPower entry .buff .counter .none (entry == "STRENGTH_POWER")
  { afterCombatRoomEntered := fun _ cs => cs.enemies.map fun c =>
      .applyPowerById c.id power.modelId (amount cs) .buff power.allowNegative none
    afterCreatureAddedToCombat := fun _ cs c =>
      if c.side != .enemy then [] else
      (summonAmount cs c).toList.map fun n => .applyPower c.id power (Dec.ofNat n) none }

private def playerDominion (powers : List (String × Int × PowerStackType)) : HookBehavior :=
  { afterCombatRoomEntered := fun _ cs =>
      powers.flatMap fun (entry,n,stack) => cs.players.map fun p =>
        .applyPowerById p.creatureId (ModelId.mkPower entry) n .debuff false none false stack }

private def explosiveAmount (cs : CombatState) : Nat :=
  if cs.encounterSize > 1 then 3 else if cs.encounterIsWeak then 4
  else if cs.roomType == .elite then 7 else 5

def dominionBehavior : String → Option HookBehavior
  | "KNOWLEDGE_DEMON_DOMINION" => some knowledgeDemonDominionBehavior
  | "CEREMONIAL_BEAST_DOMINION" => some (enemyDominion "RITUAL_POWER" (fun _ => 1) (fun _ _ => some 1))
  | "TEST_SUBJECT_DOMINION" => some (enemyDominion "STRENGTH_POWER" (fun _ => 3) (fun _ _ => some 3))
  | "KAISER_CRAB_DOMINION" => some (enemyDominion "PLATING_POWER" (fun _ => 7) (fun _ _ => some 7))
  | "VANTOM_DOMINION" => some (enemyDominion "SLIPPERY_POWER"
      (fun cs => if cs.roomType == .elite then 2 else 1) (fun _ _ => some 1))
  | "WATERFALL_GIANT_DOMINION" => some (enemyDominion "EXPLOSIVE_POWER" explosiveAmount
      (fun cs c => if c.hasPower (ModelId.mkPower "MINION_POWER") then none else some (explosiveAmount cs)))
  | "SOUL_FYSH_DOMINION" => some {
      beforeCombatStartPile := fun _ cs =>
        cs.players.map fun p => .generateCards p.playerId "BECKON" .draw .random 1 (some p.playerId) }
  | "KIN_DOMINION" => some (playerDominion [("WEAK_POWER",2,.counter),("FRAIL_POWER",2,.counter)])
  | "QUEEN_DOMINION" => some (playerDominion [("YOU_ARE_MINE_POWER",3,.single)])
  | "AEONGLASS_DOMINION" => some (playerDominion [("AEONGLASS_DOMINION_POWER",1,.counter)])
  | "INSATIABLE_DOMINION" => some (playerDominion [("INSATIABLE_DOMINION_POWER",1,.counter)])
  | "LAGAVULIN_MATRIARCH_DOMINION" => some (playerDominion [("LAGAVULIN_MATRIARCH_DOMINION_POWER",1,.single)])
  | _ => none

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
  else if mid == multiplayerScalingId then
    { modifyBlockMultiplicative := fun _ target _ props _ _ => cs.blockScale target props }
  else if mid.category == ModelCategory.dominion.slug then
    (dominionBehavior mid.entry).getD HookBehavior.neutral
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

/-- Pure-kernel proof that all 304 vanilla `Catalog.allPowers` are modeled in
    `powerEntries` (282) or `Temporary.lean` (22). Zero `native_decide`. -/
theorem allCatalogPowers_modeled :
    ∀ p ∈ Sts2Model.Catalog.allPowers,
      p.id ∈ powerEntries.map Prod.fst ∨ (lookupTemporaryPower p.id).isSome = true := by
  intro p hp
  have hmem : p.id ∈ powerEntries.map Prod.fst ++ temporaryPowerIds :=
    allCatalogPowers_perm.mem_iff.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases List.mem_append.mp hmem with hEntry | hTemp
  · exact Or.inl hEntry
  · right
    have hlink := List.all_eq_true.mp temporaryPowerIds_all_linked p.id hTemp
    simpa [lookupTemporaryPower, Option.isSome_map] using hlink

end Sts2Model.Content
