/-
  Native character/colorless card pools and character/shared combat potion pools
  in exact C# declaration order, plus `GetUnlockedCards` / `FilterForCombat` helpers.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.CardPools/*.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.PotionPools/*.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Factories/{CardFactory,PotionFactory}.cs`
-/
import Std.Data.HashSet.Basic
import Sts2Model.Content.Types

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Combat

def ironcladPoolCardIds : List String :=
  [ "AGGRESSION", "ANGER", "ARMAMENTS", "ASHEN_STRIKE", "BARRICADE"
  , "BASH", "BATTLE_TRANCE", "BLAZE", "BLOOD_WALL", "BLOODLETTING"
  , "BLUDGEON", "BODY_SLAM", "BRAND", "BREAK", "BREAKTHROUGH"
  , "BULLY", "BURNING_PACT", "CASCADE", "CINDER", "COLOSSUS"
  , "CONFLAGRATION", "CORRUPTION", "CRIMSON_MANTLE", "CRUELTY", "DARK_EMBRACE"
  , "DEFEND_IRONCLAD", "DEMON_FORM", "DEMONIC_SHIELD", "DISMANTLE", "DOMINATE"
  , "DRUM_OF_BATTLE", "EVIL_EYE", "EXPECT_A_FIGHT", "FEED", "FEEL_NO_PAIN"
  , "FIEND_FIRE", "FIGHT_ME", "FLAME_BARRIER", "FORGOTTEN_RITUAL", "HAVOC"
  , "HEADBUTT", "HELLRAISER", "HEMOKINESIS", "HOWL_FROM_BEYOND", "IMPERVIOUS"
  , "INFERNAL_BLADE", "INFERNO", "INFLAME", "IRON_WAVE", "JUGGERNAUT"
  , "JUGGLING", "MANGLE", "MIDNIGHT", "MOLTEN_FIST", "NOT_YET"
  , "OFFERING", "ONE_TWO_PUNCH", "OUTRAGE", "PACTS_END", "PERFECTED_STRIKE"
  , "PILLAGE", "POMMEL_STRIKE", "PRIMAL_FORCE", "PYRE", "RAGE"
  , "RAMPAGE", "RUPTURE", "SECOND_WIND", "SETUP_STRIKE", "SHRUG_IT_OFF"
  , "SPITE", "STAMPEDE", "STOKE", "STOMP", "STONE_ARMOR"
  , "STRIKE_IRONCLAD", "SWORD_BOOMERANG", "TANK", "TAUNT", "TEAR_ASUNDER"
  , "THRASH", "THUNDERCLAP", "TREMBLE", "TRUE_GRIT", "TWIN_STRIKE"
  , "UNMOVABLE", "UNRELENTING", "UPPERCUT", "VICIOUS", "WHIRLWIND" ]

def silentPoolCardIds : List String :=
  [ "ABRASIVE", "ACCELERANT", "ACCURACY", "ACROBATICS", "ADRENALINE"
  , "AFTERIMAGE", "ANTICIPATE", "ASSASSINATE", "BACKFLIP", "BACKSTAB"
  , "BLADE_OF_INK", "BLADE_DANCE", "BLADE_SYMPHONY", "BLUR", "BOUNCING_FLASK"
  , "BUBBLE_BUBBLE", "BULLET_TIME", "BURST", "CALCULATED_GAMBLE", "CLOAK_AND_DAGGER"
  , "CORROSIVE_WAVE", "CONCOCT", "DAGGER_SPRAY", "DAGGER_THROW", "DASH"
  , "DEADLY_POISON", "DEFEND_SILENT", "DEFLECT", "DODGE_AND_ROLL", "ECHOING_SLASH"
  , "ENVENOM", "ESCAPE_PLAN", "EXPERTISE", "EXPOSE", "FADE"
  , "FAN_OF_KNIVES", "FINISHER", "FLANKING", "FLECHETTES", "FLICK_FLACK"
  , "SIDESTEP", "FOOTWORK", "GRAND_FINALE", "HAND_TRICK", "HAZE"
  , "HIDDEN_DAGGERS", "INFINITE_BLADES", "KNIFE_TRAP", "LEADING_STRIKE", "LEG_SWEEP"
  , "MALAISE", "MASTER_PLANNER", "MEMENTO_MORI", "MIRAGE", "MURDER"
  , "NEUTRALIZE", "NIGHTMARE", "NOXIOUS_FUMES", "OUTBREAK", "PHANTOM_BLADES"
  , "PIERCING_WAIL", "PINPOINT", "POISONED_STAB", "POUNCE", "PRECISE_CUT"
  , "PREDATOR", "PREPARED", "REFLEX", "RICOCHET", "SERPENT_FORM"
  , "SHADOW_STEP", "SHADOWMELD", "SKEWER", "SLICE", "SNAKEBITE"
  , "SNEAKY", "SPEEDSTER", "STORM_OF_STEEL", "STRANGLE", "STRIKE_SILENT"
  , "SUCKER_PUNCH", "SUPPRESS", "SURVIVOR", "TACTICIAN", "THE_HUNT"
  , "TOOLS_OF_THE_TRADE", "TRACKING", "UNTOUCHABLE", "UP_MY_SLEEVE", "WELL_LAID_PLANS"
  , "WRAITH_FORM" ]

def defectPoolCardIds : List String :=
  [ "ADAPTIVE_STRIKE", "ALL_FOR_ONE", "BALL_LIGHTNING", "BARRAGE", "BEAM_CELL"
  , "BIASED_COGNITION", "BOOST_AWAY", "BOOT_SEQUENCE", "BUFFER", "BULK_UP"
  , "CAPACITOR", "CHAOS", "CHARGE_BATTERY", "CHILL", "CLAW"
  , "COLD_SNAP", "COMPACT", "COMPILE_DRIVER", "CONSUMING_SHADOW", "COOLANT"
  , "COOLHEADED", "CREATIVE_AI", "DARKNESS", "DEFEND_DEFECT", "DEFRAGMENT"
  , "DOUBLE_ENERGY", "DUALCAST", "ECHO_FORM", "ENERGY_SURGE", "FERAL"
  , "FIGHT_THROUGH", "FLAK_CANNON", "FOCUSED_STRIKE", "FTL", "FUSION"
  , "GENETIC_ALGORITHM", "GLACIER", "GLASSWORK", "GO_FOR_THE_EYES", "GUNK_UP"
  , "HAILSTORM", "HELIX_DRILL", "HIBERNATE", "HOLOGRAM", "HOTFIX"
  , "HYPERBEAM", "ICE_LANCE", "IGNITION", "IMITATION_LEARNING", "ITERATION"
  , "LEAP", "LIGHTNING_ROD", "LOOP", "MACHINE_LEARNING", "METEOR_STRIKE"
  , "MODDED", "MOMENTUM_STRIKE", "MULTI_CAST", "NULL", "ONE_FOR_ALL"
  , "OVERCLOCK", "QUADCAST", "RAINBOW", "REBOOT", "REFRACT"
  , "ROCKET_PUNCH", "SCAVENGE", "SCRAPE", "SHADOW_SHIELD", "SHATTER"
  , "SIGNAL_BOOST", "SKIM", "SMOKESTACK", "SPINNER", "STORM"
  , "STRIKE_DEFECT", "SUBROUTINE", "SUNDER", "SUPERCRITICAL", "SWEEPING_BEAM"
  , "SYNCHRONIZE", "SYNTHESIS", "TEMPEST", "TESLA_COIL", "THUNDER"
  , "TRASH_TO_TREASURE", "TURBO", "UPROAR", "VOLTAIC", "WHITE_NOISE"
  , "ZAP" ]

def necrobinderPoolCardIds : List String :=
  [ "AFTERLIFE", "BANSHEES_CRY", "BLIGHT_STRIKE", "BODYGUARD", "BONE_SHARDS"
  , "BORROWED_TIME", "BURY", "CACOPHONY", "CALCIFY", "CALL_OF_THE_VOID"
  , "CAPTURE_SPIRIT", "CLEANSE", "COUNTDOWN", "DANSE_MACABRE", "DEATH_MARCH"
  , "DEATHBRINGER", "DEATHS_DOOR", "DEBILITATE", "DEFEND_NECROBINDER", "DEFILE"
  , "DEFY", "DELAY", "DEMESNE", "DEVOUR_LIFE", "DIRGE"
  , "DRAIN_POWER", "DREDGE", "EIDOLON", "END_OF_DAYS", "ENFEEBLING_TOUCH"
  , "ERADICATE", "FEAR", "FETCH", "FLATTEN", "FORBIDDEN_GRIMOIRE"
  , "FRIENDSHIP", "GLIMPSE_BEYOND", "GRAVE_WARDEN", "GRAVEBLAST", "HANG"
  , "HAUNT", "HIGH_FIVE", "INVOKE", "LEGION_OF_BONE", "LETHALITY"
  , "MELANCHOLY", "MISERY", "NECRO_MASTERY", "NEGATIVE_PULSE", "NEUROSURGE"
  , "NO_ESCAPE", "OBLIVION", "PAGESTORM", "PARSE", "POKE"
  , "PROTECTOR", "PULL_AGGRO", "PULL_FROM_BELOW", "PUTREFY", "RATTLE"
  , "REANIMATE", "REAP", "REAPER_FORM", "REAVE", "RIGHT_HAND_HAND"
  , "SACRIFICE", "SCOURGE", "SCULPTING_STRIKE", "SEANCE", "SENTRY_MODE"
  , "SEVERANCE", "SHARED_FATE", "SHROUD", "SIC_EM", "SLEIGHT_OF_FLESH"
  , "SNAP", "SOUL_STORM", "SOULBOUND", "SOW", "SPIRIT_OF_ASH"
  , "SPUR", "SQUEEZE", "STRIKE_NECROBINDER", "THE_SCYTHE", "TIMES_UP"
  , "TRANSFIGURE", "UNDEATH", "UNDERWORLD", "UNLEASH", "VEILPIERCER"
  , "WISP" ]

def regentPoolCardIds : List String :=
  [ "ALIGNMENT", "ARSENAL", "ASTRAL_PULSE", "BEAT_INTO_SHAPE", "BEGONE"
  , "BIG_BANG", "BLACK_HOLE", "BOMBARDMENT", "BULWARK", "BUNDLE_OF_JOY"
  , "CELESTIAL_MIGHT", "CHARGE", "CHILD_OF_THE_STARS", "CLOAK_OF_STARS", "COLLISION_COURSE"
  , "COMET", "CONQUEROR", "CONSTELLATION", "CONVERGENCE", "COSMIC_INDIFFERENCE"
  , "CRASH_LANDING", "CRESCENT_SPEAR", "CRUSH_UNDER", "DECISIONS_DECISIONS", "DEFEND_REGENT"
  , "DEVASTATE", "DYING_STAR", "FALLING_STAR", "FOREGONE_CONCLUSION", "FURNACE"
  , "GAMMA_BLAST", "GATHER_LIGHT", "GENESIS", "GLIMMER", "GLITTERSTREAM"
  , "GLOW", "GUARDS", "GUIDING_STAR", "HAMMER_TIME", "HEAVENLY_DRILL"
  , "HEGEMONY", "HEIRLOOM_HAMMER", "HIDDEN_CACHE", "I_AM_INVINCIBLE", "KINGLY_KICK"
  , "KINGLY_PUNCH", "KNOCKOUT_BLOW", "KNOW_THY_PLACE", "LARGESSE", "LUNAR_BLAST"
  , "MAKE_IT_SO", "MANIFEST_AUTHORITY", "METEOR_SHOWER", "MONARCHS_GAZE", "MONOLOGUE"
  , "NEUTRON_AEGIS", "ORBIT", "PALE_BLUE_DOT", "PARRY", "PARTICLE_WALL"
  , "PATTER", "PHOTON_CUT", "PLOT", "PILLAR_OF_CREATION", "PROPHESIZE"
  , "QUASAR", "RADIATE", "REFINE_BLADE", "REFLECT", "RESONANCE"
  , "ROYAL_GAMBLE", "ROYALTIES", "SEEKING_EDGE", "SEVEN_STARS", "SHINING_STRIKE"
  , "SOLAR_STRIKE", "SPECTRUM_SHIFT", "SPOILS_OF_BATTLE", "STARDUST", "STRIKE_REGENT"
  , "SUMMON_FORTH", "SUPERMASSIVE", "SWORD_SAGE", "TERRAFORMING", "THE_SEALED_THRONE"
  , "THE_SMITH", "TUTOR", "TYRANNY", "VENERATE", "VOID_FORM"
  , "WROUGHT_IN_WAR" ]

def foolPoolCardIds : List String :=
  [ "ALL_IS_WELL", "ANGUISH", "ARCHERY", "ARROW_STAB", "BLOSSOM_SHOT"
  , "BLOT_OUT_THE_SKY", "BOUNCE", "BOW_SMACK", "BRACE", "BRIGHTEN_UP"
  , "CHO_BARBS", "CHO_CHORUS", "CHO_FIRM", "CHO_KI", "CHO_LIMBS"
  , "CHO_READY", "CODA", "COMPOST", "COVERING_FIRE", "DEEP_STRETCH"
  , "DEFEND_FOOL", "DISLIKE_YOU", "DIVINE_SHOT", "ECSTASY", "ENCORE"
  , "ENNUI", "ENRAPTURE", "ENSEMBLE", "EPIC_RETRIEVAL", "EXPLOSIVE_ARROWS"
  , "FLORESCENCE", "GROWTH", "HARMONIC_SHIELD", "HEAVY_SHOT", "HIDDEN_ROOTS"
  , "HOBBLING_SHOT", "HONING", "JEST", "KI_CHANT", "KI_HOP"
  , "KI_REST", "KI_VERSE", "KI_WHIP", "LOCKED_IN", "FOOLISH_SHOT"
  , "LOST_LUTE", "LULLABY", "MELODIC_SHOT", "MOTIF", "MOURNING_BLOW"
  , "MYTHIC_FORM", "NAIL", "NOCK", "PUNCH_OF_JOY", "QUICK_SHOT"
  , "QUIETUS", "QUIVER", "RAIN_SHOT", "RAPID_SHOT", "RECALL"
  , "REPEAT_SHOT", "RHYTHM_STRIKE", "RUMMAGE", "SELF_DEPRECATE", "SERRATED_ARROWS"
  , "SHOW_OFF", "SIMPLETON", "SKY_SHOT", "SONG_PATH", "SORROWFUL_STRIKE"
  , "STEADY_CADENCE", "STRIKE_FOOL", "TIMBER", "TRICK_SHOT", "TUNE"
  , "UPROOT", "VIOLENT_CHORD", "VITRIOL", "WAH_BLAST", "WAH_CHO"
  , "WAH_CHO_KI", "WAH_HAMMER", "WAH_KI", "WAH_SYMPHONY", "WAH_SWEEP"
  , "WAH_TOUCH", "WHISTLING_ARROWS", "WREST", "YAH", "YOGA" ]

def colorlessPoolCardIds : List String :=
  [ "ALCHEMIZE", "ANOINTED", "AUTOMATION", "BEACON_OF_HOPE", "BEAT_DOWN"
  , "BELIEVE_IN_YOU", "BOLAS", "CALAMITY", "CATASTROPHE", "COORDINATE"
  , "DARK_SHACKLES", "DISCOVERY", "DRAMATIC_ENTRANCE", "ENTROPY", "EQUILIBRIUM"
  , "ETERNAL_ARMOR", "FASTEN", "FINESSE", "FISTICUFFS", "FLASH_OF_STEEL"
  , "GANG_UP", "GOLD_AXE", "HAND_OF_GREED", "HIDDEN_GEM", "HUDDLE_UP"
  , "IMPATIENCE", "INTERCEPT", "JACK_OF_ALL_TRADES", "JACKPOT", "KNOCKDOWN"
  , "LIFT", "MASTER_OF_STRATEGY", "MAYHEM", "MIMIC", "MIND_BLAST"
  , "MY_SHINIES", "NOSTALGIA", "OMNISLICE", "PANACHE", "PANIC_BUTTON"
  , "PREP_TIME", "PRODUCTION", "PROLONG", "PROWESS", "PURITY"
  , "RALLY", "REND", "RESTLESSNESS", "ROLLING_BOULDER", "SALVO"
  , "SCRAWL", "SECRET_TECHNIQUE", "SECRET_WEAPON", "SEEKER_STRIKE", "SHOCKWAVE"
  , "SPLASH", "STRATAGEM", "TAG_TEAM", "THE_BALL", "THE_BOMB"
  , "THE_GAMBIT", "THINKING_AHEAD", "THRUMMING_HATCHET", "ULTIMATE_DEFEND", "ULTIMATE_STRIKE"
  , "VOLLEY" ]

theorem ironcladPoolCardIds_length : ironcladPoolCardIds.length = 90 := by decide
theorem silentPoolCardIds_length : silentPoolCardIds.length = 91 := by decide
theorem defectPoolCardIds_length : defectPoolCardIds.length = 91 := by decide
theorem necrobinderPoolCardIds_length : necrobinderPoolCardIds.length = 91 := by decide
theorem regentPoolCardIds_length : regentPoolCardIds.length = 91 := by decide
theorem foolPoolCardIds_length : foolPoolCardIds.length = 90 := by decide
theorem colorlessPoolCardIds_length : colorlessPoolCardIds.length = 66 := by decide

private def characterCardPoolOrder : List String :=
  ["IRONCLAD", "SILENT", "REGENT", "NECROBINDER", "DEFECT", "FOOL"]

private def characterUnlockEpoch : String → Option String
  | "SILENT" => some "SILENT1_EPOCH"
  | "REGENT" => some "REGENT1_EPOCH"
  | "NECROBINDER" => some "NECROBINDER1_EPOCH"
  | "DEFECT" => some "DEFECT1_EPOCH"
  | "FOOL" => some "FOOL1_EPOCH"
  | _ => none

private def characterCardPoolByEntry : String → List String
  | "IRONCLAD" => ironcladPoolCardIds
  | "SILENT" => silentPoolCardIds
  | "DEFECT" => defectPoolCardIds
  | "NECROBINDER" => necrobinderPoolCardIds
  | "REGENT" => regentPoolCardIds
  | "FOOL" => foolPoolCardIds
  | _ => []

private def cardRequiredEpoch : String → Option String
  | "MOLTEN_FIST" | "CRUELTY" | "DOMINATE" => some "IRONCLAD2_EPOCH"
  | "CINDER" | "PACTS_END" | "DRUM_OF_BATTLE" => some "IRONCLAD5_EPOCH"
  | "BLOOD_WALL" | "TEAR_ASUNDER" | "INFERNO" => some "IRONCLAD7_EPOCH"
  | "SNAKEBITE" | "BUBBLE_BUBBLE" | "ACCELERANT" => some "SILENT2_EPOCH"
  | "REFLEX" | "MASTER_PLANNER" | "HAND_TRICK" => some "SILENT5_EPOCH"
  | "HIDDEN_DAGGERS" | "BLADE_OF_INK" | "PHANTOM_BLADES" => some "SILENT7_EPOCH"
  | "LOOP" | "NULL" | "CONSUMING_SHADOW" => some "DEFECT2_EPOCH"
  | "BARRAGE" | "FLAK_CANNON" | "SMOKESTACK" => some "DEFECT5_EPOCH"
  | "TURBO" | "SCAVENGE" | "HELIX_DRILL" => some "DEFECT7_EPOCH"
  | "SCOURGE" | "OBLIVION" | "COUNTDOWN" => some "NECROBINDER2_EPOCH"
  | "AFTERLIFE" | "SACRIFICE" | "CALCIFY" => some "NECROBINDER5_EPOCH"
  | "SCULPTING_STRIKE" | "VEILPIERCER" | "BANSHEES_CRY" => some "NECROBINDER7_EPOCH"
  | "SPOILS_OF_BATTLE" | "SWORD_SAGE" | "FURNACE" => some "REGENT2_EPOCH"
  | "BEGONE" | "ARSENAL" | "SUPERMASSIVE" => some "REGENT5_EPOCH"
  | "PATTER" | "HEAVENLY_DRILL" | "LUNAR_BLAST" => some "REGENT7_EPOCH"
  | "ARROW_STAB" | "QUIVER" | "BLOSSOM_SHOT" => some "FOOL2_EPOCH"
  | "WAH_TOUCH" | "KI_VERSE" | "CHO_LIMBS" => some "FOOL5_EPOCH"
  | "SORROWFUL_STRIKE" | "ENNUI" | "GROWTH" => some "FOOL7_EPOCH"
  | "AUTOMATION" | "ENTROPY" | "CATASTROPHE" => some "COLORLESS1_EPOCH"
  | "ETERNAL_ARMOR" | "JACKPOT" | "PREP_TIME" => some "COLORLESS2_EPOCH"
  | "REND" | "BEAT_DOWN" | "PROWESS" => some "COLORLESS3_EPOCH"
  | "ALCHEMIZE" | "NOSTALGIA" | "SCRAWL" => some "COLORLESS4_EPOCH"
  | "SPLASH" | "ANOINTED" | "CALAMITY" => some "COLORLESS5_EPOCH"
  | _ => none

private def multiplayerOnlyCardSet : Std.HashSet String :=
  Std.HashSet.ofList
    [ "BEACON_OF_HOPE", "BELIEVE_IN_YOU", "BLADE_SYMPHONY", "BLAZE", "CACOPHONY"
    , "COMPOST", "CONCOCT", "CONSTELLATION", "COORDINATE", "COVERING_FIRE"
    , "DEMONIC_SHIELD", "ENERGY_SURGE", "ENRAPTURE", "ENSEMBLE", "FADE"
    , "FLANKING", "GANG_UP", "GLIMPSE_BEYOND", "HAMMER_TIME", "HIBERNATE"
    , "HUDDLE_UP", "IGNITION", "IMITATION_LEARNING", "INTERCEPT", "KNOCKDOWN"
    , "LARGESSE", "LEGION_OF_BONE", "LIFT", "MIDNIGHT", "MIMIC"
    , "ONE_FOR_ALL", "OUTRAGE", "PLOT", "RALLY", "SELF_DEPRECATE"
    , "SNEAKY", "SOULBOUND", "TAG_TEAM", "TANK", "THE_BALL"
    , "TUTOR", "UNDERWORLD", "YOGA" ]

private def cannotBeGeneratedInCombatSet : Std.HashSet String :=
  Std.HashSet.ofList
    [ "ABUNDANCE", "ALCHEMIZE", "AMNESIA", "ASCENDERS_BANE", "DISINTEGRATION"
    , "EIDOLON", "FEED", "FRANTIC_ESCAPE", "HAND_OF_GREED", "HIDDEN_GEM"
    , "MIND_ROT", "MYTHIC_FORM", "NEOWS_FURY", "NIGHTMARE", "NOT_YET"
    , "ROYALTIES", "SADNESS", "SLOTH", "SOOT", "THE_HUNT"
    , "TRANSFIGURE", "WASTE_AWAY" ]

private def isEpochRevealed (owner : Player) (epoch : String) : Bool :=
  match owner.unlockedEpochIds with
  | none => true
  | some unlocked => unlocked.contains epoch

/-- `Kaleidoscope.IsAllowedAtNeow` requires all character pools, not all card epochs. -/
def allCharacterPoolsUnlocked (owner : Player) : Bool :=
  characterCardPoolOrder.all fun ch => (characterUnlockEpoch ch).all (isEpochRevealed owner)

private def getUnlockedPoolCards (owner : Player) (isMultiplayer : Bool) (cards : List String) :
    List String :=
  cards.filter fun entry =>
    (cardRequiredEpoch entry).all (isEpochRevealed owner) &&
      (isMultiplayer || !multiplayerOnlyCardSet.contains entry)

/-- UnlockState.cs:57–85,115: preserve ModelDb order before pool unions. -/
def unlockedClassIds (owner : Player) : List ModelId :=
  characterCardPoolOrder.filterMap fun entry =>
    if (characterUnlockEpoch entry).all (isEpochRevealed owner) then some (ModelId.mkCharacter entry)
    else none

/-- MassiveScroll.cs:24–33 preserves the character pool before colorless cards. -/
def multiplayerRewardCards (lookupDef : String → Option CardDef) (owner : Player) :
    Except String (List (String × CardRarity)) := do
  let id := owner.characterId
  unless id == ModelId.mkCharacter id.entry && characterCardPoolOrder.contains id.entry do
    throw s!"unknown character card pool: {id.entry}"
  let pool := getUnlockedPoolCards owner true (characterCardPoolByEntry id.entry ++ colorlessPoolCardIds)
  (pool.filter multiplayerOnlyCardSet.contains).mapM fun entry => do
    let some d := lookupDef entry | throw s!"unknown multiplayer card: {entry}"
    return (entry, d.rarity)

/-- Permanent rewards use the native solo pool, not FilterForCombat. -/
def vanillaClassRewardCards (lookupDef : String → Option CardDef) (owner : Player) (id : ModelId) :
    Except String (List (String × CardRarity)) := do
  unless id == ModelId.mkCharacter id.entry && characterCardPoolOrder.contains id.entry do
    throw s!"unknown character card pool: {id.entry}"
  let mut cards := []
  for entry in getUnlockedPoolCards owner false (characterCardPoolByEntry id.entry) do
    let some d := lookupDef entry | throw s!"unknown character reward card: {entry}"
    if d.rarity == .common || d.rarity == .uncommon || d.rarity == .rare then
      cards := (entry, d.rarity) :: cards
  return cards.reverse

private def matchesPoolFilter (lookupDef : String → Option CardDef) (filter : CombatCardPoolFilter)
    (entry : String) : Bool :=
  match filter with
  | .all => true
  | .cardType kind => (lookupDef entry).any (·.cardType == kind)
  | .hasTag tag => (lookupDef entry).any (·.tags.contains tag)
  | .hasAnyTag tags => (lookupDef entry).any fun d => d.tags.any tags.contains
  | .hasKeyword kw => (lookupDef entry).any (·.keywords.contains kw)
  | .zeroCanonicalEnergy => (lookupDef entry).any (fun d => d.baseCost == 0 && !d.costsX)
  | .excludeEntry excluded => entry != excluded

def vanillaCombatCardPool (lookupDef : String → Option CardDef) (kind : CombatCardPoolKind)
    (owner : Player) (isMultiplayer : Bool) (filter : CombatCardPoolFilter) : List String :=
  let raw : List String := match kind with
    | .character =>
        getUnlockedPoolCards owner isMultiplayer (characterCardPoolByEntry owner.characterId.entry)
    | .colorless =>
        getUnlockedPoolCards owner isMultiplayer colorlessPoolCardIds
    | .otherCharacters =>
        let unlockedChars := characterCardPoolOrder.filter fun ch =>
          (characterUnlockEpoch ch).all (isEpochRevealed owner)
        let pools :=
          if unlockedChars.length > 1 then unlockedChars.filter (· != owner.characterId.entry)
          else unlockedChars
        pools.flatMap fun ch => getUnlockedPoolCards owner isMultiplayer (characterCardPoolByEntry ch)
    | .allCharacters =>
        let unlockedChars := characterCardPoolOrder.filter fun ch =>
          (characterUnlockEpoch ch).all (isEpochRevealed owner)
        unlockedChars.flatMap fun ch => getUnlockedPoolCards owner isMultiplayer (characterCardPoolByEntry ch)
  let filtered := raw.filter fun entry =>
    matchesPoolFilter lookupDef filter entry &&
      !cannotBeGeneratedInCombatSet.contains entry &&
      (lookupDef entry).any fun d =>
        d.rarity != .basic && d.rarity != .ancient && d.rarity != .event
  filtered.eraseDups

private def characterPotionPoolByEntry : String → Option (String × List (String × PotionRarity))
  | "IRONCLAD" => some ("IRONCLAD4_EPOCH",
      [("BLOOD_POTION", .common), ("SOLDIERS_STEW", .rare), ("ASHWATER", .uncommon)])
  | "SILENT" => some ("SILENT4_EPOCH",
      [("POISON_POTION", .common), ("GHOST_IN_A_JAR", .rare), ("CUNNING_POTION", .uncommon)])
  | "DEFECT" => some ("DEFECT4_EPOCH",
      [("FOCUS_POTION", .common), ("ESSENCE_OF_DARKNESS", .rare), ("POTION_OF_CAPACITY", .uncommon)])
  | "NECROBINDER" => some ("NECROBINDER4_EPOCH",
      [("POTION_OF_DOOM", .common), ("POT_OF_GHOULS", .rare), ("BONE_BREW", .uncommon)])
  | "REGENT" => some ("REGENT4_EPOCH",
      [("STAR_POTION", .common), ("COSMIC_CONCOCTION", .rare), ("KINGS_COURAGE", .uncommon)])
  | "FOOL" => some ("FOOL4_EPOCH",
      [("PRECISION_POTION", .common), ("BOTTLED_SONG", .uncommon), ("CRYSTALLINE_EUPHORIA", .rare)])
  | _ => none

def sharedPotionPoolEntries : List (String × PotionRarity × Option String × Bool) :=
  [ ("ATTACK_POTION", .common, none, true)
  , ("BEETLE_JUICE", .rare, some "POTION1_EPOCH", true)
  , ("BLESSING_OF_THE_FORGE", .uncommon, none, true)
  , ("BLOCK_POTION", .common, none, true)
  , ("BOTTLED_POTENTIAL", .rare, none, true)
  , ("CLARITY", .uncommon, none, true)
  , ("COLORLESS_POTION", .common, none, true)
  , ("CURE_ALL", .uncommon, none, true)
  , ("DEXTERITY_POTION", .common, none, true)
  , ("DISTILLED_CHAOS", .rare, none, true)
  , ("DROPLET_OF_PRECOGNITION", .rare, some "POTION1_EPOCH", true)
  , ("DUPLICATOR", .uncommon, none, true)
  , ("ENERGY_POTION", .common, none, true)
  , ("ENTROPIC_BREW", .rare, none, true)
  , ("EXPLOSIVE_AMPOULE", .common, none, true)
  , ("FAIRY_IN_A_BOTTLE", .rare, none, false)
  , ("FIRE_POTION", .common, none, true)
  , ("FLEX_POTION", .common, none, true)
  , ("FORTIFIER", .uncommon, none, true)
  , ("FRUIT_JUICE", .rare, none, false)
  , ("FYSH_OIL", .uncommon, none, true)
  , ("GAMBLERS_BREW", .uncommon, none, true)
  , ("GIGANTIFICATION_POTION", .rare, none, true)
  , ("HEART_OF_IRON", .uncommon, none, true)
  , ("LIQUID_BRONZE", .uncommon, none, true)
  , ("LIQUID_MEMORIES", .rare, none, true)
  , ("LUCKY_TONIC", .rare, none, true)
  , ("MAZALETHS_GIFT", .rare, some "POTION1_EPOCH", true)
  , ("OROBIC_ACID", .rare, none, true)
  , ("POTION_OF_BINDING", .uncommon, none, true)
  , ("POWDERED_DEMISE", .uncommon, some "POTION2_EPOCH", true)
  , ("POWER_POTION", .common, none, true)
  , ("RADIANT_TINCTURE", .uncommon, none, true)
  , ("REGEN_POTION", .uncommon, none, false)
  , ("SHACKLING_POTION", .rare, none, true)
  , ("SHIP_IN_A_BOTTLE", .rare, some "POTION2_EPOCH", true)
  , ("SKILL_POTION", .common, none, true)
  , ("SNECKO_OIL", .rare, none, true)
  , ("SPEED_POTION", .common, none, true)
  , ("STABLE_SERUM", .uncommon, none, true)
  , ("STRENGTH_POTION", .common, none, true)
  , ("SWIFT_POTION", .common, none, true)
  , ("TOUCH_OF_INSANITY", .uncommon, some "POTION2_EPOCH", true)
  , ("VULNERABLE_POTION", .common, none, true)
  , ("WEAK_POTION", .common, none, true) ]

theorem sharedPotionPoolEntries_length : sharedPotionPoolEntries.length = 45 := by decide

theorem sharedCombatGeneratablePotions_length :
    (sharedPotionPoolEntries.filter (fun (_, _, _, canGen) => canGen)).length = 42 := by decide

def vanillaCombatPotionPool (owner : Player) : List (String × PotionRarity) :=
  let charPots := match characterPotionPoolByEntry owner.characterId.entry with
    | some (reqEpoch, pots) => if isEpochRevealed owner reqEpoch then pots else []
    | none => []
  let sharedPots := sharedPotionPoolEntries.filterMap fun (entry, rarity, reqEpoch, canGen) =>
    if canGen && reqEpoch.all (isEpochRevealed owner) then some (entry, rarity) else none
  charPots ++ sharedPots

def vanillaOutOfCombatPotionPool (owner : Player) : List (String × PotionRarity) :=
  let charPots := match characterPotionPoolByEntry owner.characterId.entry with
    | some (reqEpoch, pots) => if isEpochRevealed owner reqEpoch then pots else []
    | none => []
  let sharedPots := sharedPotionPoolEntries.filterMap fun (entry, rarity, reqEpoch, _) =>
    if reqEpoch.all (isEpochRevealed owner) then some (entry, rarity) else none
  charPots ++ sharedPots

/-- CurseCardPool.cs and StatusCardPool.cs in native GenerateAllCards order. -/
private def cursePoolCardIds :=
  ["ASCENDERS_BANE", "BAD_LUCK", "CLUMSY", "CURSE_OF_THE_BELL", "DEBT", "DECAY", "DOUBT",
   "ENTHRALLED", "FOLLY", "GREED", "GUILTY", "INJURY", "NORMALITY", "POOR_SLEEP", "REGRET",
   "SHAME", "SPORE_MIND", "WRITHE"]

private def statusPoolCardIds :=
  ["BECKON", "BURN", "DAZED", "DEBRIS", "FRANTIC_ESCAPE", "INFECTION", "WITHER", "SADNESS",
   "SLIMED", "SOOT", "TOXIC", "VOID", "WOUND"]

/-- CardFactory.cs:171–212 uses the original card's pool, including off-class cards.
    Permanent transformations do not apply CanBeGeneratedInCombat. -/
def vanillaTransformationPool (lookupDef : String → Option CardDef) (owner : Player)
    (original : CardInstance) : Except String (List String) := do
  let entry := original.modelId.entry
  let some src := lookupDef entry | throw s!"unknown transformation source: {entry}"
  let pool ←
    if src.cardType == .quest || [CardRarity.event, .ancient, .token].contains src.rarity then pure colorlessPoolCardIds
    else do
      let pools := [colorlessPoolCardIds, cursePoolCardIds, statusPoolCardIds] ++
        characterCardPoolOrder.map characterCardPoolByEntry
      let some pool := pools.find? (·.contains entry) | throw s!"unknown native pool for {entry}"
      pure pool
  let mut options := []
  for id in getUnlockedPoolCards owner false pool do
    let some card := lookupDef id | throw s!"unknown card in transformation pool: {id}"
    if id != entry && (src.rarity == .curse || src.rarity == .status ||
        [CardRarity.common, .uncommon, .rare].contains card.rarity) then
      options := id :: options
  return options.reverse

end Sts2Model.Content
