/-
  Kernel-verified Card catalog invariants (717 total, 717 modeled = 100%, 0 sorry, 0 native_decide).
-/
import Sts2Model.Core.SortedList
import Sts2Model.Content.Cards.Ironclad
import Sts2Model.Content.Cards.Silent
import Sts2Model.Content.Cards.Defect
import Sts2Model.Content.Cards.Necrobinder
import Sts2Model.Content.Cards.Regent
import Sts2Model.Content.Cards.Fool
import Sts2Model.Content.Cards.Colorless
import Sts2Model.Content.Cards.Tokens
import Sts2Model.Content.Cards.Special

namespace Sts2Model.Content

open Sts2Model.Core

private theorem ironcladCardsChunk0_len : ironcladCardsChunk0.length = 25 := rfl
private theorem ironcladCardsChunk1_len : ironcladCardsChunk1.length = 25 := rfl
private theorem ironcladCardsChunk2_len : ironcladCardsChunk2.length = 25 := rfl
private theorem ironcladCardsChunk3_len : ironcladCardsChunk3.length = 15 := rfl
theorem ironcladCards_length : ironcladCards.length = 90 := by
  simp only [ironcladCards, List.length_append, ironcladCardsChunk0_len, ironcladCardsChunk1_len, ironcladCardsChunk2_len, ironcladCardsChunk3_len]

private theorem silentCardsChunk0_len : silentCardsChunk0.length = 25 := rfl
private theorem silentCardsChunk1_len : silentCardsChunk1.length = 25 := rfl
private theorem silentCardsChunk2_len : silentCardsChunk2.length = 25 := rfl
private theorem silentCardsChunk3_len : silentCardsChunk3.length = 16 := rfl
theorem silentCards_length : silentCards.length = 91 := by
  simp only [silentCards, List.length_append, silentCardsChunk0_len, silentCardsChunk1_len, silentCardsChunk2_len, silentCardsChunk3_len]

private theorem defectCardsChunk0_len : defectCardsChunk0.length = 25 := rfl
private theorem defectCardsChunk1_len : defectCardsChunk1.length = 25 := rfl
private theorem defectCardsChunk2_len : defectCardsChunk2.length = 25 := rfl
private theorem defectCardsChunk3_len : defectCardsChunk3.length = 16 := rfl
theorem defectCards_length : defectCards.length = 91 := by
  simp only [defectCards, List.length_append, defectCardsChunk0_len, defectCardsChunk1_len, defectCardsChunk2_len, defectCardsChunk3_len]

private theorem necrobinderCardsChunk0_len : necrobinderCardsChunk0.length = 25 := rfl
private theorem necrobinderCardsChunk1_len : necrobinderCardsChunk1.length = 25 := rfl
private theorem necrobinderCardsChunk2_len : necrobinderCardsChunk2.length = 25 := rfl
private theorem necrobinderCardsChunk3_len : necrobinderCardsChunk3.length = 16 := rfl
theorem necrobinderCards_length : necrobinderCards.length = 91 := by
  simp only [necrobinderCards, List.length_append, necrobinderCardsChunk0_len, necrobinderCardsChunk1_len, necrobinderCardsChunk2_len, necrobinderCardsChunk3_len]

private theorem regentCardsChunk0_len : regentCardsChunk0.length = 25 := rfl
private theorem regentCardsChunk1_len : regentCardsChunk1.length = 25 := rfl
private theorem regentCardsChunk2_len : regentCardsChunk2.length = 25 := rfl
private theorem regentCardsChunk3_len : regentCardsChunk3.length = 16 := rfl
theorem regentCards_length : regentCards.length = 91 := by
  simp only [regentCards, List.length_append, regentCardsChunk0_len, regentCardsChunk1_len, regentCardsChunk2_len, regentCardsChunk3_len]

private theorem foolCardsChunk0_len : foolCardsChunk0.length = 25 := rfl
private theorem foolCardsChunk1_len : foolCardsChunk1.length = 25 := rfl
private theorem foolCardsChunk2_len : foolCardsChunk2.length = 25 := rfl
private theorem foolCardsChunk3_len : foolCardsChunk3.length = 15 := rfl
theorem foolCards_length : foolCards.length = 90 := by
  simp only [foolCards, List.length_append, foolCardsChunk0_len, foolCardsChunk1_len, foolCardsChunk2_len, foolCardsChunk3_len]

private theorem colorlessCardsChunk0_len : colorlessCardsChunk0.length = 25 := rfl
private theorem colorlessCardsChunk1_len : colorlessCardsChunk1.length = 25 := rfl
private theorem colorlessCardsChunk2_len : colorlessCardsChunk2.length = 16 := rfl
theorem colorlessCards_length : colorlessCards.length = 66 := by
  simp only [colorlessCards, List.length_append, colorlessCardsChunk0_len, colorlessCardsChunk1_len, colorlessCardsChunk2_len]

private theorem tokensCardsChunk0_len : tokensCardsChunk0.length = 25 := rfl
private theorem tokensCardsChunk1_len : tokensCardsChunk1.length = 14 := rfl
theorem tokensCards_length : tokensCards.length = 39 := by
  simp only [tokensCards, List.length_append, tokensCardsChunk0_len, tokensCardsChunk1_len]

private theorem specialCardsChunk0_len : specialCardsChunk0.length = 25 := rfl
private theorem specialCardsChunk1_len : specialCardsChunk1.length = 25 := rfl
private theorem specialCardsChunk2_len : specialCardsChunk2.length = 18 := rfl
theorem specialCards_length : specialCards.length = 68 := by
  simp only [specialCards, List.length_append, specialCardsChunk0_len, specialCardsChunk1_len, specialCardsChunk2_len]

def cardPools : List (List CardDef) :=
  [ ironcladCards, silentCards, defectCards, necrobinderCards, regentCards, foolCards, colorlessCards, tokensCards, specialCards ]

def allCardDefs : List CardDef :=
  cardPools.flatten

theorem allCardDefs_length : allCardDefs.length = 717 := by
  simp only [allCardDefs, cardPools, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
    ironcladCards_length, silentCards_length, defectCards_length, necrobinderCards_length, regentCards_length, foolCards_length, colorlessCards_length, tokensCards_length, specialCards_length]

private def tc0 : List (Nat × String) := [(1, "ABRASIVE"), (8, "ABUNDANCE"), (1, "ACCELERANT"), (1, "ACCURACY"), (1, "ACROBATICS"), (2, "ADAPTIVE_STRIKE"), (1, "ADRENALINE"), (1, "AFTERIMAGE"), (3, "AFTERLIFE"), (0, "AGGRESSION"), (6, "ALCHEMIZE"), (4, "ALIGNMENT"), (2, "ALL_FOR_ONE"), (5, "ALL_IS_WELL"), (7, "AMNESIA"), (0, "ANGER"), (5, "ANGUISH"), (6, "ANOINTED"), (1, "ANTICIPATE"), (8, "APOTHEOSIS"), (8, "APPARITION"), (5, "ARCHERY"), (0, "ARMAMENTS"), (5, "ARROW_STAB"), (4, "ARSENAL"), (8, "ASCENDERS_BANE"), (0, "ASHEN_STRIKE"), (1, "ASSASSINATE"), (4, "ASTRAL_PULSE"), (6, "AUTOMATION")]
private theorem tc0_sorted : isStrictlySorted (tc0.map Prod.snd) = true := by decide
private def tc1 : List (Nat × String) := [(1, "BACKFLIP"), (1, "BACKSTAB"), (8, "BAD_LUCK"), (2, "BALL_LIGHTNING"), (3, "BANSHEES_CRY"), (2, "BARRAGE"), (0, "BARRICADE"), (0, "BASH"), (0, "BATTLE_TRANCE"), (6, "BEACON_OF_HOPE"), (2, "BEAM_CELL"), (6, "BEAT_DOWN"), (4, "BEAT_INTO_SHAPE"), (8, "BECKON"), (4, "BEGONE"), (6, "BELIEVE_IN_YOU"), (2, "BIASED_COGNITION"), (4, "BIG_BANG"), (4, "BLACK_HOLE"), (1, "BLADE_DANCE"), (1, "BLADE_OF_INK"), (1, "BLADE_SYMPHONY"), (0, "BLAZE"), (3, "BLIGHT_STRIKE"), (0, "BLOODLETTING"), (0, "BLOOD_WALL"), (5, "BLOSSOM_SHOT"), (5, "BLOT_OUT_THE_SKY"), (0, "BLUDGEON"), (1, "BLUR")]
private theorem tc1_sorted : isStrictlySorted (tc1.map Prod.snd) = true := by decide
private def tc2 : List (Nat × String) := [(3, "BODYGUARD"), (0, "BODY_SLAM"), (6, "BOLAS"), (4, "BOMBARDMENT"), (3, "BONE_SHARDS"), (2, "BOOST_AWAY"), (2, "BOOT_SEQUENCE"), (3, "BORROWED_TIME"), (5, "BOUNCE"), (1, "BOUNCING_FLASK"), (5, "BOW_SMACK"), (5, "BRACE"), (0, "BRAND"), (0, "BREAK"), (0, "BREAKTHROUGH"), (5, "BRIGHTEN_UP"), (8, "BRIGHTEST_FLAME"), (1, "BUBBLE_BUBBLE"), (2, "BUFFER"), (2, "BULK_UP"), (1, "BULLET_TIME"), (0, "BULLY"), (4, "BULWARK"), (4, "BUNDLE_OF_JOY"), (8, "BURN"), (0, "BURNING_PACT"), (1, "BURST"), (3, "BURY"), (8, "BYRDONIS_EGG"), (8, "BYRD_SWOOP")]
private theorem tc2_sorted : isStrictlySorted (tc2.map Prod.snd) = true := by decide
private def tc3 : List (Nat × String) := [(3, "CACOPHONY"), (6, "CALAMITY"), (3, "CALCIFY"), (1, "CALCULATED_GAMBLE"), (3, "CALL_OF_THE_VOID"), (8, "CALTROPS"), (2, "CAPACITOR"), (3, "CAPTURE_SPIRIT"), (0, "CASCADE"), (6, "CATASTROPHE"), (4, "CELESTIAL_MIGHT"), (2, "CHAOS"), (4, "CHARGE"), (2, "CHARGE_BATTERY"), (4, "CHILD_OF_THE_STARS"), (2, "CHILL"), (5, "CHO_BARBS"), (5, "CHO_CHORUS"), (5, "CHO_FIRM"), (5, "CHO_KI"), (5, "CHO_LIMBS"), (5, "CHO_READY"), (0, "CINDER"), (8, "CLASH"), (2, "CLAW"), (3, "CLEANSE"), (1, "CLOAK_AND_DAGGER"), (4, "CLOAK_OF_STARS"), (8, "CLUMSY"), (5, "CODA")]
private theorem tc3_sorted : isStrictlySorted (tc3.map Prod.snd) = true := by decide
private def tc4 : List (Nat × String) := [(2, "COLD_SNAP"), (4, "COLLISION_COURSE"), (0, "COLOSSUS"), (4, "COMET"), (2, "COMPACT"), (2, "COMPILE_DRIVER"), (5, "COMPOST"), (1, "CONCOCT"), (0, "CONFLAGRATION"), (4, "CONQUEROR"), (4, "CONSTELLATION"), (2, "CONSUMING_SHADOW"), (4, "CONVERGENCE"), (2, "COOLANT"), (2, "COOLHEADED"), (6, "COORDINATE"), (1, "CORROSIVE_WAVE"), (0, "CORRUPTION"), (4, "COSMIC_INDIFFERENCE"), (3, "COUNTDOWN"), (5, "COVERING_FIRE"), (4, "CRASH_LANDING"), (2, "CREATIVE_AI"), (4, "CRESCENT_SPEAR"), (0, "CRIMSON_MANTLE"), (0, "CRUELTY"), (4, "CRUSH_UNDER"), (8, "CURSE_OF_THE_BELL"), (1, "DAGGER_SPRAY"), (1, "DAGGER_THROW")]
private theorem tc4_sorted : isStrictlySorted (tc4.map Prod.snd) = true := by decide
private def tc5 : List (Nat × String) := [(3, "DANSE_MACABRE"), (2, "DARKNESS"), (0, "DARK_EMBRACE"), (6, "DARK_SHACKLES"), (1, "DASH"), (8, "DAZED"), (1, "DEADLY_POISON"), (7, "DEATH"), (3, "DEATHBRINGER"), (3, "DEATHS_DOOR"), (3, "DEATH_MARCH"), (3, "DEBILITATE"), (8, "DEBRIS"), (8, "DEBT"), (8, "DECAY"), (4, "DECISIONS_DECISIONS"), (5, "DEEP_STRETCH"), (2, "DEFEND_DEFECT"), (5, "DEFEND_FOOL"), (0, "DEFEND_IRONCLAD"), (3, "DEFEND_NECROBINDER"), (4, "DEFEND_REGENT"), (1, "DEFEND_SILENT"), (3, "DEFILE"), (1, "DEFLECT"), (2, "DEFRAGMENT"), (3, "DEFY"), (3, "DELAY"), (3, "DEMESNE"), (0, "DEMONIC_SHIELD")]
private theorem tc5_sorted : isStrictlySorted (tc5.map Prod.snd) = true := by decide
private def tc6 : List (Nat × String) := [(0, "DEMON_FORM"), (8, "DEPRECATED_CARD"), (4, "DEVASTATE"), (3, "DEVOUR_LIFE"), (8, "DINGY_DAGGER"), (3, "DIRGE"), (6, "DISCOVERY"), (7, "DISINTEGRATION"), (5, "DISLIKE_YOU"), (0, "DISMANTLE"), (8, "DISTRACTION"), (5, "DIVINE_SHOT"), (1, "DODGE_AND_ROLL"), (0, "DOMINATE"), (2, "DOUBLE_ENERGY"), (8, "DOUBT"), (8, "DOWSING"), (3, "DRAIN_POWER"), (6, "DRAMATIC_ENTRANCE"), (3, "DREDGE"), (0, "DRUM_OF_BATTLE"), (2, "DUALCAST"), (8, "DUAL_WIELD"), (4, "DYING_STAR"), (1, "ECHOING_SLASH"), (2, "ECHO_FORM"), (5, "ECSTASY"), (3, "EIDOLON"), (5, "ENCORE"), (3, "END_OF_DAYS")]
private theorem tc6_sorted : isStrictlySorted (tc6.map Prod.snd) = true := by decide
private def tc7 : List (Nat × String) := [(2, "ENERGY_SURGE"), (3, "ENFEEBLING_TOUCH"), (8, "ENLIGHTENMENT"), (5, "ENNUI"), (5, "ENRAPTURE"), (5, "ENSEMBLE"), (8, "ENTHRALLED"), (8, "ENTRENCH"), (6, "ENTROPY"), (1, "ENVENOM"), (5, "EPIC_RETRIEVAL"), (6, "EQUILIBRIUM"), (3, "ERADICATE"), (1, "ESCAPE_PLAN"), (6, "ETERNAL_ARMOR"), (0, "EVIL_EYE"), (0, "EXPECT_A_FIGHT"), (1, "EXPERTISE"), (5, "EXPLOSIVE_ARROWS"), (1, "EXPOSE"), (8, "EXTERMINATE"), (1, "FADE"), (4, "FALLING_STAR"), (1, "FAN_OF_KNIVES"), (6, "FASTEN"), (3, "FEAR"), (0, "FEED"), (8, "FEEDING_FRENZY"), (0, "FEEL_NO_PAIN"), (2, "FERAL")]
private theorem tc7_sorted : isStrictlySorted (tc7.map Prod.snd) = true := by decide
private def tc8 : List (Nat × String) := [(3, "FETCH"), (0, "FIEND_FIRE"), (0, "FIGHT_ME"), (2, "FIGHT_THROUGH"), (6, "FINESSE"), (1, "FINISHER"), (6, "FISTICUFFS"), (2, "FLAK_CANNON"), (0, "FLAME_BARRIER"), (1, "FLANKING"), (6, "FLASH_OF_STEEL"), (3, "FLATTEN"), (1, "FLECHETTES"), (1, "FLICK_FLACK"), (5, "FLORESCENCE"), (2, "FOCUSED_STRIKE"), (8, "FOLLY"), (5, "FOOLISH_SHOT"), (1, "FOOTWORK"), (3, "FORBIDDEN_GRIMOIRE"), (4, "FOREGONE_CONCLUSION"), (0, "FORGOTTEN_RITUAL"), (8, "FRANTIC_ESCAPE"), (3, "FRIENDSHIP"), (2, "FTL"), (7, "FUEL"), (4, "FURNACE"), (2, "FUSION"), (4, "GAMMA_BLAST"), (6, "GANG_UP")]
private theorem tc8_sorted : isStrictlySorted (tc8.map Prod.snd) = true := by decide
private def tc9 : List (Nat × String) := [(4, "GATHER_LIGHT"), (4, "GENESIS"), (2, "GENETIC_ALGORITHM"), (7, "GIANT_ROCK"), (2, "GLACIER"), (2, "GLASSWORK"), (4, "GLIMMER"), (3, "GLIMPSE_BEYOND"), (4, "GLITTERSTREAM"), (4, "GLOW"), (8, "GOD_BYRD"), (6, "GOLD_AXE"), (2, "GO_FOR_THE_EYES"), (1, "GRAND_FINALE"), (3, "GRAVEBLAST"), (3, "GRAVE_WARDEN"), (8, "GREED"), (5, "GROWTH"), (4, "GUARDS"), (4, "GUIDING_STAR"), (8, "GUILTY"), (2, "GUNK_UP"), (2, "HAILSTORM"), (4, "HAMMER_TIME"), (6, "HAND_OF_GREED"), (1, "HAND_TRICK"), (3, "HANG"), (5, "HARMONIC_SHIELD"), (3, "HAUNT"), (0, "HAVOC")]
private theorem tc9_sorted : isStrictlySorted (tc9.map Prod.snd) = true := by decide
private def tc10 : List (Nat × String) := [(1, "HAZE"), (0, "HEADBUTT"), (4, "HEAVENLY_DRILL"), (5, "HEAVY_SHOT"), (4, "HEGEMONY"), (4, "HEIRLOOM_HAMMER"), (2, "HELIX_DRILL"), (8, "HELLO_WORLD"), (0, "HELLRAISER"), (0, "HEMOKINESIS"), (2, "HIBERNATE"), (4, "HIDDEN_CACHE"), (1, "HIDDEN_DAGGERS"), (6, "HIDDEN_GEM"), (5, "HIDDEN_ROOTS"), (3, "HIGH_FIVE"), (5, "HOBBLING_SHOT"), (2, "HOLOGRAM"), (5, "HONING"), (2, "HOTFIX"), (0, "HOWL_FROM_BEYOND"), (6, "HUDDLE_UP"), (2, "HYPERBEAM"), (2, "ICE_LANCE"), (2, "IGNITION"), (2, "IMITATION_LEARNING"), (6, "IMPATIENCE"), (0, "IMPERVIOUS"), (8, "INFECTION"), (0, "INFERNAL_BLADE")]
private theorem tc10_sorted : isStrictlySorted (tc10.map Prod.snd) = true := by decide
private def tc11 : List (Nat × String) := [(0, "INFERNO"), (1, "INFINITE_BLADES"), (0, "INFLAME"), (8, "INJURY"), (6, "INTERCEPT"), (3, "INVOKE"), (0, "IRON_WAVE"), (2, "ITERATION"), (4, "I_AM_INVINCIBLE"), (6, "JACKPOT"), (6, "JACK_OF_ALL_TRADES"), (5, "JEST"), (7, "JOY"), (7, "JUDGEMENT"), (0, "JUGGERNAUT"), (0, "JUGGLING"), (7, "JUSTICE"), (4, "KINGLY_KICK"), (4, "KINGLY_PUNCH"), (5, "KI_CHANT"), (5, "KI_HOP"), (5, "KI_REST"), (5, "KI_VERSE"), (5, "KI_WHIP"), (1, "KNIFE_TRAP"), (6, "KNOCKDOWN"), (4, "KNOCKOUT_BLOW"), (4, "KNOW_THY_PLACE"), (8, "LANTERN_KEY"), (4, "LARGESSE")]
private theorem tc11_sorted : isStrictlySorted (tc11.map Prod.snd) = true := by decide
private def tc12 : List (Nat × String) := [(1, "LEADING_STRIKE"), (2, "LEAP"), (3, "LEGION_OF_BONE"), (1, "LEG_SWEEP"), (3, "LETHALITY"), (6, "LIFT"), (2, "LIGHTNING_ROD"), (5, "LOCKED_IN"), (2, "LOOP"), (5, "LOST_LUTE"), (5, "LULLABY"), (7, "LUMINESCE"), (4, "LUNAR_BLAST"), (2, "MACHINE_LEARNING"), (8, "MAD_SCIENCE"), (4, "MAKE_IT_SO"), (1, "MALAISE"), (0, "MANGLE"), (4, "MANIFEST_AUTHORITY"), (6, "MASTER_OF_STRATEGY"), (1, "MASTER_PLANNER"), (8, "MAUL"), (6, "MAYHEM"), (3, "MELANCHOLY"), (5, "MELODIC_SHOT"), (1, "MEMENTO_MORI"), (8, "METAMORPHOSIS"), (4, "METEOR_SHOWER"), (2, "METEOR_STRIKE"), (0, "MIDNIGHT")]
private theorem tc12_sorted : isStrictlySorted (tc12.map Prod.snd) = true := by decide
private def tc13 : List (Nat × String) := [(8, "MIGHTY_SHIELD"), (8, "MIGHTY_WEAPON"), (6, "MIMIC"), (6, "MIND_BLAST"), (7, "MIND_ROT"), (7, "MINION_DIVE_BOMB"), (7, "MINION_SACRIFICE"), (7, "MINION_STRIKE"), (1, "MIRAGE"), (3, "MISERY"), (2, "MODDED"), (0, "MOLTEN_FIST"), (2, "MOMENTUM_STRIKE"), (4, "MONARCHS_GAZE"), (4, "MONOLOGUE"), (5, "MOTIF"), (5, "MOURNING_BLOW"), (2, "MULTI_CAST"), (1, "MURDER"), (5, "MYTHIC_FORM"), (6, "MY_SHINIES"), (5, "NAIL"), (3, "NECRO_MASTERY"), (3, "NEGATIVE_PULSE"), (8, "NEOWS_FURY"), (3, "NEUROSURGE"), (1, "NEUTRALIZE"), (4, "NEUTRON_AEGIS"), (1, "NIGHTMARE"), (5, "NOCK")]
private theorem tc13_sorted : isStrictlySorted (tc13.map Prod.snd) = true := by decide
private def tc14 : List (Nat × String) := [(8, "NORMALITY"), (6, "NOSTALGIA"), (0, "NOT_YET"), (1, "NOXIOUS_FUMES"), (3, "NO_ESCAPE"), (2, "NULL"), (3, "OBLIVION"), (0, "OFFERING"), (6, "OMNISLICE"), (2, "ONE_FOR_ALL"), (0, "ONE_TWO_PUNCH"), (4, "ORBIT"), (1, "OUTBREAK"), (8, "OUTMANEUVER"), (0, "OUTRAGE"), (2, "OVERCLOCK"), (0, "PACTS_END"), (3, "PAGESTORM"), (4, "PALE_BLUE_DOT"), (6, "PANACHE"), (6, "PANIC_BUTTON"), (4, "PARRY"), (3, "PARSE"), (4, "PARTICLE_WALL"), (4, "PATTER"), (8, "PECK"), (0, "PERFECTED_STRIKE"), (1, "PHANTOM_BLADES"), (4, "PHOTON_CUT"), (1, "PIERCING_WAIL")]
private theorem tc14_sorted : isStrictlySorted (tc14.map Prod.snd) = true := by decide
private def tc15 : List (Nat × String) := [(0, "PILLAGE"), (4, "PILLAR_OF_CREATION"), (1, "PINPOINT"), (4, "PLOT"), (1, "POISONED_STAB"), (3, "POKE"), (0, "POMMEL_STRIKE"), (8, "POOR_SLEEP"), (1, "POUNCE"), (1, "PRECISE_CUT"), (1, "PREDATOR"), (1, "PREPARED"), (6, "PREP_TIME"), (0, "PRIMAL_FORCE"), (6, "PRODUCTION"), (6, "PROLONG"), (4, "PROPHESIZE"), (3, "PROTECTOR"), (6, "PROWESS"), (3, "PULL_AGGRO"), (3, "PULL_FROM_BELOW"), (5, "PUNCH_OF_JOY"), (6, "PURITY"), (3, "PUTREFY"), (0, "PYRE"), (2, "QUADCAST"), (4, "QUASAR"), (5, "QUICK_SHOT"), (5, "QUIETUS"), (5, "QUIVER")]
private theorem tc15_sorted : isStrictlySorted (tc15.map Prod.snd) = true := by decide
private def tc16 : List (Nat × String) := [(4, "RADIATE"), (0, "RAGE"), (2, "RAINBOW"), (5, "RAIN_SHOT"), (6, "RALLY"), (0, "RAMPAGE"), (5, "RAPID_SHOT"), (3, "RATTLE"), (3, "REANIMATE"), (3, "REAP"), (3, "REAPER_FORM"), (3, "REAVE"), (2, "REBOOT"), (8, "REBOUND"), (5, "RECALL"), (4, "REFINE_BLADE"), (4, "REFLECT"), (1, "REFLEX"), (2, "REFRACT"), (8, "REGRET"), (8, "RELAX"), (6, "REND"), (5, "REPEAT_SHOT"), (4, "RESONANCE"), (6, "RESTLESSNESS"), (5, "RHYTHM_STRIKE"), (1, "RICOCHET"), (3, "RIGHT_HAND_HAND"), (8, "RIP_AND_TEAR"), (2, "ROCKET_PUNCH")]
private theorem tc16_sorted : isStrictlySorted (tc16.map Prod.snd) = true := by decide
private def tc17 : List (Nat × String) := [(6, "ROLLING_BOULDER"), (4, "ROYALTIES"), (4, "ROYAL_GAMBLE"), (5, "RUMMAGE"), (0, "RUPTURE"), (3, "SACRIFICE"), (8, "SADNESS"), (6, "SALVO"), (2, "SCAVENGE"), (3, "SCOURGE"), (2, "SCRAPE"), (6, "SCRAWL"), (3, "SCULPTING_STRIKE"), (3, "SEANCE"), (0, "SECOND_WIND"), (6, "SECRET_TECHNIQUE"), (6, "SECRET_WEAPON"), (6, "SEEKER_STRIKE"), (4, "SEEKING_EDGE"), (5, "SELF_DEPRECATE"), (3, "SENTRY_MODE"), (1, "SERPENT_FORM"), (5, "SERRATED_ARROWS"), (0, "SETUP_STRIKE"), (4, "SEVEN_STARS"), (3, "SEVERANCE"), (1, "SHADOWMELD"), (2, "SHADOW_SHIELD"), (1, "SHADOW_STEP"), (8, "SHAME")]
private theorem tc17_sorted : isStrictlySorted (tc17.map Prod.snd) = true := by decide
private def tc18 : List (Nat × String) := [(3, "SHARED_FATE"), (2, "SHATTER"), (4, "SHINING_STRIKE"), (7, "SHIV"), (6, "SHOCKWAVE"), (5, "SHOW_OFF"), (3, "SHROUD"), (0, "SHRUG_IT_OFF"), (3, "SIC_EM"), (1, "SIDESTEP"), (2, "SIGNAL_BOOST"), (5, "SIMPLETON"), (1, "SKEWER"), (2, "SKIM"), (5, "SKY_SHOT"), (3, "SLEIGHT_OF_FLESH"), (1, "SLICE"), (8, "SLIMED"), (7, "SLOTH"), (2, "SMOKESTACK"), (1, "SNAKEBITE"), (3, "SNAP"), (1, "SNEAKY"), (4, "SOLAR_STRIKE"), (5, "SONG_PATH"), (8, "SOOT"), (5, "SORROWFUL_STRIKE"), (7, "SOUL"), (3, "SOULBOUND"), (3, "SOUL_STORM")]
private theorem tc18_sorted : isStrictlySorted (tc18.map Prod.snd) = true := by decide
private def tc19 : List (Nat × String) := [(7, "SOVEREIGN_BLADE"), (3, "SOW"), (4, "SPECTRUM_SHIFT"), (1, "SPEEDSTER"), (2, "SPINNER"), (3, "SPIRIT_OF_ASH"), (0, "SPITE"), (6, "SPLASH"), (8, "SPOILS_MAP"), (4, "SPOILS_OF_BATTLE"), (8, "SPORE_MIND"), (3, "SPUR"), (8, "SQUASH"), (3, "SQUEEZE"), (8, "STACK"), (0, "STAMPEDE"), (4, "STARDUST"), (5, "STEADY_CADENCE"), (0, "STOKE"), (0, "STOMP"), (0, "STONE_ARMOR"), (2, "STORM"), (1, "STORM_OF_STEEL"), (1, "STRANGLE"), (6, "STRATAGEM"), (7, "STRENGTH"), (2, "STRIKE_DEFECT"), (5, "STRIKE_FOOL"), (0, "STRIKE_IRONCLAD"), (3, "STRIKE_NECROBINDER")]
private theorem tc19_sorted : isStrictlySorted (tc19.map Prod.snd) = true := by decide
private def tc20 : List (Nat × String) := [(4, "STRIKE_REGENT"), (1, "STRIKE_SILENT"), (2, "SUBROUTINE"), (1, "SUCKER_PUNCH"), (4, "SUMMON_FORTH"), (2, "SUNDER"), (2, "SUPERCRITICAL"), (4, "SUPERMASSIVE"), (1, "SUPPRESS"), (1, "SURVIVOR"), (2, "SWEEPING_BEAM"), (7, "SWEEPING_GAZE"), (0, "SWORD_BOOMERANG"), (4, "SWORD_SAGE"), (2, "SYNCHRONIZE"), (2, "SYNTHESIS"), (1, "TACTICIAN"), (6, "TAG_TEAM"), (0, "TANK"), (0, "TAUNT"), (0, "TEAR_ASUNDER"), (7, "TEMPERANCE"), (2, "TEMPEST"), (4, "TERRAFORMING"), (2, "TESLA_COIL"), (6, "THE_BALL"), (6, "THE_BOMB"), (7, "THE_CHARIOT"), (7, "THE_DEVIL"), (7, "THE_EMPEROR")]
private theorem tc20_sorted : isStrictlySorted (tc20.map Prod.snd) = true := by decide
private def tc21 : List (Nat × String) := [(7, "THE_EMPRESS"), (7, "THE_FOOL"), (6, "THE_GAMBIT"), (7, "THE_HANGED_MAN"), (7, "THE_HERMIT"), (7, "THE_HIEROPHANT"), (7, "THE_HIGH_PRIESTESS"), (1, "THE_HUNT"), (7, "THE_LOVERS"), (7, "THE_MAGICIAN"), (7, "THE_MOON"), (3, "THE_SCYTHE"), (4, "THE_SEALED_THRONE"), (7, "THE_SHOT"), (4, "THE_SMITH"), (7, "THE_STAR"), (7, "THE_SUN"), (7, "THE_TOWER"), (7, "THE_WORLD"), (6, "THINKING_AHEAD"), (0, "THRASH"), (6, "THRUMMING_HATCHET"), (2, "THUNDER"), (0, "THUNDERCLAP"), (5, "TIMBER"), (3, "TIMES_UP"), (1, "TOOLS_OF_THE_TRADE"), (8, "TORIC_TOUGHNESS"), (8, "TOXIC"), (1, "TRACKING")]
private theorem tc21_sorted : isStrictlySorted (tc21.map Prod.snd) = true := by decide
private def tc22 : List (Nat × String) := [(3, "TRANSFIGURE"), (2, "TRASH_TO_TREASURE"), (0, "TREMBLE"), (5, "TRICK_SHOT"), (0, "TRUE_GRIT"), (5, "TUNE"), (2, "TURBO"), (4, "TUTOR"), (0, "TWIN_STRIKE"), (4, "TYRANNY"), (6, "ULTIMATE_DEFEND"), (6, "ULTIMATE_STRIKE"), (3, "UNDEATH"), (3, "UNDERWORLD"), (3, "UNLEASH"), (0, "UNMOVABLE"), (0, "UNRELENTING"), (1, "UNTOUCHABLE"), (0, "UPPERCUT"), (2, "UPROAR"), (5, "UPROOT"), (1, "UP_MY_SLEEVE"), (3, "VEILPIERCER"), (4, "VENERATE"), (0, "VICIOUS"), (5, "VIOLENT_CHORD"), (5, "VITRIOL"), (8, "VOID"), (4, "VOID_FORM"), (6, "VOLLEY")]
private theorem tc22_sorted : isStrictlySorted (tc22.map Prod.snd) = true := by decide
private def tc23 : List (Nat × String) := [(2, "VOLTAIC"), (5, "WAH_BLAST"), (5, "WAH_CHO"), (5, "WAH_CHO_KI"), (5, "WAH_HAMMER"), (5, "WAH_KI"), (5, "WAH_SWEEP"), (5, "WAH_SYMPHONY"), (5, "WAH_TOUCH"), (7, "WASTE_AWAY"), (1, "WELL_LAID_PLANS"), (7, "WHEEL_OF_FORTUNE"), (0, "WHIRLWIND"), (8, "WHISTLE"), (5, "WHISTLING_ARROWS"), (2, "WHITE_NOISE"), (8, "WISH"), (3, "WISP"), (8, "WITHER"), (8, "WOUND"), (1, "WRAITH_FORM"), (5, "WREST"), (8, "WRITHE"), (4, "WROUGHT_IN_WAR"), (5, "YAH"), (5, "YOGA"), (2, "ZAP")]
private theorem tc23_sorted : isStrictlySorted (tc23.map Prod.snd) = true := by decide
private theorem tcsuf23 : isStrictlySorted (tc23.map Prod.snd) = true := tc23_sorted
private theorem tcsuf22 : isStrictlySorted ((tc22 ++ (tc23)).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc22_sorted tcsuf23
  decide
private theorem tcsuf21 : isStrictlySorted ((tc21 ++ (tc22 ++ (tc23))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc21_sorted tcsuf22
  decide
private theorem tcsuf20 : isStrictlySorted ((tc20 ++ (tc21 ++ (tc22 ++ (tc23)))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc20_sorted tcsuf21
  decide
private theorem tcsuf19 : isStrictlySorted ((tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc19_sorted tcsuf20
  decide
private theorem tcsuf18 : isStrictlySorted ((tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc18_sorted tcsuf19
  decide
private theorem tcsuf17 : isStrictlySorted ((tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc17_sorted tcsuf18
  decide
private theorem tcsuf16 : isStrictlySorted ((tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc16_sorted tcsuf17
  decide
private theorem tcsuf15 : isStrictlySorted ((tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc15_sorted tcsuf16
  decide
private theorem tcsuf14 : isStrictlySorted ((tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc14_sorted tcsuf15
  decide
private theorem tcsuf13 : isStrictlySorted ((tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc13_sorted tcsuf14
  decide
private theorem tcsuf12 : isStrictlySorted ((tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc12_sorted tcsuf13
  decide
private theorem tcsuf11 : isStrictlySorted ((tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc11_sorted tcsuf12
  decide
private theorem tcsuf10 : isStrictlySorted ((tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc10_sorted tcsuf11
  decide
private theorem tcsuf9 : isStrictlySorted ((tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc9_sorted tcsuf10
  decide
private theorem tcsuf8 : isStrictlySorted ((tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc8_sorted tcsuf9
  decide
private theorem tcsuf7 : isStrictlySorted ((tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc7_sorted tcsuf8
  decide
private theorem tcsuf6 : isStrictlySorted ((tc6 ++ (tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc6_sorted tcsuf7
  decide
private theorem tcsuf5 : isStrictlySorted ((tc5 ++ (tc6 ++ (tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc5_sorted tcsuf6
  decide
private theorem tcsuf4 : isStrictlySorted ((tc4 ++ (tc5 ++ (tc6 ++ (tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc4_sorted tcsuf5
  decide
private theorem tcsuf3 : isStrictlySorted ((tc3 ++ (tc4 ++ (tc5 ++ (tc6 ++ (tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc3_sorted tcsuf4
  decide
private theorem tcsuf2 : isStrictlySorted ((tc2 ++ (tc3 ++ (tc4 ++ (tc5 ++ (tc6 ++ (tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc2_sorted tcsuf3
  decide
private theorem tcsuf1 : isStrictlySorted ((tc1 ++ (tc2 ++ (tc3 ++ (tc4 ++ (tc5 ++ (tc6 ++ (tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23))))))))))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc1_sorted tcsuf2
  decide
private theorem tcsuf0 : isStrictlySorted ((tc0 ++ (tc1 ++ (tc2 ++ (tc3 ++ (tc4 ++ (tc5 ++ (tc6 ++ (tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))))))))))))))))).map Prod.snd) = true := by
  apply strictlySorted_join _ _ _ tc0_sorted tcsuf1
  decide

private def allTagged : List (Nat × String) := tc0 ++ (tc1 ++ (tc2 ++ (tc3 ++ (tc4 ++ (tc5 ++ (tc6 ++ (tc7 ++ (tc8 ++ (tc9 ++ (tc10 ++ (tc11 ++ (tc12 ++ (tc13 ++ (tc14 ++ (tc15 ++ (tc16 ++ (tc17 ++ (tc18 ++ (tc19 ++ (tc20 ++ (tc21 ++ (tc22 ++ (tc23)))))))))))))))))))))))
private theorem allTagged_nodup : (allTagged.map Prod.snd).Nodup :=
  isStrictlySorted_implies_nodup _ tcsuf0

private def ironcladCardsChunk0Ids : List String := ["AGGRESSION", "ANGER", "ARMAMENTS", "ASHEN_STRIKE", "BARRICADE", "BASH", "BATTLE_TRANCE", "BLAZE", "BLOODLETTING", "BLOOD_WALL", "BLUDGEON", "BODY_SLAM", "BRAND", "BREAK", "BREAKTHROUGH", "BULLY", "BURNING_PACT", "CASCADE", "CINDER", "COLOSSUS", "CONFLAGRATION", "CORRUPTION", "CRIMSON_MANTLE", "CRUELTY", "DARK_EMBRACE"]
private theorem ironcladCardsChunk0Ids_eq : ironcladCardsChunk0.map (·.id) = ironcladCardsChunk0Ids := rfl
private def ironcladCardsChunk1Ids : List String := ["DEFEND_IRONCLAD", "DEMONIC_SHIELD", "DEMON_FORM", "DISMANTLE", "DOMINATE", "DRUM_OF_BATTLE", "EVIL_EYE", "EXPECT_A_FIGHT", "FEED", "FEEL_NO_PAIN", "FIEND_FIRE", "FIGHT_ME", "FLAME_BARRIER", "FORGOTTEN_RITUAL", "HAVOC", "HEADBUTT", "HELLRAISER", "HEMOKINESIS", "HOWL_FROM_BEYOND", "IMPERVIOUS", "INFERNAL_BLADE", "INFERNO", "INFLAME", "IRON_WAVE", "JUGGERNAUT"]
private theorem ironcladCardsChunk1Ids_eq : ironcladCardsChunk1.map (·.id) = ironcladCardsChunk1Ids := rfl
private def ironcladCardsChunk2Ids : List String := ["JUGGLING", "MANGLE", "MIDNIGHT", "MOLTEN_FIST", "NOT_YET", "OFFERING", "ONE_TWO_PUNCH", "OUTRAGE", "PACTS_END", "PERFECTED_STRIKE", "PILLAGE", "POMMEL_STRIKE", "PRIMAL_FORCE", "PYRE", "RAGE", "RAMPAGE", "RUPTURE", "SECOND_WIND", "SETUP_STRIKE", "SHRUG_IT_OFF", "SPITE", "STAMPEDE", "STOKE", "STOMP", "STONE_ARMOR"]
private theorem ironcladCardsChunk2Ids_eq : ironcladCardsChunk2.map (·.id) = ironcladCardsChunk2Ids := rfl
private def ironcladCardsChunk3Ids : List String := ["STRIKE_IRONCLAD", "SWORD_BOOMERANG", "TANK", "TAUNT", "TEAR_ASUNDER", "THRASH", "THUNDERCLAP", "TREMBLE", "TRUE_GRIT", "TWIN_STRIKE", "UNMOVABLE", "UNRELENTING", "UPPERCUT", "VICIOUS", "WHIRLWIND"]
private theorem ironcladCardsChunk3Ids_eq : ironcladCardsChunk3.map (·.id) = ironcladCardsChunk3Ids := rfl
private theorem ironclad_filter_eq : (allTagged.filter (fun x => x.1 == 0)).map Prod.snd = ironcladCards.map (·.id) := by
  simp only [allTagged, ironcladCards, List.filter_append, List.map_append, ironcladCardsChunk0Ids_eq, ironcladCardsChunk1Ids_eq, ironcladCardsChunk2Ids_eq, ironcladCardsChunk3Ids_eq]
  rfl
private def silentCardsChunk0Ids : List String := ["ABRASIVE", "ACCELERANT", "ACCURACY", "ACROBATICS", "ADRENALINE", "AFTERIMAGE", "ANTICIPATE", "ASSASSINATE", "BACKFLIP", "BACKSTAB", "BLADE_DANCE", "BLADE_OF_INK", "BLADE_SYMPHONY", "BLUR", "BOUNCING_FLASK", "BUBBLE_BUBBLE", "BULLET_TIME", "BURST", "CALCULATED_GAMBLE", "CLOAK_AND_DAGGER", "CONCOCT", "CORROSIVE_WAVE", "DAGGER_SPRAY", "DAGGER_THROW", "DASH"]
private theorem silentCardsChunk0Ids_eq : silentCardsChunk0.map (·.id) = silentCardsChunk0Ids := rfl
private def silentCardsChunk1Ids : List String := ["DEADLY_POISON", "DEFEND_SILENT", "DEFLECT", "DODGE_AND_ROLL", "ECHOING_SLASH", "ENVENOM", "ESCAPE_PLAN", "EXPERTISE", "EXPOSE", "FADE", "FAN_OF_KNIVES", "FINISHER", "FLANKING", "FLECHETTES", "FLICK_FLACK", "FOOTWORK", "GRAND_FINALE", "HAND_TRICK", "HAZE", "HIDDEN_DAGGERS", "INFINITE_BLADES", "KNIFE_TRAP", "LEADING_STRIKE", "LEG_SWEEP", "MALAISE"]
private theorem silentCardsChunk1Ids_eq : silentCardsChunk1.map (·.id) = silentCardsChunk1Ids := rfl
private def silentCardsChunk2Ids : List String := ["MASTER_PLANNER", "MEMENTO_MORI", "MIRAGE", "MURDER", "NEUTRALIZE", "NIGHTMARE", "NOXIOUS_FUMES", "OUTBREAK", "PHANTOM_BLADES", "PIERCING_WAIL", "PINPOINT", "POISONED_STAB", "POUNCE", "PRECISE_CUT", "PREDATOR", "PREPARED", "REFLEX", "RICOCHET", "SERPENT_FORM", "SHADOWMELD", "SHADOW_STEP", "SIDESTEP", "SKEWER", "SLICE", "SNAKEBITE"]
private theorem silentCardsChunk2Ids_eq : silentCardsChunk2.map (·.id) = silentCardsChunk2Ids := rfl
private def silentCardsChunk3Ids : List String := ["SNEAKY", "SPEEDSTER", "STORM_OF_STEEL", "STRANGLE", "STRIKE_SILENT", "SUCKER_PUNCH", "SUPPRESS", "SURVIVOR", "TACTICIAN", "THE_HUNT", "TOOLS_OF_THE_TRADE", "TRACKING", "UNTOUCHABLE", "UP_MY_SLEEVE", "WELL_LAID_PLANS", "WRAITH_FORM"]
private theorem silentCardsChunk3Ids_eq : silentCardsChunk3.map (·.id) = silentCardsChunk3Ids := rfl
private theorem silent_filter_eq : (allTagged.filter (fun x => x.1 == 1)).map Prod.snd = silentCards.map (·.id) := by
  simp only [allTagged, silentCards, List.filter_append, List.map_append, silentCardsChunk0Ids_eq, silentCardsChunk1Ids_eq, silentCardsChunk2Ids_eq, silentCardsChunk3Ids_eq]
  rfl
private def defectCardsChunk0Ids : List String := ["ADAPTIVE_STRIKE", "ALL_FOR_ONE", "BALL_LIGHTNING", "BARRAGE", "BEAM_CELL", "BIASED_COGNITION", "BOOST_AWAY", "BOOT_SEQUENCE", "BUFFER", "BULK_UP", "CAPACITOR", "CHAOS", "CHARGE_BATTERY", "CHILL", "CLAW", "COLD_SNAP", "COMPACT", "COMPILE_DRIVER", "CONSUMING_SHADOW", "COOLANT", "COOLHEADED", "CREATIVE_AI", "DARKNESS", "DEFEND_DEFECT", "DEFRAGMENT"]
private theorem defectCardsChunk0Ids_eq : defectCardsChunk0.map (·.id) = defectCardsChunk0Ids := rfl
private def defectCardsChunk1Ids : List String := ["DOUBLE_ENERGY", "DUALCAST", "ECHO_FORM", "ENERGY_SURGE", "FERAL", "FIGHT_THROUGH", "FLAK_CANNON", "FOCUSED_STRIKE", "FTL", "FUSION", "GENETIC_ALGORITHM", "GLACIER", "GLASSWORK", "GO_FOR_THE_EYES", "GUNK_UP", "HAILSTORM", "HELIX_DRILL", "HIBERNATE", "HOLOGRAM", "HOTFIX", "HYPERBEAM", "ICE_LANCE", "IGNITION", "IMITATION_LEARNING", "ITERATION"]
private theorem defectCardsChunk1Ids_eq : defectCardsChunk1.map (·.id) = defectCardsChunk1Ids := rfl
private def defectCardsChunk2Ids : List String := ["LEAP", "LIGHTNING_ROD", "LOOP", "MACHINE_LEARNING", "METEOR_STRIKE", "MODDED", "MOMENTUM_STRIKE", "MULTI_CAST", "NULL", "ONE_FOR_ALL", "OVERCLOCK", "QUADCAST", "RAINBOW", "REBOOT", "REFRACT", "ROCKET_PUNCH", "SCAVENGE", "SCRAPE", "SHADOW_SHIELD", "SHATTER", "SIGNAL_BOOST", "SKIM", "SMOKESTACK", "SPINNER", "STORM"]
private theorem defectCardsChunk2Ids_eq : defectCardsChunk2.map (·.id) = defectCardsChunk2Ids := rfl
private def defectCardsChunk3Ids : List String := ["STRIKE_DEFECT", "SUBROUTINE", "SUNDER", "SUPERCRITICAL", "SWEEPING_BEAM", "SYNCHRONIZE", "SYNTHESIS", "TEMPEST", "TESLA_COIL", "THUNDER", "TRASH_TO_TREASURE", "TURBO", "UPROAR", "VOLTAIC", "WHITE_NOISE", "ZAP"]
private theorem defectCardsChunk3Ids_eq : defectCardsChunk3.map (·.id) = defectCardsChunk3Ids := rfl
private theorem defect_filter_eq : (allTagged.filter (fun x => x.1 == 2)).map Prod.snd = defectCards.map (·.id) := by
  simp only [allTagged, defectCards, List.filter_append, List.map_append, defectCardsChunk0Ids_eq, defectCardsChunk1Ids_eq, defectCardsChunk2Ids_eq, defectCardsChunk3Ids_eq]
  rfl
private def necrobinderCardsChunk0Ids : List String := ["AFTERLIFE", "BANSHEES_CRY", "BLIGHT_STRIKE", "BODYGUARD", "BONE_SHARDS", "BORROWED_TIME", "BURY", "CACOPHONY", "CALCIFY", "CALL_OF_THE_VOID", "CAPTURE_SPIRIT", "CLEANSE", "COUNTDOWN", "DANSE_MACABRE", "DEATHBRINGER", "DEATHS_DOOR", "DEATH_MARCH", "DEBILITATE", "DEFEND_NECROBINDER", "DEFILE", "DEFY", "DELAY", "DEMESNE", "DEVOUR_LIFE", "DIRGE"]
private theorem necrobinderCardsChunk0Ids_eq : necrobinderCardsChunk0.map (·.id) = necrobinderCardsChunk0Ids := rfl
private def necrobinderCardsChunk1Ids : List String := ["DRAIN_POWER", "DREDGE", "EIDOLON", "END_OF_DAYS", "ENFEEBLING_TOUCH", "ERADICATE", "FEAR", "FETCH", "FLATTEN", "FORBIDDEN_GRIMOIRE", "FRIENDSHIP", "GLIMPSE_BEYOND", "GRAVEBLAST", "GRAVE_WARDEN", "HANG", "HAUNT", "HIGH_FIVE", "INVOKE", "LEGION_OF_BONE", "LETHALITY", "MELANCHOLY", "MISERY", "NECRO_MASTERY", "NEGATIVE_PULSE", "NEUROSURGE"]
private theorem necrobinderCardsChunk1Ids_eq : necrobinderCardsChunk1.map (·.id) = necrobinderCardsChunk1Ids := rfl
private def necrobinderCardsChunk2Ids : List String := ["NO_ESCAPE", "OBLIVION", "PAGESTORM", "PARSE", "POKE", "PROTECTOR", "PULL_AGGRO", "PULL_FROM_BELOW", "PUTREFY", "RATTLE", "REANIMATE", "REAP", "REAPER_FORM", "REAVE", "RIGHT_HAND_HAND", "SACRIFICE", "SCOURGE", "SCULPTING_STRIKE", "SEANCE", "SENTRY_MODE", "SEVERANCE", "SHARED_FATE", "SHROUD", "SIC_EM", "SLEIGHT_OF_FLESH"]
private theorem necrobinderCardsChunk2Ids_eq : necrobinderCardsChunk2.map (·.id) = necrobinderCardsChunk2Ids := rfl
private def necrobinderCardsChunk3Ids : List String := ["SNAP", "SOULBOUND", "SOUL_STORM", "SOW", "SPIRIT_OF_ASH", "SPUR", "SQUEEZE", "STRIKE_NECROBINDER", "THE_SCYTHE", "TIMES_UP", "TRANSFIGURE", "UNDEATH", "UNDERWORLD", "UNLEASH", "VEILPIERCER", "WISP"]
private theorem necrobinderCardsChunk3Ids_eq : necrobinderCardsChunk3.map (·.id) = necrobinderCardsChunk3Ids := rfl
private theorem necrobinder_filter_eq : (allTagged.filter (fun x => x.1 == 3)).map Prod.snd = necrobinderCards.map (·.id) := by
  simp only [allTagged, necrobinderCards, List.filter_append, List.map_append, necrobinderCardsChunk0Ids_eq, necrobinderCardsChunk1Ids_eq, necrobinderCardsChunk2Ids_eq, necrobinderCardsChunk3Ids_eq]
  rfl
private def regentCardsChunk0Ids : List String := ["ALIGNMENT", "ARSENAL", "ASTRAL_PULSE", "BEAT_INTO_SHAPE", "BEGONE", "BIG_BANG", "BLACK_HOLE", "BOMBARDMENT", "BULWARK", "BUNDLE_OF_JOY", "CELESTIAL_MIGHT", "CHARGE", "CHILD_OF_THE_STARS", "CLOAK_OF_STARS", "COLLISION_COURSE", "COMET", "CONQUEROR", "CONSTELLATION", "CONVERGENCE", "COSMIC_INDIFFERENCE", "CRASH_LANDING", "CRESCENT_SPEAR", "CRUSH_UNDER", "DECISIONS_DECISIONS", "DEFEND_REGENT"]
private theorem regentCardsChunk0Ids_eq : regentCardsChunk0.map (·.id) = regentCardsChunk0Ids := rfl
private def regentCardsChunk1Ids : List String := ["DEVASTATE", "DYING_STAR", "FALLING_STAR", "FOREGONE_CONCLUSION", "FURNACE", "GAMMA_BLAST", "GATHER_LIGHT", "GENESIS", "GLIMMER", "GLITTERSTREAM", "GLOW", "GUARDS", "GUIDING_STAR", "HAMMER_TIME", "HEAVENLY_DRILL", "HEGEMONY", "HEIRLOOM_HAMMER", "HIDDEN_CACHE", "I_AM_INVINCIBLE", "KINGLY_KICK", "KINGLY_PUNCH", "KNOCKOUT_BLOW", "KNOW_THY_PLACE", "LARGESSE", "LUNAR_BLAST"]
private theorem regentCardsChunk1Ids_eq : regentCardsChunk1.map (·.id) = regentCardsChunk1Ids := rfl
private def regentCardsChunk2Ids : List String := ["MAKE_IT_SO", "MANIFEST_AUTHORITY", "METEOR_SHOWER", "MONARCHS_GAZE", "MONOLOGUE", "NEUTRON_AEGIS", "ORBIT", "PALE_BLUE_DOT", "PARRY", "PARTICLE_WALL", "PATTER", "PHOTON_CUT", "PILLAR_OF_CREATION", "PLOT", "PROPHESIZE", "QUASAR", "RADIATE", "REFINE_BLADE", "REFLECT", "RESONANCE", "ROYALTIES", "ROYAL_GAMBLE", "SEEKING_EDGE", "SEVEN_STARS", "SHINING_STRIKE"]
private theorem regentCardsChunk2Ids_eq : regentCardsChunk2.map (·.id) = regentCardsChunk2Ids := rfl
private def regentCardsChunk3Ids : List String := ["SOLAR_STRIKE", "SPECTRUM_SHIFT", "SPOILS_OF_BATTLE", "STARDUST", "STRIKE_REGENT", "SUMMON_FORTH", "SUPERMASSIVE", "SWORD_SAGE", "TERRAFORMING", "THE_SEALED_THRONE", "THE_SMITH", "TUTOR", "TYRANNY", "VENERATE", "VOID_FORM", "WROUGHT_IN_WAR"]
private theorem regentCardsChunk3Ids_eq : regentCardsChunk3.map (·.id) = regentCardsChunk3Ids := rfl
private theorem regent_filter_eq : (allTagged.filter (fun x => x.1 == 4)).map Prod.snd = regentCards.map (·.id) := by
  simp only [allTagged, regentCards, List.filter_append, List.map_append, regentCardsChunk0Ids_eq, regentCardsChunk1Ids_eq, regentCardsChunk2Ids_eq, regentCardsChunk3Ids_eq]
  rfl
private def foolCardsChunk0Ids : List String := ["ALL_IS_WELL", "ANGUISH", "ARCHERY", "ARROW_STAB", "BLOSSOM_SHOT", "BLOT_OUT_THE_SKY", "BOUNCE", "BOW_SMACK", "BRACE", "BRIGHTEN_UP", "CHO_BARBS", "CHO_CHORUS", "CHO_FIRM", "CHO_KI", "CHO_LIMBS", "CHO_READY", "CODA", "COMPOST", "COVERING_FIRE", "DEEP_STRETCH", "DEFEND_FOOL", "DISLIKE_YOU", "DIVINE_SHOT", "ECSTASY", "ENCORE"]
private theorem foolCardsChunk0Ids_eq : foolCardsChunk0.map (·.id) = foolCardsChunk0Ids := rfl
private def foolCardsChunk1Ids : List String := ["ENNUI", "ENRAPTURE", "ENSEMBLE", "EPIC_RETRIEVAL", "EXPLOSIVE_ARROWS", "FLORESCENCE", "FOOLISH_SHOT", "GROWTH", "HARMONIC_SHIELD", "HEAVY_SHOT", "HIDDEN_ROOTS", "HOBBLING_SHOT", "HONING", "JEST", "KI_CHANT", "KI_HOP", "KI_REST", "KI_VERSE", "KI_WHIP", "LOCKED_IN", "LOST_LUTE", "LULLABY", "MELODIC_SHOT", "MOTIF", "MOURNING_BLOW"]
private theorem foolCardsChunk1Ids_eq : foolCardsChunk1.map (·.id) = foolCardsChunk1Ids := rfl
private def foolCardsChunk2Ids : List String := ["MYTHIC_FORM", "NAIL", "NOCK", "PUNCH_OF_JOY", "QUICK_SHOT", "QUIETUS", "QUIVER", "RAIN_SHOT", "RAPID_SHOT", "RECALL", "REPEAT_SHOT", "RHYTHM_STRIKE", "RUMMAGE", "SELF_DEPRECATE", "SERRATED_ARROWS", "SHOW_OFF", "SIMPLETON", "SKY_SHOT", "SONG_PATH", "SORROWFUL_STRIKE", "STEADY_CADENCE", "STRIKE_FOOL", "TIMBER", "TRICK_SHOT", "TUNE"]
private theorem foolCardsChunk2Ids_eq : foolCardsChunk2.map (·.id) = foolCardsChunk2Ids := rfl
private def foolCardsChunk3Ids : List String := ["UPROOT", "VIOLENT_CHORD", "VITRIOL", "WAH_BLAST", "WAH_CHO", "WAH_CHO_KI", "WAH_HAMMER", "WAH_KI", "WAH_SWEEP", "WAH_SYMPHONY", "WAH_TOUCH", "WHISTLING_ARROWS", "WREST", "YAH", "YOGA"]
private theorem foolCardsChunk3Ids_eq : foolCardsChunk3.map (·.id) = foolCardsChunk3Ids := rfl
private theorem fool_filter_eq : (allTagged.filter (fun x => x.1 == 5)).map Prod.snd = foolCards.map (·.id) := by
  simp only [allTagged, foolCards, List.filter_append, List.map_append, foolCardsChunk0Ids_eq, foolCardsChunk1Ids_eq, foolCardsChunk2Ids_eq, foolCardsChunk3Ids_eq]
  rfl
private def colorlessCardsChunk0Ids : List String := ["ALCHEMIZE", "ANOINTED", "AUTOMATION", "BEACON_OF_HOPE", "BEAT_DOWN", "BELIEVE_IN_YOU", "BOLAS", "CALAMITY", "CATASTROPHE", "COORDINATE", "DARK_SHACKLES", "DISCOVERY", "DRAMATIC_ENTRANCE", "ENTROPY", "EQUILIBRIUM", "ETERNAL_ARMOR", "FASTEN", "FINESSE", "FISTICUFFS", "FLASH_OF_STEEL", "GANG_UP", "GOLD_AXE", "HAND_OF_GREED", "HIDDEN_GEM", "HUDDLE_UP"]
private theorem colorlessCardsChunk0Ids_eq : colorlessCardsChunk0.map (·.id) = colorlessCardsChunk0Ids := rfl
private def colorlessCardsChunk1Ids : List String := ["IMPATIENCE", "INTERCEPT", "JACKPOT", "JACK_OF_ALL_TRADES", "KNOCKDOWN", "LIFT", "MASTER_OF_STRATEGY", "MAYHEM", "MIMIC", "MIND_BLAST", "MY_SHINIES", "NOSTALGIA", "OMNISLICE", "PANACHE", "PANIC_BUTTON", "PREP_TIME", "PRODUCTION", "PROLONG", "PROWESS", "PURITY", "RALLY", "REND", "RESTLESSNESS", "ROLLING_BOULDER", "SALVO"]
private theorem colorlessCardsChunk1Ids_eq : colorlessCardsChunk1.map (·.id) = colorlessCardsChunk1Ids := rfl
private def colorlessCardsChunk2Ids : List String := ["SCRAWL", "SECRET_TECHNIQUE", "SECRET_WEAPON", "SEEKER_STRIKE", "SHOCKWAVE", "SPLASH", "STRATAGEM", "TAG_TEAM", "THE_BALL", "THE_BOMB", "THE_GAMBIT", "THINKING_AHEAD", "THRUMMING_HATCHET", "ULTIMATE_DEFEND", "ULTIMATE_STRIKE", "VOLLEY"]
private theorem colorlessCardsChunk2Ids_eq : colorlessCardsChunk2.map (·.id) = colorlessCardsChunk2Ids := rfl
private theorem colorless_filter_eq : (allTagged.filter (fun x => x.1 == 6)).map Prod.snd = colorlessCards.map (·.id) := by
  simp only [allTagged, colorlessCards, List.filter_append, List.map_append, colorlessCardsChunk0Ids_eq, colorlessCardsChunk1Ids_eq, colorlessCardsChunk2Ids_eq]
  rfl
private def tokensCardsChunk0Ids : List String := ["AMNESIA", "DEATH", "DISINTEGRATION", "FUEL", "GIANT_ROCK", "JOY", "JUDGEMENT", "JUSTICE", "LUMINESCE", "MIND_ROT", "MINION_DIVE_BOMB", "MINION_SACRIFICE", "MINION_STRIKE", "SHIV", "SLOTH", "SOUL", "SOVEREIGN_BLADE", "STRENGTH", "SWEEPING_GAZE", "TEMPERANCE", "THE_CHARIOT", "THE_DEVIL", "THE_EMPEROR", "THE_EMPRESS", "THE_FOOL"]
private theorem tokensCardsChunk0Ids_eq : tokensCardsChunk0.map (·.id) = tokensCardsChunk0Ids := rfl
private def tokensCardsChunk1Ids : List String := ["THE_HANGED_MAN", "THE_HERMIT", "THE_HIEROPHANT", "THE_HIGH_PRIESTESS", "THE_LOVERS", "THE_MAGICIAN", "THE_MOON", "THE_SHOT", "THE_STAR", "THE_SUN", "THE_TOWER", "THE_WORLD", "WASTE_AWAY", "WHEEL_OF_FORTUNE"]
private theorem tokensCardsChunk1Ids_eq : tokensCardsChunk1.map (·.id) = tokensCardsChunk1Ids := rfl
private theorem tokens_filter_eq : (allTagged.filter (fun x => x.1 == 7)).map Prod.snd = tokensCards.map (·.id) := by
  simp only [allTagged, tokensCards, List.filter_append, List.map_append, tokensCardsChunk0Ids_eq, tokensCardsChunk1Ids_eq]
  rfl
private def specialCardsChunk0Ids : List String := ["ABUNDANCE", "APOTHEOSIS", "APPARITION", "ASCENDERS_BANE", "BAD_LUCK", "BECKON", "BRIGHTEST_FLAME", "BURN", "BYRDONIS_EGG", "BYRD_SWOOP", "CALTROPS", "CLASH", "CLUMSY", "CURSE_OF_THE_BELL", "DAZED", "DEBRIS", "DEBT", "DECAY", "DEPRECATED_CARD", "DINGY_DAGGER", "DISTRACTION", "DOUBT", "DOWSING", "DUAL_WIELD", "ENLIGHTENMENT"]
private theorem specialCardsChunk0Ids_eq : specialCardsChunk0.map (·.id) = specialCardsChunk0Ids := rfl
private def specialCardsChunk1Ids : List String := ["ENTHRALLED", "ENTRENCH", "EXTERMINATE", "FEEDING_FRENZY", "FOLLY", "FRANTIC_ESCAPE", "GOD_BYRD", "GREED", "GUILTY", "HELLO_WORLD", "INFECTION", "INJURY", "LANTERN_KEY", "MAD_SCIENCE", "MAUL", "METAMORPHOSIS", "MIGHTY_SHIELD", "MIGHTY_WEAPON", "NEOWS_FURY", "NORMALITY", "OUTMANEUVER", "PECK", "POOR_SLEEP", "REBOUND", "REGRET"]
private theorem specialCardsChunk1Ids_eq : specialCardsChunk1.map (·.id) = specialCardsChunk1Ids := rfl
private def specialCardsChunk2Ids : List String := ["RELAX", "RIP_AND_TEAR", "SADNESS", "SHAME", "SLIMED", "SOOT", "SPOILS_MAP", "SPORE_MIND", "SQUASH", "STACK", "TORIC_TOUGHNESS", "TOXIC", "VOID", "WHISTLE", "WISH", "WITHER", "WOUND", "WRITHE"]
private theorem specialCardsChunk2Ids_eq : specialCardsChunk2.map (·.id) = specialCardsChunk2Ids := rfl
private theorem special_filter_eq : (allTagged.filter (fun x => x.1 == 8)).map Prod.snd = specialCards.map (·.id) := by
  simp only [allTagged, specialCards, List.filter_append, List.map_append, specialCardsChunk0Ids_eq, specialCardsChunk1Ids_eq, specialCardsChunk2Ids_eq]
  rfl

theorem allCardDefs_nodup : (allCardDefs.map (·.id)).Nodup := by
  have h := nodup_of_tag_partition allTagged allTagged_nodup [0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide)
  simp only [List.map_cons, List.map_nil,
    ironclad_filter_eq, silent_filter_eq, defect_filter_eq, necrobinder_filter_eq,
    regent_filter_eq, fool_filter_eq, colorless_filter_eq, tokens_filter_eq, special_filter_eq] at h
  simpa [allCardDefs, cardPools, List.map_flatten] using h

private theorem allChunks_modeled :
    [ ironcladCardsChunk0, ironcladCardsChunk1, ironcladCardsChunk2, ironcladCardsChunk3
    , silentCardsChunk0, silentCardsChunk1, silentCardsChunk2, silentCardsChunk3
    , defectCardsChunk0, defectCardsChunk1, defectCardsChunk2, defectCardsChunk3
    , necrobinderCardsChunk0, necrobinderCardsChunk1, necrobinderCardsChunk2, necrobinderCardsChunk3
    , regentCardsChunk0, regentCardsChunk1, regentCardsChunk2, regentCardsChunk3
    , foolCardsChunk0, foolCardsChunk1, foolCardsChunk2, foolCardsChunk3
    , colorlessCardsChunk0, colorlessCardsChunk1, colorlessCardsChunk2
    , tokensCardsChunk0, tokensCardsChunk1
    , specialCardsChunk0, specialCardsChunk1, specialCardsChunk2 ].all
      (fun chunk => chunk.all (·.onPlay.isSome)) = true := by decide

/-- Pure-kernel proof that all 717 vanilla cards have an explicit executable `onPlay` spec
    (including `inheritsEmptyOnPlay` unplayable/quest cards; zero `native_decide`). -/
theorem allCardDefs_allModeled : ∀ d ∈ allCardDefs, d.onPlay.isSome = true := by
  have hFlat : allCardDefs =
      [ ironcladCardsChunk0, ironcladCardsChunk1, ironcladCardsChunk2, ironcladCardsChunk3
      , silentCardsChunk0, silentCardsChunk1, silentCardsChunk2, silentCardsChunk3
      , defectCardsChunk0, defectCardsChunk1, defectCardsChunk2, defectCardsChunk3
      , necrobinderCardsChunk0, necrobinderCardsChunk1, necrobinderCardsChunk2, necrobinderCardsChunk3
      , regentCardsChunk0, regentCardsChunk1, regentCardsChunk2, regentCardsChunk3
      , foolCardsChunk0, foolCardsChunk1, foolCardsChunk2, foolCardsChunk3
      , colorlessCardsChunk0, colorlessCardsChunk1, colorlessCardsChunk2
      , tokensCardsChunk0, tokensCardsChunk1
      , specialCardsChunk0, specialCardsChunk1, specialCardsChunk2 ].flatten := by
    simp only [allCardDefs, cardPools, ironcladCards, silentCards, defectCards, necrobinderCards,
      regentCards, foolCards, colorlessCards, tokensCards, specialCards,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  intro d hd
  rw [hFlat, List.mem_flatten] at hd
  rcases hd with ⟨chunk, hChunk, hMem⟩
  have hChunkAll := (List.all_eq_true.mp allChunks_modeled) chunk hChunk
  exact (List.all_eq_true.mp hChunkAll) d hMem

theorem allCardDefs_modeled_length : (allCardDefs.filter (·.onPlay.isSome)).length = 717 := by
  have hEq : allCardDefs.filter (·.onPlay.isSome) = allCardDefs :=
    List.filter_eq_self.mpr allCardDefs_allModeled
  rw [hEq]
  exact allCardDefs_length

end Sts2Model.Content
