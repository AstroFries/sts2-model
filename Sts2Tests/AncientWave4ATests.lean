import Sts2Model

namespace Sts2Tests.AncientWave4ATests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content Sts2Model.Hook Sts2Model.Command

private def relics := List.map ModelId.mkRelic
private def start : MapCoord := ⟨3, 0⟩
private def normal : MapCoord := ⟨2, 1⟩
private def elite : MapCoord := ⟨4, 1⟩
private def solo (act : Nat) (asc : Nat := 0) : Except String Expedition := do
  let deck ← (List.range 15).mapM fun i =>
    (instantiateCard "STRIKE_IRONCLAD" 1 (i+1)).elim (.error "missing Strike") .ok
  let p : Player := { playerId := 1, creatureId := 101, characterId := ironcladCharacterId, deck }
  let actMap : ActMap :=
    { startPoint := start, bossPoint := ⟨3, 2⟩
      points := [⟨start, .ancient, [normal, elite]⟩, ⟨normal, .monster, []⟩, ⟨elite, .elite, []⟩] }
  return { currentHp := 37, maxHp := 81, actCount := 3
         , nav := { actMap, currentCoord := start
                  , runState := { runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43, gold := 99
                                , currentActIndex := act, ascensionLevel := asc, players := [p] } } }

private def send (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a
private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing persistent player"
  return p

private def fight (s : Expedition) (isElite : Bool := false) : Except String Expedition := do
  let left ← send s .leaveRoom
  let room ← send left (if isElite then .enterPoint elite .elite else .enterPoint normal .monster)
  let enemy : Creature :=
    { id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY"
      currentHp := 80, maxHp := 80 }
  send room (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [enemy] })

private def combat (s : Expedition) : Except String CombatState :=
  s.combat.elim (.error "missing combat") .ok

private def hero (s : Expedition) : Except String PlayerCombatState := do
  let some pcs := ((← combat s).findPlayer 1).bind (·.combatState) | throw "missing hand"
  return pcs

private def neowHp : Except String Bool := do
  let offers := relics ["NUTRITIOUS_OYSTER", "GOLDEN_PEARL", "SILKEN_TRESS"]
  let base ← solo 0 2
  let full ← (← solo 0 1).enterResolvedAncient "NEOW" offers
  let s ← base.enterResolvedAncient "NEOW" offers
  let oyster ← send s (.chooseAncientRelic 0)
  let pearl ← send s (.chooseAncientRelic 1)
  let tress ← send s (.chooseAncientRelic 2)
  return full.currentHp == 81 && s.currentHp == 64 && oyster.currentHp == 75 && oyster.maxHp == 92 &&
    pearl.nav.runState.gold == 249 && tress.nav.runState.gold == 0 &&
    s.nav.runState.rngSet == base.nav.runState.rngSet && !(send s .leaveRoom).isOk &&
    !(send oyster (.chooseAncientRelic 1)).isOk && (send oyster .leaveRoom).isOk

private def neowPools : Except String Bool := do
  let p ← player (← solo 0)
  let ok := fun a b c => validNeowOffers p (relics [a,b,c])
  let conflicts := [("GOLDEN_PEARL", "CURSED_PEARL"), ("NEW_LEAF", "LEAFY_POULTICE"),
    ("ARCANE_SCROLL", "HEFTY_TABLET"), ("PRECISE_SCISSORS", "PRECARIOUS_SHEARS"),
    ("LOST_COFFER", "NEOWS_SACRIFICE"), ("PHIAL_HOLSTER", "NEOWS_SACRIFICE"),
    ("SMALL_CAPSULE", "LARGE_CAPSULE"), ("LAVA_ROCK", "LARGE_CAPSULE")]
  let pairs := [("LAVA_ROCK", "SMALL_CAPSULE"), ("NUTRITIOUS_OYSTER", "STONE_HUMIDIFIER"),
    ("POMANDER", "NEOWS_TALISMAN")]
  return conflicts.all (fun (a,c) => !ok a "FISHING_ROD" c && ok a "FISHING_ROD" "SILVER_CRUCIBLE") &&
    pairs.all (fun (a,b) => !ok a b "NEOWS_BONES" && !ok b a "NEOWS_BONES") &&
    !ok "GOLDEN_PEARL" "GOLDEN_PEARL" "DOWSING_ROD" && !ok "DOWSING_ROD" "FISHING_ROD" "GOLDEN_PEARL"

private def neowUnlocks : Except String Bool := do
  let s ← solo 0
  let p ← player s
  let options := relics ["KALEIDOSCOPE", "SCROLL_BOXES", "SILVER_CRUCIBLE"]
  let locked := { p with unlockedEpochIds := some [] }
  let visit ← s.enterResolvedAncient "NEOW" options
  let silver ← send visit (.chooseAncientRelic 2)
  return !validNeowOffers locked options && validNeowOffers locked (options.set 0 (ModelId.mkRelic "WINGED_BOOTS")) &&
    !validNeowOffers p (options.set 0 (ModelId.mkRelic "MASSIVE_SCROLL")) &&
    !validNeowOffers p (options.set 0 (ModelId.mkCard "GOLDEN_PEARL")) &&
    !(send visit (.chooseAncientRelic 0)).isOk && !shouldGenerateTreasure vanillaRunRelicRegistry (← player silver)

private def conch : Except String Bool := do
  let v ← (← solo 0).enterResolvedAncient "NEOW" (relics ["BOOMING_CONCH", "NEW_LEAF", "NEOWS_BONES"])
  let s ← send v (.chooseAncientRelic 0)
  let standard ← hero (← fight s)
  let first ← fight s true
  let opening ← hero first
  let next ← hero (← send first (.combatInput .endTurn))
  return standard.energy == 3 && standard.piles.hand.length == 5 && opening.energy == 4 &&
    opening.piles.hand.length == 7 && next.energy == 3 && next.piles.hand.length == 5

private def darvActs : Except String Bool := do
  let act2 ← solo 1 2
  let act3 ← solo 2
  let book := relics ["RUNIC_PYRAMID", "BLACK_STAR", "DUSTY_TOME"]
  let limited := relics ["SOZU", "ECTOPLASM", "RUNIC_PYRAMID"]
  let v ← act2.enterResolvedAncient "DARV" limited
  let ready := { act3 with nav.playerRngs := [(1, { rewards := some (Rng.ofSeed 43) })] }
  let late ← ready.enterResolvedAncient "DARV" book
  let fight1 ← fight (← send late (.chooseAncientRelic 0))
  let hand := (← hero fight1).piles.hand
  let hand2 := (← hero (← send fight1 (.combatInput .endTurn))).piles.hand
  return v.currentHp == 72 && !(act3.enterResolvedAncient "DARV" limited).isOk &&
    !(ready.enterResolvedAncient "DARV" book.reverse).isOk && !(act3.enterResolvedAncient "DARV" book).isOk &&
    !(send late (.chooseAncientRelic 2 (some [1]))).isOk &&
    hand2.length == 10 && hand.all (fun c => hand2.any (·.instanceId == c.instanceId))

private def ectoplasm : Except String Bool := do
  let v ← (← solo 1).enterResolvedAncient "DARV" (relics ["BLACK_STAR", "ECTOPLASM", "ASTROLABE"])
  let picked ← send v (.chooseAncientRelic 1)
  let active ← fight picked
  let cs := gainPlayerGoldWithHooks (← combat active) vanillaBehaviorRegistry 1 23
  let restored ← send (← send (← send picked .leaveRoom) (.enterPoint normal .monster))
    (.restoreRewards [.independent (.gold 23)])
  let claimed ← send restored (.claimGold 0)
  return (← hero active).energy == 4 && (cs.findPlayer 1).any (·.gold == 99) && claimed.nav.runState.gold == 99

private def orobas : Except String Bool := do
  let base ← solo 1
  let p ← player base
  let slots := relics ["SEA_GLASS", "RADIANT_PEARL"] ++ [orobasLockedOption]
  let touch := slots.set 2 (ModelId.mkRelic "TOUCH_OF_OROBAS")
  let tooth := slots.set 2 (ModelId.mkRelic "ARCHAIC_TOOTH")
  let some bash := instantiateCard "BASH" 1 16 | throw "missing Bash"
  let starter := { p with relics := [{ modelId := ModelId.mkRelic "BURNING_BLOOD", rarity := .starter }] }
  let v ← base.enterResolvedAncient "OROBAS" slots (some silentCharacterId)
  let h ← hero (← fight (← send v (.chooseAncientRelic 1)))
  return !validOrobasOffers p touch && !validOrobasOffers p tooth && validOrobasOffers starter touch &&
    !validOrobasOffers starter slots && validOrobasOffers { p with deck := [bash] } tooth &&
    !(send v (.chooseAncientRelic 2)).isOk && h.piles.hand.length == 6 &&
    h.piles.hand.any (fun c => c.modelId == ModelId.mkCard "LUMINESCE" && c.deckVersionId.isNone)

private def tezcatara : Except String Bool := do
  let base ← solo 1
  let p ← player base
  let soup := relics ["NUTRITIOUS_SOUP", "STORYBOOK", "TOY_BOX"]
  let v ← base.enterResolvedAncient "TEZCATARA" (soup.set 0 (ModelId.mkRelic "VERY_HOT_COCOA"))
  let s ← fight (← send v (.chooseAncientRelic 0))
  return validTezcataraOffers p soup && !validTezcataraOffers { p with deck := p.deck.map fun c => { c with rarity := .rare } } soup &&
    !validTezcataraOffers p soup.reverse && (← hero s).energy == 7 && (← hero (← send s (.combatInput .endTurn))).energy == 3

private def tanx := relics ["SAI", "SPIKED_GAUNTLETS", "TRI_BOOMERANG"]

private def triSelection : Except String Bool := do
  let v ← (← solo 2).enterResolvedAncient "TANX" tanx
  let selected ← send v (.chooseAncientRelic 2 (some [8,1,4]))
  let deck := (← player selected).deck
  let enchanted := deck.filter fun c => c.enchantment.any fun e => e.modelId == ModelId.mkEnchantment "INSTINCT" && e.amount == 1
  return !(send v (.chooseAncientRelic 2)).isOk && !(send v (.chooseAncientRelic 2 (some [1,1,4]))).isOk &&
    !(send v (.chooseAncientRelic 0 (some [8,1,4]))).isOk && enchanted.map (·.instanceId) == [1,4,8] &&
    deck.map (·.instanceId) == (← player v).deck.map (·.instanceId) && (send selected .leaveRoom).isOk

private def tanxEligibility : Except String Bool := do
  let base ← solo 2
  let p ← player base
  let three := { p with deck := p.deck.take 3 }
  let v ← ({ base with nav.runState.players := [three] } : Expedition).enterResolvedAncient "TANX" tanx.reverse
  let result ← send v (.chooseAncientRelic 0)
  return (← player result).deck.all (·.enchantment.isSome) && !validTanxOffers { p with deck := p.deck.take 2 } tanx &&
    !validTanxOffers p (tanx.set 0 (ModelId.mkRelic "SPIKED_GAUNTLETS"))

private def tanxCombat : Except String Bool := do
  let v ← (← solo 2).enterResolvedAncient "TANX" tanx
  let sai ← fight (← send v (.chooseAncientRelic 0))
  let next ← send sai (.combatInput .endTurn)
  let gloves ← fight (← send v (.chooseAncientRelic 1))
  let cs ← combat gloves
  let some inflame := instantiateCard "INFLAME" 1 100 | throw "missing Inflame"
  let some strike := (← hero gloves).piles.hand.head? | throw "missing Strike"
  let cost := effectiveEnergyCost cs (vanillaBehaviorRegistry cs)
  return ((← combat sai).findCreature 101).any (·.block == 7) && ((← combat next).findCreature 101).any (·.block == 7) &&
    (← hero gloves).energy == 4 && cost inflame == 2 && cost strike == 1 && cost { inflame with ownerId := 2 } == 1

private def vakuu : Except String Bool := do
  let offers := relics ["FIDDLE", "DISTINGUISHED_CAPE", "MUSIC_BOX"]
  let base ← solo 2
  let v ← base.enterResolvedAncient "VAKUU" offers
  let s ← fight (← send v (.chooseAncientRelic 0))
  let cs ← combat s
  let some p := cs.findPlayer 1 | throw "missing owner"
  let enemy := { cs with currentSide := .enemy }
  return !(base.enterResolvedAncient "VAKUU" offers.reverse).isOk && !(send v (.chooseAncientRelic 1)).isOk &&
    (← hero s).piles.hand.length == 7 && !(shouldDraw cs (vanillaBehaviorRegistry cs) p false).1 &&
    (shouldDraw enemy (vanillaBehaviorRegistry enemy) p false).1

private def boundaries : Except String Bool := do
  let base ← solo 2
  let v ← base.enterResolvedAncient "TANX" tanx
  let left ← send (← send v (.chooseAncientRelic 0)) .leaveRoom
  return !(base.enterResolvedAncient "UNKNOWN" tanx).isOk && !((← solo 0).enterResolvedAncient "TANX" tanx).isOk &&
    !(({ base with isBlitz := true } : Expedition).enterResolvedAncient "TANX" tanx).isOk &&
    !(base.enterResolvedAncient "TANX" (tanx.take 2)).isOk && !(left.enterResolvedAncient "TANX" tanx).isOk

def allAncientWave4ATests : List (String × Bool) :=
  [ ("neow_reset_hp_and_pickups", neowHp.toOption == some true)
  , ("neow_curse_and_coin_exclusions", neowPools.toOption == some true)
  , ("neow_unlocks_and_first_treasure", neowUnlocks.toOption == some true)
  , ("booming_conch_elite_opening_only", conch.toOption == some true)
  , ("darv_shared_slots_and_retention", darvActs.toOption == some true)
  , ("ectoplasm_combat_and_reward_gold", ectoplasm.toOption == some true)
  , ("orobas_starters_and_locked_slot", orobas.toOption == some true)
  , ("tezcatara_soup_and_cocoa", tezcatara.toOption == some true)
  , ("tri_boomerang_selected_deck_identity", triSelection.toOption == some true)
  , ("tanx_pool_and_automatic_enchantment", tanxEligibility.toOption == some true)
  , ("tanx_sai_and_spiked_gauntlets", tanxCombat.toOption == some true)
  , ("vakuu_fiddle_owner_turn", vakuu.toOption == some true)
  , ("ancient_resolved_visit_boundaries", boundaries.toOption == some true) ]

end Sts2Tests.AncientWave4ATests
