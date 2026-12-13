/-
  Executable scenario & regression suite covering Wave 4 shared primitives,
  19 combat pool/potion/tinkering cards, `CURIOUS_POWER` / `IMPROVEMENT_POWER`,
  and strict coverage of all but the remaining quest cards.
-/
import Sts2Model
import Sts2Model.Run.Expedition
import Sts2Tests.Wave1Tests

namespace Sts2Tests.Wave4Tests

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook
open Sts2Model.Command
open Sts2Model.Combat
open Sts2Model.Content
open Sts2Model.Multiplayer
open Sts2Model.Run

private def mkCard! (entry : String) (pid : PlayerId := 1) (id : CardInstanceId)
    (upgraded : Bool := false) : CardInstance :=
  let base := (instantiateCard entry pid id).getD default
  if upgraded then (vanillaUpgradeCard base).toOption.getD base else base

private def mkPlayer (pid : PlayerId := 1) (cid : CreatureId := 101) (charEntry : String := "IRONCLAD")
    (energy : Nat := 6) (stars : Nat := 4)
    (hand : List CardInstance := []) (draw : List CardInstance := [])
    (discard : List CardInstance := []) (exhaust : List CardInstance := [])
    (deck : List CardInstance := [])
    (potions : List (Option PotionInstance) := [none, none, none])
    (relics : List RelicInstance := [])
    (unlockedEpochIds : Option (List String) := none) : Player :=
  { playerId := pid
  , creatureId := cid
  , characterId := ModelId.mkCharacter charEntry
  , baseMaxEnergy := energy
  , deck := deck
  , relics := relics
  , potions := potions
  , unlockedEpochIds := unlockedEpochIds
  , combatState := some
      { energy := energy
      , baseMaxEnergy := energy
      , stars := stars
      , turnNumber := 1
      , phase := .play
      , piles := { hand, draw, discard, exhaust }
      , orbQueue := { capacity := if charEntry == "DEFECT" then 3 else 0 } } }

private def mkAlly (id : CreatureId := 101) (pid : PlayerId := 1) (charEntry : String := "IRONCLAD")
    (hp : Nat := 70) (blk : Nat := 0) (powers : List PowerInstance := []) : Creature :=
  { id := id
  , modelId := ModelId.mkCharacter charEntry
  , side := .player
  , playerId := some pid
  , currentHp := hp
  , maxHp := max hp 70
  , block := blk
  , powers := powers }

private def mkEnemy (id : CreatureId := 200) (hp : Nat := 80) (blk : Nat := 0)
    (powers : List PowerInstance := []) : Creature :=
  { id := id
  , modelId := ModelId.mkMonster "BIG_DUMMY"
  , side := .enemy
  , currentHp := hp
  , maxHp := max hp 80
  , block := blk
  , monster := some { modelId := ModelId.mkMonster "BIG_DUMMY" }
  , powers := powers }

private def mkState (players : List Player) (allies : List Creature) (enemies : List Creature)
    (seed : UInt64 := 7777) (withGenRngs : Bool := true) : CombatState :=
  { combatId := 1
  , roundNumber := 1
  , currentSide := .player
  , isInProgress := true
  , players := players
  , allies := allies
  , enemies := enemies
  , rng := Rng.ofSeed seed
  , shuffleRng := some (Rng.ofSeed (seed + 1))
  , combatCardSelectionRng := some (Rng.ofSeed (seed + 2))
  , combatOrbsRng := some (Rng.ofSeed (seed + 3))
  , combatCardGenerationRng := if withGenRngs then some (Rng.ofSeed (seed + 4)) else none
  , combatPotionGenerationRng := if withGenRngs then some (Rng.ofSeed (seed + 5)) else none
  , nextInstanceId := 500 }

private def findCreature (cs : CombatState) (id : CreatureId) : Creature :=
  (cs.findCreature id).getD default

private def playerState (cs : CombatState) (pid : PlayerId := 1) : PlayerCombatState :=
  ((cs.findPlayer pid).bind (·.combatState)).getD default

private def playerPiles (cs : CombatState) (pid : PlayerId := 1) : PlayerPiles :=
  (playerState cs pid).piles

private def checkStrictCoverage : Bool :=
  let wave4Ids :=
    [ "INFERNAL_BLADE", "STOKE", "WHITE_NOISE", "BUNDLE_OF_JOY", "LARGESSE"
    , "MANIFEST_AUTHORITY", "QUASAR", "BLOT_OUT_THE_SKY", "ALCHEMIZE", "DISCOVERY"
    , "JACKPOT", "JACK_OF_ALL_TRADES", "SPLASH", "THE_HIEROPHANT", "THE_LOVERS"
    , "ABUNDANCE", "DISTRACTION", "MAD_SCIENCE", "METAMORPHOSIS" ]
  let modeled := (allCardDefs.filter (·.onPlay.isSome)).length == 717
  let unmodeled := (allCardDefs.filter (·.onPlay.isNone)).length == 0
  let poolsFull :=
    ironcladCards.length == 90 && ironcladCards.all (·.onPlay.isSome) &&
    silentCards.length == 91 && silentCards.all (·.onPlay.isSome) &&
    defectCards.length == 91 && defectCards.all (·.onPlay.isSome) &&
    necrobinderCards.length == 91 && necrobinderCards.all (·.onPlay.isSome) &&
    regentCards.length == 91 && regentCards.all (·.onPlay.isSome) &&
    foolCards.length == 90 && foolCards.all (·.onPlay.isSome) &&
    colorlessCards.length == 66 && colorlessCards.all (·.onPlay.isSome) &&
    tokensCards.length == 39 && (tokensCards.filter (·.onPlay.isSome)).length == 39 &&
    specialCards.length == 68 && (specialCards.filter (·.onPlay.isSome)).length == 68
  let waveOk := wave4Ids.length == 19 && wave4Ids.all fun id =>
    (lookupCardDef id).any (·.onPlay.isSome)
  let strictOk := Sts2Tests.Wave1Tests.checkQuestAndKnowledgeCards
  modeled && unmodeled && poolsFull && waveOk && strictOk

private def checkDirectPoolGenerationCards : Bool :=
  let reg := vanillaBehaviorRegistry default
  -- 1. INFERNAL_BLADE: 1 Ironclad combat-legal Attack, free this turn; error when generation RNG missing
  let ib := mkCard! "INFERNAL_BLADE" 1 10
  let csIb := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [ib]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rIb := execPlayCardHeadless vanillaEffectEnv csIb 1 10 none
  let ibNoRng := execPlayCardHeadless vanillaEffectEnv { csIb with combatCardGenerationRng := none } 1 10 none
  let ibHand := (playerPiles rIb.combat 1).hand
  let ibOk := rIb.accepted && ibHand.length == 1 && ibNoRng.error.isSome &&
    ibHand.all fun c =>
      c.cardType == .attack && effectiveEnergyCost rIb.combat reg c == 0 &&
        ironcladPoolCardIds.contains c.modelId.entry

  -- 2. STOKE+: exhausts entire hand and creates that many upgraded Ironclad cards; empty hand leaves RNG untouched
  let stUp := mkCard! "STOKE" 1 10 true
  let f1 := mkCard! "STRIKE_IRONCLAD" 1 11
  let f2 := mkCard! "DEFEND_IRONCLAD" 1 12
  let csStoke := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [stUp, f1, f2]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rStoke := execPlayCardHeadless vanillaEffectEnv csStoke 1 10 none
  let stHand := (playerPiles rStoke.combat 1).hand
  let csStokeEmpty := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [stUp]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rStokeEmpty := execPlayCardHeadless vanillaEffectEnv csStokeEmpty 1 10 none
  let stokeOk := rStoke.accepted && stHand.length == 2 &&
    (playerPiles rStoke.combat 1).exhaust.length == 2 &&
    stHand.all (fun c => c.upgradeLevel == 1 && ironcladPoolCardIds.contains c.modelId.entry) &&
    rStokeEmpty.accepted && rStokeEmpty.combat.combatCardGenerationRng == csStokeEmpty.combatCardGenerationRng

  -- 3. WHITE_NOISE: 1 Defect combat-legal Power, free this turn
  let wn := mkCard! "WHITE_NOISE" 1 10
  let csWn := mkState [mkPlayer 1 101 "DEFECT" 6 0 [wn]] [mkAlly 101 1 "DEFECT"] [mkEnemy 200]
  let rWn := execPlayCardHeadless vanillaEffectEnv csWn 1 10 none
  let wnHand := (playerPiles rWn.combat 1).hand
  let wnOk := rWn.accepted && wnHand.length == 1 &&
    wnHand.all fun c => c.cardType == .power && effectiveEnergyCost rWn.combat reg c == 0 &&
      defectPoolCardIds.contains c.modelId.entry

  -- 4. BUNDLE_OF_JOY+: 4 distinct Colorless combat-legal cards (solo excludes MP-only)
  let boj := mkCard! "BUNDLE_OF_JOY" 1 10 true
  let csBoj := mkState [mkPlayer 1 101 "REGENT" 6 0 [boj]] [mkAlly 101 1 "REGENT"] [mkEnemy 200]
  let rBoj := execPlayCardHeadless vanillaEffectEnv csBoj 1 10 none
  let bojHand := (playerPiles rBoj.combat 1).hand
  let bojIds := bojHand.map (·.modelId.entry)
  let soloColorless := vanillaCombatCardPool lookupCardDef .colorless (mkPlayer 1 101 "REGENT") false .all
  let mpColorless := vanillaCombatCardPool lookupCardDef .colorless (mkPlayer 1 101 "REGENT") true .all
  let bojOk := rBoj.accepted && bojHand.length == 4 && bojIds.eraseDups.length == 4 &&
    bojIds.all (fun id => soloColorless.contains id && id != "ALCHEMIZE" && id != "HAND_OF_GREED") &&
    !soloColorless.contains "COORDINATE" && mpColorless.contains "COORDINATE"

  -- 5. LARGESSE+ (MP): target ally P2 gets upgraded Colorless card in P2 hand, creator recorded as P1
  let lar := mkCard! "LARGESSE" 1 10 true
  let csLar := mkState [mkPlayer 1 101 "REGENT" 6 0 [lar], mkPlayer 2 102 "SILENT" 6 0 []]
    [mkAlly 101 1 "REGENT", mkAlly 102 2 "SILENT"] [mkEnemy 200]
  let rLar := execPlayCardHeadless vanillaEffectEnv csLar 1 10 (some 102)
  let p2Hand := (playerPiles rLar.combat 2).hand
  let larOk := rLar.accepted && p2Hand.length == 1 &&
    p2Hand.all (fun c => c.ownerId == 2 && c.upgradeLevel == 1 && colorlessPoolCardIds.contains c.modelId.entry) &&
    rLar.combat.history.any fun
      | .cardGenerated _ _ m creator => m.entry == (p2Hand.head?.map (·.modelId.entry)).getD "" && creator == some 1
      | _ => false

  -- 6. MANIFEST_AUTHORITY+: gains 8 block & creates 1 upgraded Colorless card
  let ma := mkCard! "MANIFEST_AUTHORITY" 1 10 true
  let csMa := mkState [mkPlayer 1 101 "REGENT" 6 0 [ma]] [mkAlly 101 1 "REGENT"] [mkEnemy 200]
  let rMa := execPlayCardHeadless vanillaEffectEnv csMa 1 10 none
  let maOk := rMa.accepted && (findCreature rMa.combat 101).block == 8 &&
    (playerPiles rMa.combat 1).hand.length == 1 &&
    (playerPiles rMa.combat 1).hand.all (·.upgradeLevel == 1)

  -- 7. BLOT_OUT_THE_SKY: generates 1 Fool `.shoot`-tagged card, free this turn
  let bots := mkCard! "BLOT_OUT_THE_SKY" 1 10
  let csBots := mkState [mkPlayer 1 101 "FOOL" 6 0 [bots]] [mkAlly 101 1 "FOOL"] [mkEnemy 200]
  let rBots := execPlayCardHeadless vanillaEffectEnv csBots 1 10 none
  let botsOk := rBots.accepted && (playerPiles rBots.combat 1).hand.length == 1 &&
    (playerPiles rBots.combat 1).hand.all fun c =>
      c.hasTag .shoot && effectiveEnergyCost rBots.combat reg c == 0

  -- 8. JACKPOT+: deals 30 dmg & creates 3 upgraded 0-cost non-X cards from own pool
  let jp := mkCard! "JACKPOT" 1 10 true
  let csJp := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [jp]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200 100]
  let rJp := execPlayCardHeadless vanillaEffectEnv csJp 1 10 (some 200)
  let jpHand := (playerPiles rJp.combat 1).hand
  let jpOk := rJp.accepted && (findCreature rJp.combat 200).currentHp == 70 && jpHand.length == 3 &&
    jpHand.all fun c =>
      c.energyCost.canonical == 0 && !c.energyCost.costsX && c.upgradeLevel == 1 &&
        ironcladPoolCardIds.contains c.modelId.entry

  -- 9. JACK_OF_ALL_TRADES+: adds 2 distinct Colorless cards, never itself
  let joat := mkCard! "JACK_OF_ALL_TRADES" 1 10 true
  let csJoat := mkState [mkPlayer 1 101 "SILENT" 6 0 [joat]] [mkAlly 101 1 "SILENT"] [mkEnemy 200]
  let rJoat := execPlayCardHeadless vanillaEffectEnv csJoat 1 10 none
  let joatHand := (playerPiles rJoat.combat 1).hand
  let joatOk := rJoat.accepted && joatHand.length == 2 &&
    (joatHand.map (·.modelId.entry)).eraseDups.length == 2 &&
    joatHand.all (·.modelId.entry != "JACK_OF_ALL_TRADES")

  -- 10. THE_HIEROPHANT+: 4 distinct Colorless cards with -1 energy cost this turn or until played
  let hier := mkCard! "THE_HIEROPHANT" 1 10 true
  let csHier := mkState [mkPlayer 1 101 "FOOL" 6 0 [hier]] [mkAlly 101 1 "FOOL"] [mkEnemy 200]
  let rHier := execPlayCardHeadless vanillaEffectEnv csHier 1 10 none
  let hierHand := (playerPiles rHier.combat 1).hand
  let hierOk := rHier.accepted && hierHand.length == 4 &&
    (hierHand.map (·.modelId.entry)).eraseDups.length == 4 &&
    hierHand.all fun c =>
      let canon := max 0 c.energyCost.canonical
      let eff := (effectiveEnergyCost rHier.combat reg c).toNat
      canon == 0 && eff == 0 || eff + 1 == canon

  -- 11. THE_LOVERS+: fills hand to 10 from other characters (or own pool if only Ironclad unlocked)
  let lov := mkCard! "THE_LOVERS" 1 10 true
  let k1 := mkCard! "STRIKE_SILENT" 1 11
  let k2 := mkCard! "DEFEND_SILENT" 1 12
  let csLov := mkState [mkPlayer 1 101 "SILENT" 6 0 [lov, k1, k2]] [mkAlly 101 1 "SILENT"] [mkEnemy 200]
  let rLov := execPlayCardHeadless vanillaEffectEnv csLov 1 10 none
  let lovNew := (playerPiles rLov.combat 1).hand.filter (fun c => c.instanceId ≥ 500)
  let csLovLocked := mkState
    [mkPlayer 1 101 "IRONCLAD" 6 0 [mkCard! "THE_LOVERS" 1 10] [] [] [] [] [none, none, none] [] (some [])]
    [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rLovLocked := execPlayCardHeadless vanillaEffectEnv csLovLocked 1 10 none
  let lovOk := rLov.accepted && (playerPiles rLov.combat 1).hand.length == 10 && lovNew.length == 8 &&
    lovNew.all (fun c => c.upgradeLevel == 1 && !silentPoolCardIds.contains c.modelId.entry) &&
    rLovLocked.accepted && (playerPiles rLovLocked.combat 1).hand.length == 10 &&
    (playerPiles rLovLocked.combat 1).hand.all (fun c => ironcladPoolCardIds.contains c.modelId.entry)

  -- 12. DISTRACTION & METAMORPHOSIS+
  let dis := mkCard! "DISTRACTION" 1 10
  let csDis := mkState [mkPlayer 1 101 "SILENT" 6 0 [dis]] [mkAlly 101 1 "SILENT"] [mkEnemy 200]
  let rDis := execPlayCardHeadless vanillaEffectEnv csDis 1 10 none
  let disHand := (playerPiles rDis.combat 1).hand
  let disOk := rDis.accepted && disHand.length == 1 &&
    disHand.all fun c => c.cardType == .skill && effectiveEnergyCost rDis.combat reg c == 0 &&
      silentPoolCardIds.contains c.modelId.entry

  let mCard := mkCard! "METAMORPHOSIS" 1 10 true
  let csMeta := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [mCard]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rMeta := execPlayCardHeadless vanillaEffectEnv csMeta 1 10 none
  let metaDraw := (playerPiles rMeta.combat 1).draw
  let metaOk := rMeta.accepted && (playerPiles rMeta.combat 1).exhaust.length == 1 &&
    metaDraw.length == 5 &&
    metaDraw.all fun c =>
      c.cardType == .attack && effectiveEnergyCost rMeta.combat reg c == 0 &&
        c.endOfTurnCleanup.energyCost.getResolved false == 0

  ibOk && stokeOk && wnOk && bojOk && larOk && maOk && botsOk && jpOk &&
    joatOk && hierOk && lovOk && disOk && metaOk

private def checkChooseScreenAndAlchemize : Bool :=
  let reg := vanillaBehaviorRegistry default
  -- 1. QUASAR+: offers 3 upgraded Colorless cards, not automatic; picks index 1 or skips cleanly
  let q := mkCard! "QUASAR" 1 10 true
  let csQ := mkState [mkPlayer 1 101 "REGENT" 6 4 [q]] [mkAlly 101 1 "REGENT"] [mkEnemy 200]
  let rQ := execPlayCardHeadless vanillaEffectEnv csQ 1 10 none
  let qOk := match rQ.pending with
    | some p =>
        !p.automatic && p.candidates.length == 3 && !p.accepts rQ.combat 1 p.choiceId (.index 3) &&
        match p.action with
        | .chooseOfferedCard offered true false =>
            offered.length == 3 && offered.all (·.upgradeLevel == 1) &&
            match resumeCardPlay vanillaEffectEnv rQ.combat p 0 [(1, p.choiceId, .index 1)] rQ.sync,
                  resumeCardPlay vanillaEffectEnv rQ.combat p 0 [(1, p.choiceId, .skipped)] rQ.sync with
            | .ok picked, .ok skipped =>
                (playerPiles picked.combat 1).hand.map (·.instanceId) == [offered[1]!.instanceId] &&
                (playerPiles picked.combat 1).discard.length == 1 &&
                (playerPiles skipped.combat 1).hand.isEmpty &&
                (playerPiles skipped.combat 1).discard.length == 1
            | _, _ => false
        | _ => false
    | none => false

  -- 2. DISCOVERY & DISCOVERY+: exhausts base, discards upgraded; chosen card is free this turn
  let dBase := mkCard! "DISCOVERY" 1 10
  let dUp := mkCard! "DISCOVERY" 1 10 true
  let csD := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [dBase]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rD := execPlayCardHeadless vanillaEffectEnv csD 1 10 none
  let dResOk := match rD.pending with
    | some p => match resumeCardPlay vanillaEffectEnv rD.combat p 0 [(1, p.choiceId, .index 0)] rD.sync with
        | .ok res =>
            (playerPiles res.combat 1).exhaust.length == 1 &&
            (playerPiles res.combat 1).hand.length == 1 &&
            (playerPiles res.combat 1).hand.all (fun c => effectiveEnergyCost res.combat reg c == 0)
        | .error _ => false
    | none => false
  let csDUp := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [dUp]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rDUp := execPlayCardHeadless vanillaEffectEnv csDUp 1 10 none
  let dUpOk := match rDUp.pending with
    | some p => match resumeCardPlay vanillaEffectEnv rDUp.combat p 0 [(1, p.choiceId, .skipped)] rDUp.sync with
        | .ok res => (playerPiles res.combat 1).discard.length == 1 && (playerPiles res.combat 1).exhaust.isEmpty
        | .error _ => false
    | none => false

  -- 3. SPLASH+: 3 upgraded other-character Attacks, free this turn when picked
  let sp := mkCard! "SPLASH" 1 10 true
  let csSp := mkState [mkPlayer 1 101 "SILENT" 6 0 [sp]] [mkAlly 101 1 "SILENT"] [mkEnemy 200]
  let rSp := execPlayCardHeadless vanillaEffectEnv csSp 1 10 none
  let spOk := match rSp.pending with
    | some p => match p.action, resumeCardPlay vanillaEffectEnv rSp.combat p 0 [(1, p.choiceId, .index 2)] rSp.sync with
        | .chooseOfferedCard offered true true, .ok res =>
            offered.all (fun c => c.cardType == .attack && c.upgradeLevel == 1 && !silentPoolCardIds.contains c.modelId.entry) &&
            (playerPiles res.combat 1).hand.all (fun c => effectiveEnergyCost res.combat reg c == 0)
        | _, _ => false
    | none => false

  -- 4. ABUNDANCE (unupgraded): always upgrades all 3 Powers, rejects .skipped, makes picked free this turn
  let ab := mkCard! "ABUNDANCE" 1 10
  let csAb := mkState [mkPlayer 1 101 "DEFECT" 6 0 [ab]] [mkAlly 101 1 "DEFECT"] [mkEnemy 200]
  let rAb := execPlayCardHeadless vanillaEffectEnv csAb 1 10 none
  let abOk := match rAb.pending with
    | some p => match p.action, resumeCardPlay vanillaEffectEnv rAb.combat p 0 [(1, p.choiceId, .skipped)] rAb.sync,
          resumeCardPlay vanillaEffectEnv rAb.combat p 0 [(1, p.choiceId, .index 0)] rAb.sync with
        | .chooseOfferedCard offered false true, .error _, .ok res =>
            !p.accepts rAb.combat 1 p.choiceId .skipped &&
            offered.all (fun c => c.cardType == .power && c.upgradeLevel == 1 && defectPoolCardIds.contains c.modelId.entry) &&
            (playerPiles res.combat 1).hand.all (fun c => effectiveEnergyCost res.combat reg c == 0)
        | _, _, _ => false
    | none => false

  -- 5. ALCHEMIZE+: procures combat-legal potion in first empty slot; full belt no-ops; Sozu hook blocks; no-RNG errors
  let alc := mkCard! "ALCHEMIZE" 1 10 true
  let forbidden := ["FAIRY_IN_A_BOTTLE", "FRUIT_JUICE", "REGEN_POTION"]
  let seedsOk := (List.range 12).all fun i =>
    let cs := mkState [mkPlayer 1 101 "SILENT" 6 0 [alc] [] [] [] [] [some { modelId := ModelId.mkPotion "FIRE_POTION" }, none, none]]
      [mkAlly 101 1 "SILENT"] [mkEnemy 200] (9000 + UInt64.ofNat i * 17)
    let r := execPlayCardHeadless vanillaEffectEnv cs 1 10 none
    match r.combat.findPlayer 1 with
    | some pl => match pl.potions with
        | [some _, some p2, none] => !forbidden.contains p2.modelId.entry
        | _ => false
    | none => false
  let csFull := mkState [mkPlayer 1 101 "SILENT" 6 0 [alc] [] [] [] []
      [some { modelId := ModelId.mkPotion "FIRE_POTION" }, some { modelId := ModelId.mkPotion "BLOCK_POTION" }, some { modelId := ModelId.mkPotion "ENERGY_POTION" }]]
    [mkAlly 101 1 "SILENT"] [mkEnemy 200]
  let rFull := execPlayCardHeadless vanillaEffectEnv csFull 1 10 none
  let fullOk := rFull.accepted && (rFull.combat.findPlayer 1).any (·.potions.length == 3)
  let noProcureEnv : EffectEnv :=
    { vanillaEffectEnv with behaviorReg := fun cs mid =>
        if mid == ModelId.mkRelic "SOZU" then
          { vanillaBehaviorRegistry cs mid with shouldProcurePotion := fun ctx _ _ p => ctx.playerId != some p.playerId }
        else vanillaBehaviorRegistry cs mid }
  let csSozu := mkState [mkPlayer 1 101 "SILENT" 6 0 [alc] [] [] [] [] [none, none, none] [{ modelId := ModelId.mkRelic "SOZU" }]]
    [mkAlly 101 1 "SILENT"] [mkEnemy 200]
  let rSozu := execPlayCardHeadless noProcureEnv csSozu 1 10 none
  let sozuOk := rSozu.accepted && (rSozu.combat.findPlayer 1).any (·.potions.all Option.isNone)
  let rNoPotRng := execPlayCardHeadless vanillaEffectEnv { csSozu with combatPotionGenerationRng := none } 1 10 none
  let lockedPots := vanillaCombatPotionPool (mkPlayer 1 101 "IRONCLAD" 6 0 [] [] [] [] [] [none] [] (some []))
  let unlockedPots := vanillaCombatPotionPool (mkPlayer 1 101 "IRONCLAD" 6 0 [] [] [] [] [] [none] [] none)
  let potEpochOk := !lockedPots.any (·.1 == "BLOOD_POTION") && unlockedPots.any (·.1 == "BLOOD_POTION")

  qOk && dResOk && dUpOk && spOk && abOk && seedsOk && fullOk && sozuOk && rNoPotRng.error.isSome && potEpochOk

private def checkMadScienceAndPowers : Bool :=
  -- 1. Attack + VIOLENCE (3x12 = 36), SAPPING (+2 Weak +2 Vuln), CHOKING (+6 Strangle)
  let msVio := configureMadScience (mkCard! "MAD_SCIENCE" 1 10 true) .attack "VIOLENCE"
  let csVio := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [msVio]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200 100]
  let rVio := execPlayCardHeadless vanillaEffectEnv csVio 1 10 (some 200)
  let vioOk := msVio.hasKeyword .innate && rVio.accepted && (findCreature rVio.combat 200).currentHp == 64

  let msSap := configureMadScience (mkCard! "MAD_SCIENCE" 1 10) .attack "SAPPING"
  let csSap := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [msSap]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200 100]
  let rSap := execPlayCardHeadless vanillaEffectEnv csSap 1 10 (some 200)
  let sapOk := rSap.accepted && (findCreature rSap.combat 200).currentHp == 88 &&
    (findCreature rSap.combat 200).getPowerAmount (ModelId.mkPower "WEAK_POWER") == 2 &&
    (findCreature rSap.combat 200).getPowerAmount (ModelId.mkPower "VULNERABLE_POWER") == 2

  let msChoke := configureMadScience (mkCard! "MAD_SCIENCE" 1 10) .attack "CHOKING"
  let csChoke := mkState [mkPlayer 1 101 "SILENT" 6 0 [msChoke]] [mkAlly 101 1 "SILENT"] [mkEnemy 200 100]
  let rChoke := execPlayCardHeadless vanillaEffectEnv csChoke 1 10 (some 200)
  let chokeOk := rChoke.accepted && (findCreature rChoke.combat 200).currentHp == 88 &&
    (findCreature rChoke.combat 200).getPowerAmount (ModelId.mkPower "STRANGLE_POWER") == 6

  -- 2. Skill + ENERGIZED (+8 blk +2 energy), WISDOM (+8 blk +draw 3), CHAOS (+8 blk +1 free char card)
  let msEn := configureMadScience (mkCard! "MAD_SCIENCE" 1 10) .skill "ENERGIZED"
  let csEn := mkState [mkPlayer 1 101 "IRONCLAD" 3 0 [msEn]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rEn := execPlayCardHeadless vanillaEffectEnv csEn 1 10 none
  let enOk := rEn.accepted && (findCreature rEn.combat 101).block == 8 && (playerState rEn.combat 1).energy == 4

  let msWis := configureMadScience (mkCard! "MAD_SCIENCE" 1 10) .skill "WISDOM"
  let draws := (List.range 4).map fun i => mkCard! "STRIKE_IRONCLAD" 1 (20 + i)
  let csWis := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [msWis] draws] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rWis := execPlayCardHeadless vanillaEffectEnv csWis 1 10 none
  let wisOk := rWis.accepted && (findCreature rWis.combat 101).block == 8 && (playerPiles rWis.combat 1).hand.length == 3

  let msCh := configureMadScience (mkCard! "MAD_SCIENCE" 1 10) .skill "CHAOS"
  let csCh := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [msCh]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rCh := execPlayCardHeadless vanillaEffectEnv csCh 1 10 none
  let chHand := (playerPiles rCh.combat 1).hand
  let chOk := rCh.accepted && (findCreature rCh.combat 101).block == 8 && chHand.length == 1 &&
    chHand.all fun c => effectiveEnergyCost rCh.combat (vanillaBehaviorRegistry default) c == 0

  -- 3. Power + EXPERTISE, CURIOUS (reduces Power energy cost), IMPROVEMENT (upgrades random deck card on victory)
  let msExp := configureMadScience (mkCard! "MAD_SCIENCE" 1 10) .power "EXPERTISE"
  let msCur := configureMadScience (mkCard! "MAD_SCIENCE" 1 11) .power "CURIOUS"
  let dem := mkCard! "DEMON_FORM" 1 12 -- 3 cost Power -> 2 cost under CURIOUS_POWER
  let csCur := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [msExp, msCur, dem]] [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200]
  let rExp := execPlayCardHeadless vanillaEffectEnv csCur 1 10 none
  let rCur := execPlayCardHeadless vanillaEffectEnv rExp.combat 1 11 none
  let demCostReduced := effectiveEnergyCost rCur.combat (vanillaBehaviorRegistry rCur.combat) dem == 2
  let rDem := execPlayCardHeadless vanillaEffectEnv rCur.combat 1 12 none
  let curOk := rExp.accepted && rCur.accepted && rDem.accepted && demCostReduced &&
    (playerState rCur.combat 1).energy == 4 &&
    (playerState rDem.combat 1).energy == 2 &&
    (findCreature rDem.combat 101).getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 2 &&
    (findCreature rDem.combat 101).getPowerAmount (ModelId.mkPower "DEXTERITY_POWER") == 2 &&
    (findCreature rDem.combat 101).getPowerAmount (ModelId.mkPower "CURIOUS_POWER") == 1

  let msImp := configureMadScience (mkCard! "MAD_SCIENCE" 1 10) .power "IMPROVEMENT"
  let fin := mkCard! "STRIKE_IRONCLAD" 1 11 -- 6 dmg kills 5 HP enemy -> AfterCombatEnd
  let deckCards := [mkCard! "STRIKE_IRONCLAD" 1 40, mkCard! "BASH" 1 41]
  let csImp := mkState [mkPlayer 1 101 "IRONCLAD" 6 0 [msImp, fin] [] [] [] deckCards]
    [mkAlly 101 1 "IRONCLAD"] [mkEnemy 200 5]
  let rImp := execPlayCardHeadless vanillaEffectEnv csImp 1 10 none
  let rFin := execPlayCardHeadless vanillaEffectEnv rImp.combat 1 11 (some 200)
  let impOk := rImp.accepted && rFin.accepted && rFin.outcome == .victory &&
    ((rFin.combat.findPlayer 1).elim 0 (fun p => (p.deck.filter (·.upgradeLevel == 1)).length)) == 1

  vioOk && sapOk && chokeOk && enOk && wisOk && chOk && curOk && impOk

def allWave4Tests : List (String × Bool) :=
  [ ("wave4_strict_coverage", checkStrictCoverage)
  , ("wave4_direct_pool_generation_cards", checkDirectPoolGenerationCards)
  , ("wave4_choose_screen_and_alchemize", checkChooseScreenAndAlchemize)
  , ("wave4_mad_science_and_powers", checkMadScienceAndPowers) ]

end Sts2Tests.Wave4Tests
