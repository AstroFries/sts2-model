import Sts2Model

namespace Sts2Tests.EventRelicWave4B11Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook Sts2Model.Command Sts2Model.Combat Sts2Model.Run Sts2Model.Content

private def step (s : Expedition) (a : ExpeditionAction) := s.step vanillaEffectEnv a

private def mkRelic (id : String) : RelicInstance :=
  let mid := ModelId.mkRelic id
  let beh := vanillaRunRelicRegistry mid
  { modelId := mid, rarity := beh.rarity.getD .event, counter := beh.initialCounter }

private def startBase (act : Nat) (ids : List String) (items : List String := [])
    (charId : ModelId := ironcladCharacterId) : Except String Expedition := do
  let route : ActMap :=
    { startPoint := ⟨3, 0⟩, bossPoint := ⟨3, 4⟩
      points :=
        [ ⟨⟨3, 0⟩, .ancient, [⟨3, 1⟩]⟩
        , ⟨⟨3, 1⟩, .monster, [⟨3, 2⟩]⟩
        , ⟨⟨3, 2⟩, .monster, [⟨3, 3⟩]⟩
        , ⟨⟨3, 3⟩, .restSite, [⟨3, 4⟩]⟩
        , ⟨⟨3, 4⟩, .monster, []⟩ ] }
  let deck ← ids.zipIdx.mapM fun (id, i) => (instantiateCard id 1 (i + 1)).elim (.error s!"missing {id}") .ok
  let p : Player := { playerId := 1, creatureId := 101, characterId := charId, deck, relics := items.map mkRelic }
  let streams : PlayerRunRngs :=
    { rewards := some (Rng.ofSeed 67), transformations := some (Rng.ofSeed 813)
    , nonCombatGeneration := some (Rng.ofSeed 3), shops := some (Rng.ofSeed 9) }
  return { currentHp := 75, maxHp := 80, actCount := 3
           nav := { actMap := route, currentCoord := ⟨3, 0⟩, playerRngs := [(1, streams)]
                    runState := { currentActIndex := act, players := [p], runSeed := 43
                                  rngSet := RunRngSet.fromNativeSeed 43 } } }

private def player (s : Expedition) : Except String Player := do
  let [p] := s.nav.runState.players | throw "missing player"
  return p

private def fightWith (s : Expedition) (coord : MapCoord) (enemies : List Creature)
    (fromMap : Bool := false) : Except String Expedition := do
  let base ← if fromMap then pure s else step s .leaveRoom
  let r ← step base (.enterPoint coord .monster)
  step r (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies })

private def fight (s : Expedition) (coord : MapCoord) (hp : Nat := 100)
    (fromMap : Bool := false) : Except String Expedition :=
  fightWith s coord [{ id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := hp, maxHp := hp }] fromMap

private def pcs (s : Expedition) : Except String PlayerCombatState := do
  let some p := s.combat.bind (·.findPlayer 1) | throw "missing player"
  p.combatState.elim (.error "missing combat state") .ok

private def winDummy (s : Expedition) : Except String Expedition := do
  let some atk := (← pcs s).piles.hand.find? (·.cardType == .attack) | throw "missing attack"
  step (← step s (.combatInput (.playCard atk.instanceId (some 2)))) .leaveRewards

/-- 1. `HISTORY_COURSE`: Turn 2 auto-plays a non-exhausting dupe of Turn 1's last non-dupe Attack
    and vanishes it to `.none`; Turn 3 skips Turn 2's dupe. -/
private def historyCourseTest : Except String Bool := do
  let s0 ← startBase 0 ["STRIKE_IRONCLAD", "FEED", "DEFEND_IRONCLAD", "STRIKE_IRONCLAD", "STRIKE_IRONCLAD"]
    ["HISTORY_COURSE"]
  let c1 ← fight { s0 with nav.visited := [⟨3, 0⟩] } ⟨3, 1⟩ 100 true
  let hpT1 := (c1.combat.bind (·.findCreature 2)).map (·.currentHp)
  let some strike := (← pcs c1).piles.hand.find? (·.modelId.entry == "STRIKE_IRONCLAD") | throw "missing strike"
  let afterStrike ← step c1 (.combatInput (.playCard strike.instanceId (some 2)))
  let some feed := (← pcs afterStrike).piles.hand.find? (·.modelId.entry == "FEED") | throw "missing feed"
  let afterFeed ← step afterStrike (.combatInput (.playCard feed.instanceId (some 2)))
  let some defCard := (← pcs afterFeed).piles.hand.find? (·.modelId.entry == "DEFEND_IRONCLAD") | throw "missing defend"
  let afterDef ← step afterFeed (.combatInput (.playCard defCard.instanceId none))
  let t2 ← step afterDef (.combatInput .endTurn)
  let hpT2 := (t2.combat.bind (·.findCreature 2)).map (·.currentHp)
  let pcsT2 ← pcs t2
  let t2DupeRecorded := t2.combat.any fun cs =>
    cs.history.any fun e => match e with
      | .cardPlayFinished stamp play _ _ _ =>
          stamp.round == 2 && play.isAutoPlay &&
            play.cardSnapshot.any (fun c => c.modelId.entry == "FEED" && c.isDupe && !c.hasKeyword .exhaust)
      | _ => false
  let t3 ← step t2 (.combatInput .endTurn)
  let hpT3 := (t3.combat.bind (·.findCreature 2)).map (·.currentHp)
  return hpT1 == some 100 &&
    hpT2 == some 74 &&
    pcsT2.piles.exhaust.countP (·.modelId.entry == "FEED") == 1 &&
    pcsT2.piles.discard.countP (·.modelId.entry == "FEED") == 0 &&
    pcsT2.piles.hand.countP (·.modelId.entry == "FEED") == 0 &&
    pcsT2.piles.draw.countP (·.modelId.entry == "FEED") == 0 &&
    t2DupeRecorded &&
    hpT3 == some 74

/-- 2. `PAELS_EYE`: Act 2 Pael pickup; ending Turn 1 with 0 cards played exhausts hand and takes an
    extra turn (same round, enemy skipped, fresh hand & energy); fires only once per combat. -/
private def paelsEyeTest : Except String Bool := do
  let s0 ← startBase 1 (List.replicate 15 "STRIKE_IRONCLAD")
  let anc ← s0.enterResolvedAncient "PAEL" (["PAELS_HORN", "PAELS_GROWTH", "PAELS_EYE"].map ModelId.mkRelic)
  let got ← step anc (.chooseAncientRelic 2)
  let c1 ← fight got ⟨3, 1⟩ 50
  let afterExtra ← step c1 (.combatInput .endTurn)
  let some csExtra := afterExtra.combat | throw "missing combat after extra turn"
  let pcsExtra ← pcs afterExtra
  let afterSecondEnd ← step afterExtra (.combatInput .endTurn)
  let some csAfter2 := afterSecondEnd.combat | throw "missing combat after second end"
  let pcsAfter2 ← pcs afterSecondEnd
  return csExtra.roundNumber == 1 &&
    csExtra.currentSide == .player &&
    pcsExtra.turnNumber == 2 &&
    pcsExtra.energy == 3 &&
    pcsExtra.piles.hand.length == 5 &&
    pcsExtra.piles.exhaust.length == 5 &&
    pcsExtra.piles.discard.length == 0 &&
    csAfter2.roundNumber == 2 &&
    pcsAfter2.turnNumber == 3 &&
    pcsAfter2.piles.exhaust.length == 5 &&
    pcsAfter2.piles.discard.length == 5

/-- 3. `PAELS_EYE` + `WHISPERING_EARRING`: Earring suppresses Pael's Eye on Turn 1 even when no
    cards are playable (`WOUND` hand), then Pael's Eye fires normally on Turn 2. -/
private def paelsEyeSuppressedByEarringTest : Except String Bool := do
  let s0 ← startBase 2 (List.replicate 10 "WOUND") ["PAELS_EYE", "WHISPERING_EARRING"]
  let c1 ← fight { s0 with nav.visited := [⟨3, 0⟩] } ⟨3, 1⟩ 50 true
  let t2 ← step c1 (.combatInput .endTurn)
  let some cs2 := t2.combat | throw "missing combat t2"
  let pcs2 ← pcs t2
  let t3 ← step t2 (.combatInput .endTurn)
  let some cs3 := t3.combat | throw "missing combat t3"
  let pcs3 ← pcs t3
  return cs2.roundNumber == 2 &&
    pcs2.turnNumber == 2 &&
    pcs2.piles.exhaust.isEmpty &&
    pcs2.piles.discard.length == 5 &&
    cs3.roundNumber == 2 &&
    pcs3.turnNumber == 3 &&
    pcs3.piles.exhaust.length == 5

/-- 4. `WHISPERING_EARRING`: Act 3 Vakuu pickup; +1 Max Energy (4), `VakuuCardSelector` resolves
    `SURVIVOR`'s hand discard without pending choice, and `SKEWER` spends full X=4 energy targeting
    strictly the leftmost hittable enemy. -/
private def whisperingEarringTest : Except String Bool := do
  let twoEnemies : List Creature :=
    [ { id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 100, maxHp := 100 }
    , { id := 3, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY", currentHp := 100, maxHp := 100 } ]
  let sA ← startBase 2 (["SURVIVOR"] ++ List.replicate 4 "WOUND") [] silentCharacterId
  let ancA ← sA.enterResolvedAncient "VAKUU" (["WHISPERING_EARRING", "PRESERVED_FOG", "MUSIC_BOX"].map ModelId.mkRelic)
  let gotA ← step ancA (.chooseAncientRelic 0)
  let cA ← fightWith gotA ⟨3, 1⟩ twoEnemies
  let pcsA ← pcs cA
  let some csA := cA.combat | throw "missing combat A"
  let survivorAuto := csA.history.any fun e => match e with
    | .cardPlayFinished _ play _ _ _ => play.isAutoPlay && play.cardSnapshot.any (·.modelId.entry == "SURVIVOR")
    | _ => false
  let sB ← startBase 2 (["SKEWER"] ++ List.replicate 4 "WOUND") ["WHISPERING_EARRING"] silentCharacterId
  let cB ← fightWith { sB with nav.visited := [⟨3, 0⟩] } ⟨3, 1⟩ twoEnemies true
  let pcsB ← pcs cB
  let some csB := cB.combat | throw "missing combat B"
  let maxEnergyA := (csA.findPlayer 1).map fun p =>
    modifyMaxEnergy csA (vanillaEffectEnv.behaviorReg csA) p (Dec.ofNat pcsA.baseMaxEnergy)
  return cA.phase == .combat &&
    maxEnergyA == some (Dec.ofNat 4) &&
    pcsA.energy == 3 &&
    (csA.findCreature 101).any (·.block == 8) &&
    pcsA.piles.discard.length == 2 &&
    pcsA.piles.hand.length == 3 &&
    survivorAuto &&
    cB.phase == .combat &&
    pcsB.energy == 0 &&
    (csB.findCreature 2).any (·.currentHp == 68) &&
    (csB.findCreature 3).any (·.currentHp == 100)

/-- 5. `WHISPERING_EARRING`: enforces the 13-card Turn-1 auto-play limit on a 15-card
    `FLASH_OF_STEEL` loop (`13 × 5 = 65` damage, 5 cards left in hand). -/
private def whisperingEarringLimitTest : Except String Bool := do
  let s0 ← startBase 2 (List.replicate 15 "FLASH_OF_STEEL") ["WHISPERING_EARRING"]
  let c1 ← fight { s0 with nav.visited := [⟨3, 0⟩] } ⟨3, 1⟩ 200 true
  let some cs := c1.combat | throw "missing combat"
  let autoPlays := cs.history.countP fun e => match e with
    | .cardPlayFinished _ play _ _ _ => play.isAutoPlay
    | _ => false
  return c1.phase == .combat &&
    autoPlays == 13 &&
    (cs.findCreature 2).any (·.currentHp == 135) &&
    (← pcs c1).piles.hand.length == 5

/-- 6. `BYRDPIP` + `BYRDINE` + `GOD_BYRD_POWER`: pickup transforms `BYRDONIS_EGG` to `BYRD_SWOOP`
    with 0 RNG, pet spawns unhittable 9999/9999, 6+ plays cap counter at 6, rest `EVOLVE` swaps to
    `BYRDINE` preserving upgrades (`GOD_BYRD` / `GOD_BYRD+`), and `GOD_BYRD_POWER` fires next turn. -/
private def byrdpipAndByrdineTest : Except String Bool := do
  let s0 ← startBase 1 ["BYRDONIS_EGG", "BYRDONIS_EGG", "STRIKE_IRONCLAD", "STRIKE_IRONCLAD", "STRIKE_IRONCLAD"]
  let sEv := { s0 with phase := .room, nav.visited := [⟨3, 0⟩], nav.runState.currentRoom := .event }
  let rngBefore := (sEv.nav.rngsFor 1).transformations
  let obtained ← step sEv (.obtainRelic (ModelId.mkRelic "BYRDPIP"))
  let pObt ← player obtained
  let swoopsAfterPickup := pObt.deck.countP (·.modelId.entry == "BYRD_SWOOP")
  let eggsAfterPickup := pObt.deck.countP (·.modelId.entry == "BYRDONIS_EGG")
  let noEvolveYet := !(availableRestSiteOptions vanillaRunRelicRegistry pObt).contains .evolve
  let transformsRecorded := obtained.nav.relicCardHistory.countP fun e => match e with
    | .cardTransformation _ _ 1 orig fin =>
        orig == ModelId.mkCard "BYRDONIS_EGG" && fin == ModelId.mkCard "BYRD_SWOOP"
    | _ => false
  -- Upgrade the first `BYRD_SWOOP` in deck to verify `BYRDINE` preserves upgrades on `EVOLVE`.
  let some swoopIdx := pObt.deck.findIdx? (·.modelId.entry == "BYRD_SWOOP") | throw "missing swoop"
  let upgCard ← upgradeCardWith vanillaEffectEnv.upgradeSpec pObt.deck[swoopIdx]!
  let pUp := { pObt with deck := pObt.deck.set swoopIdx upgCard }
  let sUp := { obtained with nav.runState.players := [pUp] }
  let c1 ← fight sUp ⟨3, 1⟩ 300
  let some cs1 := c1.combat | throw "missing combat 1"
  let byrdpipPetOk := cs1.allies.any fun c =>
    c.modelId == ModelId.mkMonster "BYRDPIP" && c.petOwnerId == some 1 &&
      c.currentHp == 9999 && c.maxHp == 9999 && !c.isHittableFlag
  let mut cur := c1
  let mut played := 0
  for _ in [:4] do
    while played < 7 do
      match (← pcs cur).piles.hand.find? (·.modelId.entry == "BYRD_SWOOP") with
      | some c =>
          cur ← step cur (.combatInput (.playCard c.instanceId (some 2)))
          played := played + 1
      | none => break
    if played < 7 then
      cur ← step cur (.combatInput .endTurn)
  let cappedAt6 := (cur.combat.bind (·.findPlayer 1)).any fun p =>
    p.relics.any (fun r => r.modelId == ModelId.mkRelic "BYRDPIP" && r.counter == 6)
  -- Drop enemy HP to 1 and finish Combat 1 cleanly to carry counter=6 out of combat.
  let some csEnd := cur.combat | throw "missing combat end"
  let lowDummy := { cur with combat := some (csEnd.updateCreature 2 fun c => { c with currentHp := 1 }) }
  let won1 ← winDummy lowDummy
  let c2 ← fight won1 ⟨3, 2⟩ 1 true
  let won2 ← winDummy c2
  let rest ← step won2 (.enterPoint ⟨3, 3⟩ .restSite)
  let evolveReady := (availableRestSiteOptions vanillaRunRelicRegistry (← player rest)).contains .evolve
  let rngBeforeEvolve := (rest.nav.rngsFor 1).transformations
  let evolved ← step rest .restEvolve
  let pEvo ← player evolved
  let godByrds := pEvo.deck.filter (·.modelId.entry == "GOD_BYRD")
  let c3 ← fight evolved ⟨3, 4⟩ 100
  let some cs3 := c3.combat | throw "missing combat 3"
  let byrdinePetOk := cs3.allies.any fun c =>
    c.modelId == ModelId.mkMonster "BYRDINE_MONSTER" && c.petOwnerId == some 1 &&
      c.currentHp == 9999 && c.maxHp == 9999 && !c.isHittableFlag
  let some godPlus := (← pcs c3).piles.hand.find? (fun c => c.modelId.entry == "GOD_BYRD" && c.upgradeLevel == 1)
    | throw "missing upgraded GOD_BYRD"
  let afterGod ← step c3 (.combatInput (.playCard godPlus.instanceId none))
  let powerApplied := (afterGod.combat.bind (·.findCreature 101)).any
    (·.getPowerAmount (ModelId.mkPower "GOD_BYRD_POWER") == 40)
  let hpBeforeTurn2 := (afterGod.combat.bind (·.findCreature 2)).map (·.currentHp)
  let turn2 ← step afterGod (.combatInput .endTurn)
  let hpAfterTurn2 := (turn2.combat.bind (·.findCreature 2)).map (·.currentHp)
  let powerCleared := (turn2.combat.bind (·.findCreature 101)).any
    (·.getPowerAmount (ModelId.mkPower "GOD_BYRD_POWER") == 0)
  return (obtained.nav.rngsFor 1).transformations == rngBefore &&
    swoopsAfterPickup == 2 && eggsAfterPickup == 0 && transformsRecorded == 2 &&
    pObt.relics.any (fun r => r.modelId == ModelId.mkRelic "BYRDPIP" && r.counter == 0) &&
    noEvolveYet && byrdpipPetOk && played == 7 && cappedAt6 && evolveReady &&
    (evolved.nav.rngsFor 1).transformations == rngBeforeEvolve &&
    pEvo.relics.map (·.modelId.entry) == ["BYRDINE"] &&
    godByrds.length == 2 && godByrds.countP (·.upgradeLevel == 1) == 1 &&
    godByrds.countP (·.upgradeLevel == 0) == 1 &&
    byrdinePetOk && powerApplied && hpBeforeTurn2 == some 100 &&
    hpAfterTurn2 == some 60 && powerCleared

/-- 7. `WUPPY` + `WUPPYS_LOYALTY_POWER`: pre-block powered redirection, unpowered bypass, lethal
    overkill to owner block/HP, dead Wuppy stays un-hittable with loyalty power and persists `0` HP
    into Combat 2, then Rest Site `.restRestore` heals back to `60`. -/
private def wuppyLifecycleTest : Except String Bool := do
  let s0 ← startBase 1 (List.replicate 5 "STRIKE_IRONCLAD")
  let sEv := { s0 with phase := .room, nav.visited := [⟨3, 0⟩], nav.runState.currentRoom := .event }
  let got ← step sEv (.obtainRelic (ModelId.mkRelic "WUPPY"))
  let pGot ← player got
  let initOk := pGot.relics.any (fun r =>
    r.modelId == ModelId.mkRelic "WUPPY" && r.counter == 60 &&
      r.internalData.getNat? InternalKey.wuppyMaxHp == some 60)
  let noRestoreFull := !(availableRestSiteOptions vanillaRunRelicRegistry pGot).contains .restore
  let c1 ← fight got ⟨3, 1⟩ 5
  let some cs0 := c1.combat | throw "missing combat 1"
  let some w0 := cs0.allies.find? (·.modelId == ModelId.mkMonster "WUPPY") | throw "missing wuppy"
  let spawnOk := w0.currentHp == 60 && w0.maxHp == 60 && w0.isHittableFlag &&
    w0.getPowerAmount (ModelId.mkPower "WUPPYS_LOYALTY_POWER") == 1
  -- Give player 10 block, then hit with 20 powered attack -> Wuppy absorbs all 20; block stays 10.
  let (csBlk, _) := gainBlock cs0 (vanillaEffectEnv.behaviorReg cs0) 101 (Dec.ofNat 10) BlockProps.card
  let (csHit1, _) := damageSingleTarget csBlk (vanillaEffectEnv.behaviorReg csBlk)
    101 (Dec.ofNat 20) DamageProps.monsterMove (some 2) none
  let hit1Ok := (csHit1.findCreature w0.id).any (·.currentHp == 40) &&
    (csHit1.findCreature 101).any (fun c => c.block == 10 && c.currentHp == 75) &&
    (csHit1.findPlayer 1).any (·.relics.any (fun r => r.modelId == ModelId.mkRelic "WUPPY" && r.counter == 40))
  -- Unpowered HP loss of 10 bypasses Wuppy completely.
  let (csUnpow, _) := damageSingleTarget csHit1 (vanillaEffectEnv.behaviorReg csHit1)
    101 (Dec.ofNat 10) DamageProps.nonCardHpLoss none none
  let unpowOk := (csUnpow.findCreature w0.id).any (·.currentHp == 40) &&
    (csUnpow.findCreature 101).any (fun c => c.block == 10 && c.currentHp == 65)
  -- Add 5 block (total 15), then deal 60 powered attack -> Wuppy takes 40 (dies at 0/60, stays in
  -- allies with loyalty power, !isHittableFlag); 20 overkill breaks 15 block + 5 HP to player (60 HP).
  let (csBlk2, _) := gainBlock csUnpow (vanillaEffectEnv.behaviorReg csUnpow) 101 (Dec.ofNat 5) BlockProps.card
  let (csLethal, _) := damageSingleTarget csBlk2 (vanillaEffectEnv.behaviorReg csBlk2)
    101 (Dec.ofNat 60) DamageProps.monsterMove (some 2) none
  let lethalOk := (csLethal.findCreature w0.id).any (fun c =>
      c.currentHp == 0 && !c.isHittableFlag &&
        c.getPowerAmount (ModelId.mkPower "WUPPYS_LOYALTY_POWER") == 1) &&
    (csLethal.findCreature 101).any (fun c => c.block == 0 && c.currentHp == 60) &&
    (csLethal.findPlayer 1).any (·.relics.any (fun r => r.modelId == ModelId.mkRelic "WUPPY" && r.counter == 0))
  -- Persist 0 HP across combat end into Combat 2: dead Wuppy does not redirect.
  let won1 ← winDummy { c1 with combat := some csLethal }
  let persistedZero := (← player won1).relics.any (fun r => r.modelId == ModelId.mkRelic "WUPPY" && r.counter == 0)
  let c2 ← fight won1 ⟨3, 2⟩ 5 true
  let some cs2 := c2.combat | throw "missing combat 2"
  let deadSpawnOk := cs2.allies.any fun c =>
    c.modelId == ModelId.mkMonster "WUPPY" && c.currentHp == 0 && !c.isHittableFlag
  let (cs2Hit, _) := damageSingleTarget cs2 (vanillaEffectEnv.behaviorReg cs2)
    101 (Dec.ofNat 10) DamageProps.monsterMove (some 2) none
  let deadNoRedirect := (cs2Hit.findCreature 101).any (·.currentHp == 50)
  let won2 ← winDummy c2
  let rest ← step won2 (.enterPoint ⟨3, 3⟩ .restSite)
  let restoreAvailable := (availableRestSiteOptions vanillaRunRelicRegistry (← player rest)).contains .restore
  let restored ← step rest .restRestore
  let pRestored ← player restored
  let restoredOk := pRestored.relics.any (fun r => r.modelId == ModelId.mkRelic "WUPPY" && r.counter == 60) &&
    !(availableRestSiteOptions vanillaRunRelicRegistry pRestored).contains .restore
  return initOk && noRestoreFull && spawnOk && hit1Ok && unpowOk && lethalOk &&
    persistedZero && deadSpawnOk && deadNoRedirect && restoreAvailable && restoredOk

/-- 8. `WUPPY`: injured 30-maxHp variant + multiple Wuppys deduplicate `.restore` and each heals
    to its own `wuppyMaxHp`, and combat summons injured Wuppy at `30/30`. -/
private def wuppyInjuredAndDeduplicatedTest : Except String Bool := do
  let w30 : RelicInstance :=
    { modelId := ModelId.mkRelic "WUPPY", rarity := .event, counter := 12
      internalData := InternalData.empty.set InternalKey.wuppyMaxHp (.nat 30) }
  let w60 : RelicInstance :=
    { modelId := ModelId.mkRelic "WUPPY", rarity := .event, counter := 25
      internalData := InternalData.empty.set InternalKey.wuppyMaxHp (.nat 60) }
  let p : Player := { playerId := 1, creatureId := 101, characterId := ironcladCharacterId, relics := [w30, w60] }
  let optsBefore := availableRestSiteOptions vanillaRunRelicRegistry p
  let restored ← restoreRestSiteRelic vanillaRunRelicRegistry p
  let optsAfter := availableRestSiteOptions vanillaRunRelicRegistry restored
  -- Enter combat with a single injured Wuppy restored to 30/30.
  let s0 ← startBase 1 (List.replicate 5 "STRIKE_IRONCLAD")
  let p0 ← player s0
  let sInj := { s0 with nav.visited := [⟨3, 0⟩]
                        nav.runState.players := [{ p0 with relics := [{ w30 with counter := 30 }] }] }
  let c1 ← fight sInj ⟨3, 1⟩ 50 true
  let injuredSpawn := c1.combat.any fun cs =>
    cs.allies.any (fun c => c.modelId == ModelId.mkMonster "WUPPY" && c.currentHp == 30 && c.maxHp == 30 && c.isHittableFlag)
  return optsBefore.countP (· == .restore) == 1 &&
    restored.relics.map (·.counter) == [30, 60] &&
    !optsAfter.contains .restore &&
    injuredSpawn

/-- 9. `PAELS_LEGION`: Pael offer excludes when player owns a pet; pet spawns 9999/9999 unhittable;
    doubles both card body and `ADROIT` block in one `CardPlay` (`(5 + 4) × 2 = 18`), enters 2-turn
    cooldown (`2 → 1 → ready`), and re-triggers on Turn 3. -/
private def paelsLegionTest : Except String Bool := do
  let s0 ← startBase 1 (List.replicate 5 "DEFEND_IRONCLAD")
  let p0 ← player s0
  let withWuppy := { p0 with relics := [mkRelic "WUPPY"] }
  let paelOffers := ["PAELS_HORN", "PAELS_GROWTH", "PAELS_LEGION"].map ModelId.mkRelic
  let petExcludesOffer := !validPaelOffers withWuppy paelOffers && validPaelOffers p0 paelOffers
  -- Enchant first Defend with ADROIT(4) so one CardPlay issues two block gains (5 + 4).
  let d0 := p0.deck.modify 0 fun c =>
    { c with enchantment := some { modelId := ModelId.mkEnchantment "ADROIT", amount := 4 } }
  let s1 := { s0 with nav.runState.players := [{ p0 with deck := d0 }] }
  let anc ← s1.enterResolvedAncient "PAEL" paelOffers
  let got ← step anc (.chooseAncientRelic 2)
  let c1 ← fight got ⟨3, 1⟩ 50
  let some cs1 := c1.combat | throw "missing combat"
  let petOk := cs1.allies.any fun c =>
    c.modelId == ModelId.mkMonster "PAELS_LEGION" && c.petOwnerId == some 1 &&
      c.currentHp == 9999 && c.maxHp == 9999 && !c.isHittableFlag
  let counterAtStart := (cs1.findPlayer 1).bind (·.relics.find? (·.modelId == ModelId.mkRelic "PAELS_LEGION")) |>.map (·.counter)
  let some adroitDef := (← pcs c1).piles.hand.find? (·.enchantment.isSome) | throw "missing adroit defend"
  let after1 ← step c1 (.combatInput (.playCard adroitDef.instanceId none))
  let blk1 := (after1.combat.bind (·.findCreature 101)).map (·.block)
  let cd1 := (after1.combat.bind (·.findPlayer 1)).bind (·.relics.find? (·.modelId == ModelId.mkRelic "PAELS_LEGION")) |>.map (·.counter)
  let some plainDef1 := (← pcs after1).piles.hand.find? (·.enchantment.isNone) | throw "missing plain defend 1"
  let after2 ← step after1 (.combatInput (.playCard plainDef1.instanceId none))
  let blk2 := (after2.combat.bind (·.findCreature 101)).map (·.block)
  let t2 ← step after2 (.combatInput .endTurn)
  let cd2 := (t2.combat.bind (·.findPlayer 1)).bind (·.relics.find? (·.modelId == ModelId.mkRelic "PAELS_LEGION")) |>.map (·.counter)
  let some plainDef2 := (← pcs t2).piles.hand.find? (·.enchantment.isNone) | throw "missing plain defend 2"
  let afterT2 ← step t2 (.combatInput (.playCard plainDef2.instanceId none))
  let blkT2 := (afterT2.combat.bind (·.findCreature 101)).map (·.block)
  let t3 ← step afterT2 (.combatInput .endTurn)
  let cd3 := (t3.combat.bind (·.findPlayer 1)).bind (·.relics.find? (·.modelId == ModelId.mkRelic "PAELS_LEGION")) |>.map (·.counter)
  let some plainDef3 := (← pcs t3).piles.hand.find? (·.enchantment.isNone) | throw "missing plain defend 3"
  let afterT3 ← step t3 (.combatInput (.playCard plainDef3.instanceId none))
  let blkT3 := (afterT3.combat.bind (·.findCreature 101)).map (·.block)
  let cdAfterT3 := (afterT3.combat.bind (·.findPlayer 1)).bind (·.relics.find? (·.modelId == ModelId.mkRelic "PAELS_LEGION")) |>.map (·.counter)
  return petExcludesOffer && petOk &&
    counterAtStart == some (-1) &&
    blk1 == some 18 && cd1 == some 2 &&
    blk2 == some 23 &&
    cd2 == some 1 && blkT2 == some 5 &&
    cd3 == some (-1) && blkT3 == some 10 && cdAfterT3 == some 2

/-- 10. Runtime sanity of the 316/316 relic milestone and 101/101 solo ancient pickup coverage. -/
private def all316RelicsSanityTest : Bool :=
  let wave4B11 := ["HISTORY_COURSE", "PAELS_EYE", "WHISPERING_EARRING", "BYRDPIP", "BYRDINE", "WUPPY", "PAELS_LEGION"]
  let runOk := wave4B11.all fun id =>
    let beh := vanillaRunRelicRegistry (ModelId.mkRelic id)
    beh.rarity.isSome && beh.modeledInStandardRoom
  let combatOk := wave4B11.all fun id => relicEntries.any (·.1 == id)
  let powersOk := ["WUPPYS_LOYALTY_POWER", "GOD_BYRD_POWER"].all fun id => powerEntries.any (·.1 == id)
  runRelicEntries.length == 316 &&
    relicEntries.length == 197 &&
    paelAncient.supportedPickups.length == 10 &&
    vakuuAncient.supportedPickups.length == 10 &&
    runOk && combatOk && powersOk

def allEventRelicWave4B11Tests : List (String × Bool) :=
  [ ("history_course_replays_last_turn_attack_dupe_and_skips_dupes", historyCourseTest.toOption == some true)
  , ("paels_eye_exhausts_hand_and_grants_extra_turn_once", paelsEyeTest.toOption == some true)
  , ("paels_eye_suppressed_by_whispering_earring_turn1_then_fires_turn2", paelsEyeSuppressedByEarringTest.toOption == some true)
  , ("whispering_earring_energy_vakuu_selector_x_cost_and_leftmost_target", whisperingEarringTest.toOption == some true)
  , ("whispering_earring_enforces_13_card_limit", whisperingEarringLimitTest.toOption == some true)
  , ("byrdpip_pickup_swoop_counter_evolve_and_byrdine_god_byrd", byrdpipAndByrdineTest.toOption == some true)
  , ("wuppy_pre_block_redirect_overkill_persistence_and_restore", wuppyLifecycleTest.toOption == some true)
  , ("wuppy_injured_30_max_hp_and_deduplicated_restore", wuppyInjuredAndDeduplicatedTest.toOption == some true)
  , ("paels_legion_doubles_multi_block_play_cooldown_and_pet", paelsLegionTest.toOption == some true)
  , ("all_316_relics_and_solo_ancients_complete", all316RelicsSanityTest) ]

end Sts2Tests.EventRelicWave4B11Tests
