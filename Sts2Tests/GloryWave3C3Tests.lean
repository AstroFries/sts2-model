/- Glory room draws, encounter-local formation rolls and solo Expedition entry. -/
import Sts2Model

namespace Sts2Tests.GloryWave3C3Tests

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Content

private def unlocked : ActUnlockContext :=
  { revealedEpochs := ["EVENT2_EPOCH"], seenEncounters := gloryActSpec.bossDiscoveryOrder }

private def soloDraw : Bool :=
  let (rooms, next) := generateActRooms gloryActSpec unlocked (Rng.ofSeed 0)
  rooms.normalEncounters ==
    ["TURRET_OPERATOR_WEAK", "DEVOTED_SCULPTOR_WEAK", "FROG_KNIGHT_NORMAL", "SCROLLS_OF_BITING_NORMAL",
     "THE_LOST_AND_FORGOTTEN_NORMAL", "FABRICATOR_NORMAL", "GLOBE_HEAD_NORMAL", "SLIMED_BERSERKER_NORMAL",
     "OWL_MAGISTRATE_NORMAL", "AXEBOTS_NORMAL", "CONSTRUCT_MENAGERIE_NORMAL", "AXEBOTS_NORMAL",
     "SCROLLS_OF_BITING_NORMAL"] &&
    rooms.eliteEncounters.take 4 == ["MECHA_KNIGHT_ELITE", "KNIGHTS_ELITE", "SOUL_NEXUS_ELITE", "KNIGHTS_ELITE"] &&
    rooms.events.take 4 == ["POTION_COURIER", "FAKE_MERCHANT", "SHRINE_OF_THE_WARLORD", "RELIC_TRADER"] &&
    rooms.boss == some "TEST_SUBJECT_BOSS" && rooms.ancient == some "NONUPEIPE" && next.counter == 31

private def epochAndAncients : Bool :=
  let (locked, r) := generateActRooms gloryActSpec {} (Rng.ofSeed 0)
  let (full, r') := generateActRooms gloryActSpec unlocked (Rng.ofSeed 0)
  let shared := { unlocked with sharedAncientSubset := ["DARV"] }
  let drawn := (List.range 32).filterMap fun seed =>
    (generateActRooms gloryActSpec shared (Rng.ofSeed seed.toUInt64)).1.ancient
  !locked.events.contains "REFLECTIONS" && locked.events.length == 27 &&
    full.events.contains "REFLECTIONS" && full.events.length == 28 && r == r' &&
    locked.normalEncounters == full.normalEncounters &&
    gloryActSpec.unlockedAncients {} == ["NONUPEIPE", "TANX", "VAKUU"] &&
    ["NONUPEIPE", "TANX", "VAKUU", "DARV"].all drawn.contains

private def doubleBoss : Bool :=
  let bosses := ["QUEEN_BOSS", "TEST_SUBJECT_BOSS", "AEONGLASS_BOSS"]
  let (solo, r) := generateActRooms gloryActSpec unlocked (Rng.ofSeed 0)
  bosses.zipIdx.all fun (id, i) =>
    let ctx := { unlocked with seenEncounters := bosses.take i, numberOfRuns := i }
    let (rooms, next) := generateActRooms gloryActSpec ctx (Rng.ofSeed 0) (isDoubleBoss := true)
    let (first, rest) := rooms.pullNextEncounter .boss
    let (expected, after) := Rng.nextItem (["AEONGLASS_BOSS", "QUEEN_BOSS", "TEST_SUBJECT_BOSS"].erase id) r
    first == some id && rest.nextBossEncounter? == expected && next == after &&
      rooms.normalEncounters == solo.normalEncounters && rooms.eliteEncounters == solo.eliteEncounters &&
      rooms.ancient == solo.ancient && rooms.events == solo.events

private def blitzAndTags : Bool :=
  (List.range 48).all fun i =>
    let (rooms, _) := generateActRooms gloryActSpec unlocked (Rng.ofSeed i.toUInt64) true true
    let queue := rooms.normalEncounters
    queue.length == 12 && rooms.eliteEncounters.length == 15 &&
      (queue.head?.bind findGloryEncounter).any (·.isWeak) &&
      (queue.zip (queue.drop 1)).all fun (a, b) =>
        a != b && (findGloryEncounter b).any (!·.isWeak) &&
          !(a == "SCROLLS_OF_BITING_WEAK" && b == "SCROLLS_OF_BITING_NORMAL")

private def room (kind : RoomType) (asc : Nat := 0) (dread : Bool := false) : Except String Expedition := do
  let deck ← (List.range 32).mapM fun i =>
    (instantiateCard "STRIKE_IRONCLAD" 1 (i+1)).elim (.error "missing Strike") .ok
  let p : Player := { playerId := 1, creatureId := 101, characterId := ironcladCharacterId, deck }
  return { currentHp := 160, maxHp := 160, actCount := 3, phase := .room
         , nav := { actMap := {}, currentCoord := ⟨3, 2⟩
                  , runState := { runSeed := 4242, rngSet := RunRngSet.fromNativeSeed 4242
                                , currentActIndex := 2, totalFloors := 39, currentRoom := kind
                                , ascensionLevel := asc, isDread := dread, players := [p] } } }

private def start (s : Expedition) (id : String) : Except String Expedition :=
  s.startGloryEncounter vanillaEffectEnv id

private def battle (s : Expedition) : Except String CombatState :=
  s.combat.elim (.error "expected Glory combat") .ok

private def advance (s : Expedition) : Except String Expedition :=
  s.step vanillaEffectEnv (.combatInput .endTurn)

private def slots (cs : CombatState) := cs.enemies.filterMap fun c => c.monster.map (·.slotName)
private def moves (cs : CombatState) := cs.enemies.filterMap fun c => c.monster.map (·.currentMoveId)
private def power (c : Creature) (id : String) := c.getPowerAmount (ModelId.mkPower id)

private def allOpenings : Bool :=
  gloryEncounters.all fun spec => Id.run do
    let .ok base := room spec.roomType 9 true | return false
    let .ok s := start base spec.id | return false
    let .ok cs := battle s | return false
    let .ok next := (advance s).bind battle | return false
    let rng := Rng.ofSeed 77
    let .ok (_, after) := generateGloryEncounterMembers spec.id rng | return false
    return s.encounter == some (ModelId.mkEncounter spec.id) && cs.roomType == spec.roomType &&
      cs.nicheRng.any (·.counter == cs.enemies.length) && next.roundNumber == 2 &&
      after == (if spec.tags.contains .scrolls then (rng.nextInt 3).2 else rng) &&
      cs.enemies.all fun c => spec.possibleMonsters.contains c.modelId.entry &&
        ((next.findCreature c.id).bind (·.monster)).any (!·.stateLog.isEmpty)

private def scrolls : Bool :=
  ["SCROLLS_OF_BITING_WEAK", "SCROLLS_OF_BITING_NORMAL"].all fun id => Id.run do
    let normal := id == "SCROLLS_OF_BITING_NORMAL"
    let .ok base := room .monster (if normal then 8 else 7) | return false
    let .ok opened := start base id | return false
    let .ok cs := battle opened | return false
    let .ok next := (advance opened).bind battle | return false
    let (i, _) := (Rng.forEncounter 4242 39 id).nextInt 3
    let cycle := ["CHOMP", "CHEW", "MORE_TEETH"]
    let expected := cycle.drop i ++ cycle.take i ++ (if normal then ["MORE_TEETH"] else [])
    let hp := cs.enemies.map (·.maxHp)
    let (lo, hi) := if normal then (33, 39) else (30, 37)
    return moves cs == expected && moves next == expected && hp.eraseDups == hp &&
      hp.all (fun n => lo ≤ n && n ≤ hi) && cs.monsterAiRng == some base.nav.runState.rngSet.monsterAi &&
      (next.findCreature 101).any (fun p => p.currentHp == 136 && p.maxHp == 154)

private def constructs : Bool := Id.run do
  let .ok s := (room .monster 8).bind (start · "CONSTRUCT_MENAGERIE_NORMAL") | return false
  let .ok cs := battle s | return false
  let .ok next := (advance s).bind battle | return false
  let [punch, first, second] := next.enemies | return false
  return cs.enemies.map (·.modelId.entry) == ["PUNCH_CONSTRUCT", "CUBEX_CONSTRUCT", "CUBEX_CONSTRUCT"] &&
    cs.enemies.map (·.maxHp) == [60, 70, 70] && moves next == ["READY_MOVE", "CHARGE_UP_MOVE", "CHARGE_UP_MOVE"] &&
    punch.block == 10 && power punch "ARTIFACT_POWER" == 1 && first.id != second.id &&
    power first "STRENGTH_POWER" == 2 && power second "STRENGTH_POWER" == 2

private def pairedRooms : Bool := Id.run do
  let .ok base := room .monster 7 | return false
  let .ok turrets := ((start base "TURRET_OPERATOR_WEAK").bind advance).bind battle | return false
  let .ok pair := ((start base "THE_LOST_AND_FORGOTTEN_NORMAL").bind advance).bind battle | return false
  let [shield, turret] := turrets.enemies | return false
  let [lost, forgotten] := pair.enemies | return false
  return shield.maxHp == 55 && turret.maxHp == 41 && power shield "RAMPART_POWER" == 25 &&
    turret.block == 25 && moves turrets == ["SHIELD_SLAM_MOVE", "UNLOAD_MOVE"] &&
    lost.maxHp == 93 && forgotten.maxHp == 106 && power lost "POSSESS_STRENGTH_POWER" == 1 &&
    power forgotten "POSSESS_SPEED_POWER" == 1 && (pair.findCreature 101).any fun hero =>
      power hero "STRENGTH_POWER" == -2 && power hero "DEXTERITY_POWER" == -2

private def knights : Bool := Id.run do
  let .ok s := (room .elite 8).bind (start · "KNIGHTS_ELITE") | return false
  let .ok next := (advance s).bind battle | return false
  return slots next == ["first", "second", "third"] && next.enemies.map (·.maxHp) == [108, 97, 89] &&
    moves next == ["RAM_MOVE", "HEX", "POWER_SHIELD_MOVE"] &&
    (next.findCreature 101).any fun p => p.currentHp == 139 &&
      (p.getPower (ModelId.mkPower "HEX_POWER")).any (·.applierId == some 103)

private def botSlots : Bool := Id.run do
  let .ok base := room .monster 8 | return false
  let .ok axe := (start base "AXEBOTS_NORMAL").bind battle | return false
  let .ok s := start base "FABRICATOR_NORMAL" | return false
  let .ok cs := battle s | return false
  let .ok next := (advance s).bind battle | return false
  let [bot] := axe.enemies | return false
  let owner :: bots := next.enemies | return false
  return slots axe == ["front"] && bot.maxHp == 80 && power bot "STOCK_POWER" == 2 &&
    slots cs == ["fabricator"] && owner.maxHp == 155 && !bots.isEmpty &&
    slots next == "fabricator" :: ["bot1", "bot2"].take bots.length &&
    next.nicheRng.any (·.counter == next.enemies.length) &&
    bots.all fun c => (c.getPower (ModelId.mkPower "MINION_POWER")).any (·.applierId == some owner.id)

private def queen : Bool := Id.run do
  let .ok s := (room .boss 9 true).bind (start · "QUEEN_BOSS") | return false
  let .ok cs := battle s | return false
  let .ok next := (advance s).bind battle | return false
  let [minion, boss] := cs.enemies | return false
  return slots cs == ["amalgam", "queen"] && !minion.isPrimaryEnemy && boss.isPrimaryEnemy &&
    minion.maxHp == 211 && boss.maxHp == 419 && moves next == ["STRONG_TACKLE_MOVE", "DREAD_INITIAL_MOVE"] &&
    (next.findCreature 101).any fun p => p.currentHp == 123 && power p "VULNERABLE_POWER" == 99 &&
      power p "CHAINS_OF_BINDING_POWER" == 3

private def aeonglass : Bool :=
  [8, 9].all fun asc => Id.run do
    let .ok base := room .boss asc true | return false
    let .ok s := start base "AEONGLASS_BOSS" | return false
    let .ok next := ((((advance s).bind advance).bind advance).bind battle) | return false
    let some pc := (next.findPlayer 1).bind (·.combatState) | return false
    let wither := fun (c : CardInstance) => c.modelId.entry == "WITHER"
    let cards := (pc.piles.draw ++ pc.piles.hand).filter wither
    return cards.length == (if asc == 8 then 2 else 3) && !pc.piles.discard.any wither &&
      cards.all (fun c => c.baseDamage.truncate == 6) &&
      (next.findCreature 102).any (fun c => c.maxHp == 535 && power c "ARTIFACT_POWER" == 3)

private def lastActRewards : Bool := Id.run do
  let .ok base := room .boss 10 true | return false
  let extra := [ExpeditionReward.independent (.gold 23)]
  let id := "TEST_SUBJECT_BOSS"
  let .ok s := base.startGloryEncounter vanillaEffectEnv id extra | return false
  let .ok cs := battle s | return false
  return s.rewards == extra && !(base.startGloryEncounter vanillaEffectEnv id [] extra).isOk &&
    (cs.findCreature 102).any fun c => c.maxHp == 111 && power c "ENRAGE_POWER" == 4 &&
      c.monster.any (!·.shouldDisappearFromDoom)

private def rejectInvalid : Bool := Id.run do
  let .ok base := room .monster | return false
  let id := "AXEBOTS_NORMAL"
  return !(start base "TUNNELER_WEAK").isOk && !(start base "KNIGHTS_ELITE").isOk &&
    !(start { base with nav.runState.currentActIndex := 1 } id).isOk &&
    !(start { base with nav.runState.players := [] } id).isOk &&
    !(start { base with nav.runState.dominion := some (ModelId.mkDominion "UNKNOWN") } id).isOk &&
    !(base.startGloryEncounter { vanillaEffectEnv with monsterBlueprint := fun _ => none } id).isOk &&
    !(generateGloryEncounterMembers "UNKNOWN" (Rng.ofSeed 1)).isOk

def allGloryWave3C3Tests : List (String × Bool) :=
  [ ("glory_upfront_draw_and_refill", soloDraw)
  , ("glory_reflections_and_ancient_subset", epochAndAncients)
  , ("glory_discovery_then_double_boss", doubleBoss)
  , ("glory_blitz_multiplayer_tag_boundary", blitzAndTags)
  , ("glory_eighteen_enemy_openings", allOpenings)
  , ("glory_scroll_seed_rotation_and_unique_hp", scrolls)
  , ("glory_construct_menagerie", constructs)
  , ("glory_paired_rooms_rampart_and_possess", pairedRooms)
  , ("glory_knights_slots_and_hex_source", knights)
  , ("glory_axebot_and_fabricator_slots", botSlots)
  , ("glory_queen_companion_first", queen)
  , ("glory_aeonglass_dread_draw_pile", aeonglass)
  , ("glory_test_subject_last_act_rewards", lastActRewards)
  , ("glory_invalid_encounter_context", rejectInvalid) ]

end Sts2Tests.GloryWave3C3Tests
