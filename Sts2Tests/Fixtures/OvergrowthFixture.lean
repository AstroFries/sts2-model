import Sts2Tests.SilentHarness
import Sts2Model.Replay.TraceCodec
import Sts2Tests.Fixtures.SilentVictoryFixture
import Sts2Tests.Fixtures.NativeRewardsFixture

namespace Sts2Tests.Fixtures.OvergrowthFixture

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Combat Sts2Model.Content
open Sts2Model.Command
open Sts2Model.Replay
open Sts2Tests.SilentHarness (reset step makeCard)

private def env := vanillaEffectEnv
private def start : MapCoord := ⟨3, 0⟩
private def weak : MapCoord := ⟨3, 1⟩
private def west : MapCoord := ⟨2, 2⟩
private def east : MapCoord := ⟨4, 2⟩
private def boss : MapCoord := ⟨3, 3⟩
private def map : ActMap :=
  { startPoint := start, bossPoint := boss, mapLength := 3
    points := [⟨start, .ancient, [weak]⟩, ⟨weak, .monster, [west, east]⟩,
               ⟨west, .shop, [boss]⟩, ⟨east, .shop, [boss]⟩, ⟨boss, .boss, []⟩] }

private def send (s : Expedition) (a : ExpeditionAction) : Except String Expedition := s.step env a
private def finishTurn (s : Expedition) : Except String Expedition := send s (.combatInput .endTurn)
private def battle (s : Expedition) : Except String CombatState :=
  s.combat.elim (.error "missing Overgrowth combat") .ok
private def creature (cs : CombatState) (id : CreatureId) : Except String Creature :=
  (cs.findCreature id).elim (.error s!"missing Overgrowth combatant {id}") .ok
private def runPlayer (s : Expedition) : Except String Player :=
  s.nav.runState.players.head?.elim (.error "missing Overgrowth run player") .ok
private def combatPlayer (cs : CombatState) : Except String PlayerCombatState :=
  ((cs.findPlayer 1).bind (·.combatState)).elim (.error "missing live Overgrowth player") .ok

private def startRoom (road : ActMap := map) : Except String Expedition := do
  let plan : Sts2Tests.SilentHarness.ActPlan :=
    { map := road, rooms := [(start, .neow ["GOLDEN_PEARL", "FISHING_ROD", "HEFTY_TABLET"])] }
  let initial ← reset [plan] 43
  unless initial.run.currentHp == 70 && initial.run.nav.runState.gold == 99 &&
      (← runPlayer initial.run).deck.length == 12 && !(step initial (.takeNeow 1)).isOk do
    throw "incorrect Silent opening or unsupported Neow option accepted"
  let openMap ← step (← step initial (.takeNeow 0)) .proceed
  send openMap.run (.enterPoint weak .monster)

private def starterFight (room : Expedition) : Except String Expedition := do
  let cards ← ["DEADLY_POISON", "DAGGER_SPRAY", "BACKFLIP"].mapM (fun entry => makeCard entry)
  room.startFuzzyWurmCrawlerWeak env
    [.independent (.gold 14), .independent (.potion (ModelId.mkPotion "FIRE_POTION")),
     .independent (.cards cards)]

private def winWeakRoom (opening : Expedition) : Except String Expedition := do
  let mut s := opening
  for _ in [:8] do
    if s.phase != .combat then break
    let pcs ← combatPlayer (← battle s)
    -- Free Weak, then early Poison, then spend remaining energy on Strike.
    let attacks := ["NEUTRALIZE", "DEADLY_POISON", "STRIKE_SILENT"].flatMap fun entry =>
      pcs.piles.hand.filter (·.modelId.entry == entry)
    for card in attacks do
      if s.phase != .combat then break
      if (← combatPlayer (← battle s)).energy == 0 then break
      s ← send s (.combatInput (.playCard card.instanceId (some 2)))
    if s.phase == .combat then s ← finishTurn s
  unless s.phase == .rewards && s.currentHp > 0 do throw "starter course did not win the weak encounter"
  return s

private def goToBoss (s : Expedition) : Except String Expedition := do
  let room ← send (← send s .leaveRoom) (.enterPoint boss .boss)
  let cards ← ["DEADLY_POISON", "DAGGER_SPRAY", "BACKFLIP"].mapM (fun entry => makeCard entry)
  room.startVantomBoss env [.independent (.gold 100), .independent (.cards cards)]

private def verifyOpening (opened kept : Expedition) : Except String Unit := do
  let cs ← battle opened
  let pc ← creature cs 1
  let player ← runPlayer kept
  let pcs ← combatPlayer cs
  let clones := pcs.piles.hand ++ pcs.piles.draw
  let ids := clones.filterMap (·.deckVersionId)
  let spent := kept.nav.runState.rngSet
  unless pc.currentHp == kept.currentHp && kept.currentHp < 70 &&
      pcs.piles.hand.length == 7 && ids.length == clones.length &&
      ids.mergeSort == (player.deck.map (·.instanceId)).mergeSort &&
      clones.all (fun c => c.instanceId ≥ kept.nextInstanceId && c.deckVersionId != some c.instanceId) &&
      cs.shuffleRng == some ((spent.shuffle.nextULong).2) &&
      cs.rng == spent.combatTargets && cs.monsterAiRng == some spent.monsterAi &&
      opened.nav.runState.rngSet.niche == (spent.niche.nextInt 1).2 &&
      (← creature cs 2).getPowerAmount (ModelId.mkPower "SLIPPERY_POWER") == 8 &&
      (← runPlayer opened).deck == player.deck do
    throw "Vantom opening lost run resources, named streams or persistent card identity"

private def waitForDefeat (opening : Expedition) : Except String Expedition := do
  let mut s := opening
  for _ in [:10] do
    if s.phase != .combat then break
    s ← finishTurn s
  unless s.phase == .terminal .defeat && s.currentHp == 0 && s.combat.isNone && s.rewards.isEmpty do
    throw "bad first-act defeat terminal"
  return s

/-- A supplied, abbreviated Overgrowth route; never replaces the starter deck or resets combat RNG. -/
private def routeCheck (room : Expedition) : Except String Unit := do
  let first ← starterFight room
  let win ← winWeakRoom first
  let gold ← send win (.claimGold 0)
  let withPotion ← send gold (.claimPotion 1)
  let claimed ← send withPotion (.chooseCard 2 0)
  let skipped ← send (← send (← send win (.skipReward 0)) (.skipReward 1)) (.skipReward 2)
  let westShop ← send (← send claimed .leaveRewards) (.enterPoint west .shop)
  let eastShop ← send (← send skipped .leaveRewards) (.enterPoint east .shop)
  let spray ← makeCard "DAGGER_SPRAY"
  let stocked ← send westShop (.stockMerchant [⟨spray, 50⟩])
  let bought ← send stocked (.buyMerchantCard 0)
  let removed ← send (← send eastShop (.stockMerchant [])) (.removeMerchantCard 1)
  let base ← runPlayer room
  let pack ← runPlayer bought
  let thin ← runPlayer removed
  let some poison := pack.deck[12]? | throw "missing won poison reward"
  let some boughtSpray := pack.deck[13]? | throw "missing bought Dagger Spray"
  unless bought.nav.runState.gold == 213 && removed.nav.runState.gold == 174 &&
      pack.deck.take 12 == base.deck && thin.deck == base.deck.drop 1 &&
      poison.modelId.entry == "DEADLY_POISON" && boughtSpray.modelId.entry == "DAGGER_SPRAY" &&
      poison.instanceId >= win.nextInstanceId && boughtSpray.instanceId > poison.instanceId &&
      poison.deckVersionId.isNone && boughtSpray.deckVersionId.isNone &&
      win.nav.runState.rngSet.shuffle.counter > room.nav.runState.rngSet.shuffle.counter &&
      !(send claimed (.skipReward 2)).isOk && !(send bought (.buyMerchantCard 0)).isOk do
    throw "wrong reward settlement, shop price, or persistent card identity"
  let opening ← goToBoss bought
  verifyOpening opening bought
  let cs ← battle opening
  let fire := some ({ modelId := ModelId.mkPotion "FIRE_POTION" } : PotionInstance)
  unless pack.potions == [fire, none, none] && thin.potions == [none, none, none] &&
      (cs.findPlayer 1).any (·.potions == pack.potions) &&
      !(send opening (.combatInput (.usePotion 0 (some 1)))).isOk do
    throw "potion did not carry to the second battle or targeting accepted the owner"
  let used ← send opening (.combatInput (.usePotion 0 (some 2)))
  let next ← battle used
  let before ← creature cs 2
  let after ← creature next 2
  let slippery := ModelId.mkPower "SLIPPERY_POWER"
  unless (next.findPlayer 1).any (·.potions == [none, none, none]) &&
      before.currentHp == after.currentHp + 1 && after.getPowerAmount slippery == 7 &&
      (← combatPlayer next).energy == (← combatPlayer cs).energy &&
      !(send used (.combatInput (.usePotion 0 (some 2)))).isOk do
    throw "carried Fire Potion did not use shared unpowered damage and Slippery"
  let lostAfterUse ← waitForDefeat used
  let other ← goToBoss removed
  verifyOpening other removed
  let lost ← waitForDefeat other
  unless (← runPlayer lostAfterUse).potions == [none, none, none] &&
      lost.nav.runState.gold == 174 do throw "defeat resurrected a used potion or changed gold"

private def potionEntries (p : Player) : String :=
  String.intercalate "," (p.potions.map fun opt => (opt.map (·.modelId.entry)).getD "-")

private def failedWith (result : Except String α) (expected : String) : Bool :=
  match result with
  | .error reason => reason == expected
  | .ok _ => false

def potionRewardVector (startsFull : Bool) : Except String String := do
  let original ← startRoom
  let potion (entry : String) : Option PotionInstance := some ⟨ModelId.mkPotion entry⟩
  let slots := if startsFull then [potion "ENERGY_POTION", potion "STRENGTH_POTION", potion "BLOCK_POTION"]
               else [none, potion "STRENGTH_POTION", none]
  let p ← runPlayer original
  let room := { original with nav.runState.players := [{ p with potions := slots }] }
  let won ← winWeakRoom (← starterFight room)
  let originalClaim := send won (.claimPotion 1)
  let freed ← if startsFull then send won (.discardPotion 1) else pure won
  let filled ← send freed (.claimPotion 1)
  let skipped ← send won (.skipReward 1)
  let unsupported := { won with rewards := [.independent (.potion (ModelId.mkPotion "POWDERED_DEMISE"))] }
  let sozu := { won with nav.runState.players :=
    [{ (← runPlayer won) with relics := [{ modelId := ModelId.mkRelic "SOZU" }] }] }
  unless (← runPlayer won).potions == slots && won.nav.playerRngs == filled.nav.playerRngs &&
      won.nav.runState.rngSet == filled.nav.runState.rngSet && won.nextInstanceId == filled.nextInstanceId &&
      (← runPlayer skipped).potions == slots &&
      failedWith (send unsupported (.claimPotion 0)) "unmodeled potion reward: POWDERED_DEMISE" &&
      failedWith (send sozu (.claimPotion 1)) "potion procurement not allowed" do
    throw "potion choice touched a random stream or admitted unsupported semantics"
  let flags := [
    originalClaim.isOk == !startsFull,
    !startsFull || failedWith originalClaim "potion inventory is full",
    !(send won (.claimGold 1)).isOk,
    !(send won (.chooseCard 1 0)).isOk,
    !(send won (.claimPotion 1 1)).isOk,
    !(send filled (.claimPotion 1)).isOk,
    !(send skipped (.claimPotion 1)).isOk,
    !(send freed (.discardPotion (if startsFull then 1 else 0))).isOk,
    !(send won .leaveRewards).isOk]
  let checked := String.intercalate "" (flags.map fun value => if value then "1" else "0")
  return s!"{potionEntries (← runPlayer won)}|{potionEntries (← runPlayer freed)}|{potionEntries (← runPlayer filled)}|{checked}"

def vector (ascension : Nat) : Except String String := do
  let room ← startRoom
  if ascension == 0 then routeCheck room
  let atAscension := { room with nav.runState.ascensionLevel := ascension }
  unless !(Expedition.startFuzzyWurmCrawlerWeak { atAscension with nav.runState.currentActIndex := 1 } env []).isOk &&
      !(Expedition.startFuzzyWurmCrawlerWeak { atAscension with nav.runState.currentRoom := .boss } env []).isOk do
    throw "invalid Fuzzy Wurm encounter admitted"
  let mut s ← atAscension.startFuzzyWurmCrawlerWeak env []
  let cs ← battle s
  let foe ← creature cs 2
  let some bp := env.monsterBlueprint foe.modelId | throw "missing Fuzzy Wurm blueprint"
  let opening := s!"{foe.currentHp}:{s.nav.runState.rngSet.niche.counter}"
  let mut turns := []
  for _ in [:4] do
    s ← finishTurn s
    let cs ← battle s
    let foe ← creature cs 2
    let hp := (← creature cs 1).currentHp
    let str := foe.getPowerAmount (ModelId.mkPower "STRENGTH_POWER")
    let last := foe.monster.map (·.currentMoveId) |>.getD ""
    let some node := bp.stateMachine.nodes last | throw "missing Fuzzy Wurm executed move"
    let .move followUp _ _ := node.kind | throw "Fuzzy Wurm move unexpectedly branches"
    turns := s!"{hp}:{str}:{last}>{followUp}" :: turns
  return String.intercalate "|" (opening :: turns.reverse)

private def nibbitCrossFight : Except String Unit := do
  let second : MapCoord := ⟨3, 2⟩
  let third : MapCoord := ⟨3, 3⟩
  let endPoint : MapCoord := ⟨3, 4⟩
  let points : List MapPoint := [⟨start, .ancient, [weak]⟩, ⟨weak, .monster, [second]⟩,
    ⟨second, .monster, [third]⟩, ⟨third, .monster, [endPoint]⟩, ⟨endPoint, .boss, []⟩]
  let path := { map with bossPoint := endPoint, mapLength := 4, points }
  let first ← startRoom path
  let won ← winWeakRoom (← starterFight first)
  let claimed ← send (← send (← send won (.claimGold 0)) (.claimPotion 1)) (.chooseCard 2 0)
  let room ← send (← send claimed .leaveRewards) (.enterPoint second .monster)
  let juice := ModelId.mkPotion "BEETLE_JUICE"
  let opened ← room.startNibbits env .weak [.independent (.gold 12), .independent (.potion juice)]
  let before ← battle opened
  let p ← runPlayer claimed
  let live ← combatPlayer before
  let ids := (live.piles.hand ++ live.piles.draw).filterMap (·.deckVersionId)
  let rngs := won.nav.runState.rngSet
  unless ids.mergeSort == (p.deck.map (·.instanceId)).mergeSort &&
      (← creature before 1).currentHp == won.currentHp &&
      before.shuffleRng == some rngs.shuffle.nextULong.2 &&
      opened.nav.runState.rngSet.niche == (rngs.niche.nextInt 5).2 &&
      before.monsterAiRng == some rngs.monsterAi do
    throw "Nibbits reset a persistent resource or reused the first battle's RNG"
  let used ← send opened (.combatInput (.usePotion 0 (some 2)))
  let settled ← winWeakRoom used
  let richer ← send settled (.claimGold 0)
  let supplied ← send richer (.claimPotion 1)
  let nextRoom ← send (← send supplied .leaveRewards) (.enterPoint third .monster)
  let beetle ← nextRoom.startShrinkerBeetleWeak env [.independent (.gold 12)]
  let cs ← battle beetle
  let before ← runPlayer nextRoom
  unless nextRoom.currentHp == settled.currentHp && before.deck == p.deck &&
      beetle.nav.runState.rngSet.niche == (settled.nav.runState.rngSet.niche.nextInt 3).2 &&
      cs.shuffleRng == some settled.nav.runState.rngSet.shuffle.nextULong.2 &&
      (cs.findPlayer 1).any (·.potions == [some ⟨juice⟩, none, none]) do
    throw "third combat lost the Nibbit rewards or carried the spent Fire Potion"
  let victory ← winWeakRoom (← send beetle (.combatInput (.usePotion 0 (some 2))))
  let done ← send (← send victory (.claimGold 0)) .leaveRewards
  unless done.phase == .map && done.currentHp > 0 && done.nav.runState.gold == 287 &&
      (← runPlayer done).potions == [none, none, none] && (← runPlayer done).deck == p.deck do
    throw "third victory failed to persist potion use, permanent deck, or gold"

private def nibbitDeaths (room : Expedition) : Except String Unit := do
  let p ← runPlayer room
  let fire : PotionInstance := ⟨ModelId.mkPotion "FIRE_POTION"⟩
  let supplied := { room with nav.runState.players := [{ p with potions := List.replicate 3 (some fire) }] }
  let mut s ← supplied.startNibbits env .normal []
  let cs ← battle s
  let front ← creature cs 2
  let back ← creature cs 3
  let wire := encodeCreature back
  let replay ← decodeCreature wire
  let missing : ExpeditionEncounter :=
    { id := ⟨"ENCOUNTER", "NIBBITS_NORMAL"⟩
      enemies := [{ front with monster := none }, back] }
  unless replay.monster == back.monster && wire.monsterMoveId == some "HISS_MOVE" &&
      failedWith (send supplied (.startEncounter missing)) "missing or invalid monster move state: NIBBIT" &&
      failedWith (execEnemyTurnHeadless env (cs.updateCreature 2 fun c => { c with monster := none }))
        "missing or invalid monster move state: NIBBIT" do
    throw "Nibbit opening was inferred without the resolved formation"
  for slot in [:3] do
    s ← send s (.combatInput (.usePotion slot (some 2)))
  let moved ← battle (← finishTurn s)
  let survivor ← creature moved 3
  unless (moved.findCreature 2).all Creature.isDead && (← creature moved 1).currentHp == room.currentHp &&
      survivor.monster.any (·.stateLog == ["HISS_MOVE"]) &&
      survivor.getPowerAmount (ModelId.mkPower "STRENGTH_POWER") == 2 do
    throw "dead front Nibbit moved or back Nibbit switched to the solo opening"

private def nativeRewardPool : Except String StandardCombatRewardPools := do
  let pool := NativeRewardsFixture.pool
  let cards ← pool.cards.mapM fun offer => do
    let card ← SilentVictoryFixture.makeRewardCard offer.modelId.entry
    return { offer with template := some { card with isCanonical := true } }
  return { pool with cards }

private def nativeRewardsCheck : Except String Unit := do
  let second : MapCoord := ⟨2, 2⟩
  let onward : MapCoord := ⟨2, 3⟩
  let treasure : MapCoord := ⟨4, 2⟩
  let afterChest : MapCoord := ⟨4, 3⟩
  let endPoint : MapCoord := ⟨3, 4⟩
  let points : List MapPoint := [⟨start, .ancient, [weak]⟩, ⟨weak, .monster, [second, treasure]⟩,
    ⟨second, .monster, [onward]⟩, ⟨onward, .shop, [endPoint]⟩, ⟨treasure, .treasure, [afterChest]⟩,
    ⟨afterChest, .monster, [endPoint]⟩,
    ⟨endPoint, .boss, []⟩]
  let road := { map with bossPoint := endPoint, mapLength := 4, points }
  let initial ← startRoom road
  let pool ← nativeRewardPool
  let room := { initial with standardRewardPools := some pool }
  let missing := { room with nav.playerRngs := [] }
  unless failedWith (missing.startFuzzyWurmCrawlerWeak env []) "missing player Rewards RNG" &&
      failedWith (room.startFuzzyWurmCrawlerWeak env [.independent (.gold 20)])
        "native reward generation cannot mix with resolved rewards" do
    throw "native rewards accepted a missing or conflicting input"
  let combat ← room.startFuzzyWurmCrawlerWeak env []
  unless combat.nav.playerRngs == room.nav.playerRngs && combat.nav.potionOdds == room.nav.potionOdds do
    throw "starting combat rolled post-victory rewards early"
  let opened ← battle combat
  let gremlin : Creature :=
    { id := 3, modelId := ModelId.mkMonster "FAT_GREMLIN", side := .enemy, currentHp := 1, maxHp := 1 }
  let withGremlin := { opened with enemies := opened.enemies ++ [gremlin] }
  let afterEscape := escapeCreature withGremlin (env.behaviorReg withGremlin) 3
  unless failedWith (winWeakRoom { combat with combat := some afterEscape })
      "unmodeled gold share after enemy escape" do
    throw "native rewards paid full gold for an unmodeled escape"
  let first ← winWeakRoom combat
  let [.independent (.gold 20) .pending, .independent (.potion energy) .pending,
      .independent (.rolledCards firstCards) .pending] := first.rewards | throw "wrong generated first reward bundle"
  let count (s : Expedition) := (s.nav.rngsFor 1).rewards.elim 0 (·.counter)
  unless count first == 13 && first.nav.potionOdds.currentValue.toBits == 1050253722 &&
      energy.entry == "ENERGY_POTION" &&
      firstCards.map (·.modelId.entry) == ["ACCELERANT", "BOUNCING_FLASK", "DEADLY_POISON"] do
    throw "first battle did not commit the native reward roll"
  let claimed ← send (← send (← send first (.claimGold 0)) (.claimPotion 1)) (.chooseCard 2 2)
  let next ← send (← send claimed .leaveRewards) (.enterPoint second .monster)
  let secondFight ← next.startNibbits env .weak []
  let consumed ← send secondFight (.combatInput (.usePotion 0 (some 1)))
  unless (← combatPlayer (← battle consumed)).energy == 5 do throw "rolled Energy Potion did not grant two energy"
  let settled ← winWeakRoom consumed
  let [.independent (.gold 11) .pending, .independent (.rolledCards secondCards) .pending] :=
    settled.rewards | throw "second battle rerolled the seed or invented a potion"
  unless count settled == 24 && settled.nav.potionOdds.currentValue.toBits == 1053609165 &&
      (← runPlayer settled).potions == [none, none, none] &&
      (← runPlayer settled).deck == (← runPlayer claimed).deck &&
      secondCards.map (·.modelId.entry) == ["DEADLY_POISON", "BACKFLIP", "BOUNCING_FLASK"] do
    throw "second rolled reward did not continue the same pity, RNG, inventory and deck"
  let chest ← send (← send claimed .leaveRewards) (.enterPoint treasure .treasure)
  let relic ← send chest (.obtainRelic (ModelId.mkRelic "WHITE_BEAST_STATUE"))
  let forcedRoom ← send (← send relic .leaveRoom) (.enterPoint afterChest .monster)
  let forced ← winWeakRoom (← forcedRoom.startNibbits env .weak [])
  unless count forced == 25 && forced.nav.potionOdds == first.nav.potionOdds &&
      failedWith (send forced (.claimPotion 1)) "unmodeled potion reward: POWDERED_DEMISE" &&
      (send forced (.skipReward 1)).isOk do
    throw "White Beast rerolled pity or filtered an unsupported potion from the native pool"

private def fullSilentPoolCheck : Except String Unit := do
  let shop1 : MapCoord := ⟨3, 2⟩
  let unknown : MapCoord := ⟨3, 3⟩
  let shop2 : MapCoord := ⟨3, 4⟩
  let rest : MapCoord := ⟨3, 5⟩
  let fight : MapCoord := ⟨3, 6⟩
  let last : MapCoord := ⟨3, 7⟩
  let road := { map with bossPoint := last, mapLength := 7, points :=
    [⟨start, .ancient, [weak]⟩, ⟨weak, .monster, [shop1]⟩, ⟨shop1, .shop, [unknown]⟩,
      ⟨unknown, .unknown, [shop2]⟩, ⟨shop2, .shop, [rest]⟩, ⟨rest, .restSite, [fight]⟩,
      ⟨fight, .monster, [last]⟩, ⟨last, .boss, []⟩] }
  let room ← startRoom road
  let win (unlocks : SilentRewardUnlocks) := do
    let pool ← silentRewardPools unlocks
    winWeakRoom (← ({ room with standardRewardPools := some pool } : Expedition).startFuzzyWurmCrawlerWeak env [])
  let locked ← win {}
  let claimedBackstab ← send locked (.chooseCard 2 0)
  let some backstabPerm := (← runPlayer claimedBackstab).deck.getLast? | throw "missing claimed BACKSTAB"
  unless backstabPerm.modelId.entry == "BACKSTAB" && backstabPerm.baseDamage == Dec.ofNat 11 &&
      backstabPerm.keywords == [.exhaust, .innate] do
    throw "BACKSTAB did not materialize with canonical stats"
  let fakeLocked := { locked with rewards :=
    [.independent (.rolledCards
      [ { candidate := ⟨ModelId.mkCard "BYRDONIS_EGG", .rare, none⟩, upgraded := false }
      , { candidate := ⟨ModelId.mkCard "UNKNOWN_CARD_999", .common, none⟩, upgraded := false } ])] }
  let unmodeledEnv := { env with cardEffect := fun c => if c.modelId.entry == "BYRDONIS_EGG" then none else env.cardEffect c }
  unless failedWith (fakeLocked.step unmodeledEnv (.chooseCard 0 0)) "unmodeled reward card behavior: BYRDONIS_EGG" &&
      failedWith (send fakeLocked (.chooseCard 0 1)) "unmodeled reward card construction: UNKNOWN_CARD_999" do
    throw "missing constructor or unmodeled card was mistaken for a usable reward"
  let won ← win
    { silent2 := true, silent4 := true, silent5 := true, silent7 := true, potion1 := true, potion2 := true }
  let [.independent (.gold 20) .pending, .independent (.potion potion) .pending,
    .independent (.rolledCards cards) .pending] := won.rewards | throw "wrong full Silent reward offer"
  unless potion.entry == "EXPLOSIVE_AMPOULE" &&
      cards.map (·.modelId.entry) == ["ACROBATICS", "FLECHETTES", "SLICE"] do
    throw "full Silent pool did not produce the original offer"
  let skipped ← send won (.skipReward 2)
  let initial ← runPlayer won
  unless (← runPlayer skipped).deck == initial.deck && skipped.nav.playerRngs == won.nav.playerRngs do
    throw "skipping changed the deck or Rewards stream"
  let prepared ← send (← send won (.claimGold 0)) (.claimPotion 1)
  let cases : List (String × Int × Nat × Nat) :=
    [("ACROBATICS", 1, 0, 0), ("FLECHETTES", 1, 5, 7), ("SLICE", 0, 6, 9)]
  for ((entry, cost, base, upgraded), slot) in cases.zipIdx do
    let claimed ← send prepared (.chooseCard 2 slot)
    let some permanent := (← runPlayer claimed).deck.getLast? | throw "missing claimed card"
    unless permanent.modelId.entry == entry && permanent.energyCost.baseCost == cost &&
        permanent.baseDamage == Dec.ofNat base && permanent.instanceId == won.nextInstanceId &&
        !permanent.isCanonical && permanent.deckVersionId.isNone && permanent.ownerId == 1 &&
        claimed.nav.playerRngs == won.nav.playerRngs do
      throw s!"wrong source card or Rewards stream after claiming {entry}"
    let mut travel ← send claimed .leaveRewards
    for (coord, kind) in [(shop1, RoomType.shop), (unknown, .treasure), (shop2, .shop)] do
      travel ← send (← send travel (.enterPoint coord kind)) .leaveRoom
    let camp ← send travel (.enterPoint rest .restSite)
    let improved ← send camp (.restSmith permanent.instanceId)
    let ready ← send (← send improved .leaveRoom) (.enterPoint fight .monster)
    let opening ← ready.startNibbits env .normal []
    unless failedWith (send opening (.combatInput (.usePotion 0 (some 2))))
        "potion cannot be used: EXPLOSIVE_AMPOULE" do
      throw "all-enemy potion accepted a single target"
    let mut active ← send opening (.combatInput (.usePotion 0))
    let before ← battle opening
    let used ← battle active
    unless before.enemies.length == 2 && used.enemies.map (·.currentHp) ==
        before.enemies.map (fun enemy => enemy.currentHp - 10) &&
        (used.findPlayer 1).any (fun p => p.potions == [none, none, none]) &&
        failedWith (send active (.combatInput (.usePotion 0))) "empty potion slot" do
      throw "Explosive Ampoule did not hit both Nibbits once or was not consumed"
    for _ in [:3] do
      if (← combatPlayer (← battle active)).piles.hand.any (·.deckVersionId == some permanent.instanceId) then break
      active ← finishTurn active
    let cs ← battle active
    let pcs ← combatPlayer cs
    let some card := pcs.piles.hand.find? (·.deckVersionId == some permanent.instanceId) |
      throw s!"claimed {entry} was not drawn in the next combat"
    unless card.instanceId != permanent.instanceId && card.upgradeLevel == 1 &&
        card.baseDamage == Dec.ofNat upgraded && card.energyCost.baseCost == cost do
      throw s!"{entry} lost its upgrade or instance link at combat entry"
    if entry == "ACROBATICS" then
      let paused ← send active (.combatInput (.playCard card.instanceId))
      let some choice := paused.pendingCard | throw "Acrobatics+ did not pause after drawing"
      let drawn ← combatPlayer (← battle paused)
      let ids := drawn.piles.hand.map (·.instanceId)
      let some discard := ids.getLast? | throw "Acrobatics+ drew no discardable card"
      unless ids.length == min 10 (pcs.piles.hand.length - 1 + 4) &&
          choice.candidates == ids && !choice.automatic && (drawn.piles.play.map (·.instanceId)).contains card.instanceId &&
          !(send paused (.combatInput (.answerCardChoice 1 choice.choiceId (.cards [card.instanceId])))).isOk do
        throw "Acrobatics+ offered a wrong candidate set or drew in the wrong phase"
      let resumed ← send paused (.combatInput (.answerCardChoice 1 choice.choiceId (.cards [discard])))
      let done ← combatPlayer (← battle resumed)
      let discarded := done.piles.discard.drop (done.piles.discard.length - 2)
      unless resumed.pendingCard.isNone && done.energy + 1 == pcs.energy &&
          done.piles.hand.map (·.instanceId) == ids.filter (· != discard) &&
          discarded.map (·.instanceId) == [discard, card.instanceId] do
        throw "Acrobatics+ discarded or paid more than once"
    else
      let enemy ← creature cs 3
      let hits := if entry == "FLECHETTES" then pcs.piles.hand.countP (·.cardType == .skill) else 1
      let played ← send active (.combatInput (.playCard card.instanceId (some 3)))
      let after ← battle played
      let hp := (after.findCreature 3).elim 0 (·.currentHp)
      unless hits > 0 && hp == enemy.currentHp - (hits * upgraded - enemy.block) &&
          (← combatPlayer after).energy + cost.toNat == pcs.energy do
        throw s!"{entry} used the wrong energy or attack program"

def nibbitsVector (ascension : Nat) : Except String String := do
  let start ← startRoom
  let room := { start with currentHp := 100, maxHp := 100, nav.runState.ascensionLevel := ascension }
  if ascension == 0 then
    nibbitCrossFight
    nibbitDeaths room
    nativeRewardsCheck
    fullSilentPoolCheck
    unless !(Expedition.startNibbits { room with nav.runState.currentActIndex := 1 } env .weak []).isOk do
      throw "Nibbits were admitted outside Overgrowth"
  let run (formation : NibbitsFormation) : Except String String := do
    let mut active ← room.startNibbits env formation []
    let cs ← battle active
    let opening := String.intercalate "," (cs.enemies.map fun c =>
      s!"{c.currentHp}@{c.monster.map (·.currentMoveId) |>.getD ""}")
    let mut rounds := [s!"{opening}:{active.nav.runState.rngSet.niche.counter}"]
    for _ in [:3] do
      active ← finishTurn active
      let cs ← battle active
      let enemies := String.intercalate "," (cs.enemies.map fun c =>
        let move := c.monster.map (·.currentMoveId) |>.getD ""
        s!"{move}:{c.block}:{c.getPowerAmount (ModelId.mkPower "STRENGTH_POWER")}")
      unless cs.monsterAiRng == some room.nav.runState.rngSet.monsterAi do
        throw "deterministic Nibbit opening or cycle consumed Monster AI"
      rounds := s!"{(← creature cs 1).currentHp}/{enemies}" :: rounds
    return String.intercalate "|" rounds.reverse
  return s!"{← run .weak};{← run .normal}"

private def shrinkMid := ModelId.mkPower "SHRINK_POWER"

private def shrinkState (cs : CombatState) (id : CreatureId) : String :=
  match (cs.findCreature id).bind (·.getPower shrinkMid) with
  | none => "-"
  | some power => s!"{power.amount}:{if power.stackType == .single then "S" else "C"}:{power.applierId.getD 0}"

private def shrinkDeaths (initial : CombatState) : Except String String := do
  let dummy (id : CreatureId) : Creature :=
    { id, modelId := ModelId.mkMonster "BIG_DUMMY", side := .enemy, currentHp := 80, maxHp := 80 }
  let cs := { initial with enemies := initial.enemies ++ [dummy 3, dummy 4] }
  let applyTo (s : CombatState) (target : CreatureId) (delta : Int) (source : CreatureId) :=
    (applyPower s (env.behaviorReg s)
      { instanceId := 0, modelId := shrinkMid, ownerId := target, allowNegative := true, powerType := .debuff }
      target (Dec.ofInt delta) (some source)).1
  let stacked := applyTo cs 1 4 3
  let zeroed := applyTo stacked 1 (-3) 3
  let negative := applyTo (applyTo zeroed 1 1 3) 1 (-2) 2
  let linked := applyTo stacked 4 4 1
  let other := (kill linked (env.behaviorReg linked) 3).1
  let dead := (damageSingleTarget other (env.behaviorReg other) 2 (Dec.ofNat 99)
    DamageProps.nonCardUnpowered (some 1) none).1
  let playerDied := (kill dead (env.behaviorReg dead) 1).1
  let still := dispatchConfirmedDeath linked (env.behaviorReg linked) 2 none
  unless shrinkState still 1 == shrinkState linked 1 do throw "Shrink detached before the applier's confirmed death"
  let escaped := escapeCreature linked (env.behaviorReg linked) 2
  let shielded := cs.updateCreature 3 fun c =>
    let artifact : PowerInstance :=
      { instanceId := 999, modelId := ModelId.mkPower "ARTIFACT_POWER", ownerId := 3, amount := 1 }
    { c with powers := [artifact] }
  let resisted := applyTo shielded 3 (-1) 2
  unless (← creature resisted 3).powers.isEmpty do throw "Artifact failed to cancel Shrink"
  let some infinite := (← creature initial 1).getPower shrinkMid | throw "missing initial Shrink"
  let wire := encodePower infinite
  unless (← decodePower 1 wire).applierId == some 2 &&
      !(decodePower 1 { wire with applierId := none }).isOk &&
      !(decodePower 1 { wire with stackType := "counter" }).isOk do
    throw "invalid Shrink trace state accepted"
  return s!"{shrinkState stacked 1},{shrinkState zeroed 1},{shrinkState negative 1},{shrinkState other 1},{shrinkState dead 1},{shrinkState playerDied 4},{shrinkState escaped 1},{shrinkState resisted 3}"

def shrinkVector (ascension : Nat) : Except String String := do
  let room ← startRoom
  let p ← runPlayer room
  let juice := ModelId.mkPotion "BEETLE_JUICE"
  let fire := ModelId.mkPotion "FIRE_POTION"
  let room := { room with nav.runState.ascensionLevel := ascension
                          nav.runState.players := [{ p with potions := [some ⟨juice⟩, some ⟨fire⟩] }] }
  let opened ← room.startShrinkerBeetleWeak env []
  let opening ← battle opened
  let enemy ← creature opening 2
  let first ← finishTurn opened
  let cs ← battle first
  let death ← shrinkDeaths cs
  let some card := (← combatPlayer cs).piles.hand.find? (·.modelId.entry == "STRIKE_SILENT") |
    throw "missing powered attack"
  let struck ← send first (.combatInput (.playCard card.instanceId (some 2)))
  let hitHp := (← creature (← battle struck) 2).currentHp
  let burned ← send struck (.combatInput (.usePotion 1 (some 2)))
  let burnHp := (← creature (← battle burned) 2).currentHp
  let mut s ← send burned (.combatInput (.usePotion 0 (some 2)))
  let finite := shrinkState (← battle s) 2
  let mut rounds := []
  for _ in [:5] do
    s ← finishTurn s
    let cs ← battle s
    unless shrinkState cs 1 == "-1:S:2" do throw "indefinite Shrink ticked down"
    rounds := s!"{(← creature cs 1).currentHp}:{shrinkState cs 2}" :: rounds
  return s!"{enemy.maxHp}:{opened.nav.runState.rngSet.niche.counter}|{shrinkState cs 1}|{hitHp},{burnHp}|{finite}|{String.intercalate "," rounds.reverse}|{death}"

end Sts2Tests.Fixtures.OvergrowthFixture
