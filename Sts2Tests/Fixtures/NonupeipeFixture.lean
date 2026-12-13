import Sts2Tests.Fixtures.AeonglassFixture
import Sts2Tests.Fixtures.InsatiableFixture

namespace Sts2Tests.Fixtures.NonupeipeFixture

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Combat Sts2Model.Content
open Sts2Tests.SilentHarness (makeCard)

private def env := vanillaEffectEnv
private def send (s : Expedition) (a : ExpeditionAction) : Except String Expedition := s.step env a
private def player (s : Expedition) : Except String Player :=
  s.nav.runState.players.head?.elim (.error "missing run player") .ok
private def combat (s : Expedition) : Except String CombatState := s.combat.elim (.error "expected combat") .ok
private def hero (s : CombatState) : Except String Creature := (s.findCreature 1).elim (.error "missing hero") .ok
private def playerCombat (s : CombatState) : Except String PlayerCombatState :=
  ((s.findPlayer 1).bind (·.combatState)).elim (.error "missing player combat state") .ok

private def start : MapCoord := ⟨3, 0⟩
private def boss : MapCoord := ⟨3, 1⟩
private def map : ActMap :=
  { startPoint := start, bossPoint := boss, points := [⟨start, .ancient, [boss]⟩, ⟨boss, .boss, []⟩] }
private def diadem := ModelId.mkRelic "DIAMOND_DIADEM"
private def antler := ModelId.mkRelic "BLESSED_ANTLER"
private def bracelet := ModelId.mkRelic "BEAUTIFUL_BRACELET"
private def glitter := ModelId.mkRelic "GLITTER"
private def coat := ModelId.mkRelic "FUR_COAT"
private def offers : List ModelId := [diadem, bracelet, antler]
private def more : List ModelId := [coat, glitter, diadem]

private def toBoss (s : Expedition) : Except String Expedition := do
  send (← send s .leaveRoom) (.enterPoint boss .boss)

private def victoryCheck : Except String Unit := do
  let deck ← Sts2Tests.Fixtures.AeonglassFixture.victoryDeck
  let third ← Sts2Tests.Fixtures.InsatiableFixture.winToThird deck Sts2Tests.Fixtures.AeonglassFixture.victoryRelics map
  let arrived ← third.enterNonupeipe offers
  let selected ← send arrived (.chooseAncientRelic 0)
  let bossRoom ← toBoss selected
  let opening ← bossRoom.startAeonglassBoss env
  let opened ← combat opening
  unless arrived.currentHp == 70 && opened.shuffleRng.any (fun r =>
      r.counter == third.nav.runState.rngSet.shuffle.counter + 1) &&
      opening.nav.runState.rngSet.niche.counter == third.nav.runState.rngSet.niche.counter + 1 &&
      (← hero opened).block == 20 do throw "act-three entry lost prior state or ignored Diadem"
  let won ← Sts2Tests.Fixtures.AeonglassFixture.finishVictory opening
  unless won.nav.runState.gold == third.nav.runState.gold &&
      (← player won).relics.any (·.modelId == diadem) && (← player won).deck == deck do
    throw "third-act result did not preserve the incoming rewards and deck"

private def bits (values : List Bool) : String :=
  String.intercalate "" (values.map (fun b => if b then "1" else "0"))

private def glitterReward (settled : Expedition) : Except String String := do
  let room ← toBoss settled
  let offered ← makeCard "SLICE"
  -- An explicitly supplied extra, not a default drop from the Act 3 boss.
  let target : Creature :=
    { id := 2, modelId := ModelId.mkMonster "BIG_DUMMY", side := .enemy, currentHp := 6, maxHp := 6 }
  let encounter : ExpeditionEncounter :=
    { id := ⟨"ENCOUNTER", "REWARD_WITNESS"⟩, enemies := [target]
      rewards := [.independent (.cards [offered])] }
  let arena ← send room (.startEncounter encounter)
  let some hit := (← playerCombat (← combat arena)).piles.hand.head? | throw "no reward witness attack"
  let reward ← send arena (.combatInput (.playCard hit.instanceId (some 2)))
  let claimed ← send reward (.chooseCard 0 0)
  let p ← player claimed
  let some card := p.deck.getLast? | throw "missing Glitter reward"
  unless card.instanceId > 6 && card.deckVersionId.isNone && p.deck.take 6 == (← player settled).deck do
    throw "wrong Glitter reward identity"
  let some enchant := card.enchantment | throw "Glitter did not apply Glam to the reward"
  return s!"{enchant.modelId.entry}:{enchant.amount}"

def vector (ascension : Nat) : Except String String := do
  if ascension == 0 then victoryCheck
  let cards ← (List.range 6).mapM fun i => makeCard "SLICE" (i + 1)
  let deck := cards.map fun c =>
    if c.instanceId < 5 then c
    else { c with enchantment := some { modelId := ModelId.mkEnchantment "SHARP", amount := 2 } }
  let p : Player :=
    { playerId := 1, creatureId := 1, characterId := ModelId.mkCharacter "SILENT", deck
      relics := [{ modelId := ModelId.mkRelic "RING_OF_THE_SNAKE", rarity := .starter }] }
  let nav : RunNavigationState :=
    { runState := { runSeed := 43, rngSet := RunRngSet.fromNativeSeed 43, currentActIndex := 2,
                    ascensionLevel := ascension, players := [p] }, actMap := map, currentCoord := start }
  let nav := nav.setPlayerRngs 1 { nonCombatGeneration := some (Rng.ofSeed 9) }
  let initial : Expedition := { nav, currentHp := 31, maxHp := 70, actCount := 3 }
  let entered ← initial.enterNonupeipe offers
  let silver ← send entered (.chooseAncientRelic 0)
  let swift ← send entered (.chooseAncientRelic 1)
  let energy ← send entered (.chooseAncientRelic 2)
  let optional ← initial.enterNonupeipe more
  let glossy ← send optional (.chooseAncientRelic 1)
  unless entered.nav.runState.rngSet == initial.nav.runState.rngSet &&
      entered.nav.playerRngs == initial.nav.playerRngs do throw "resolved offers consumed a random stream"
  let deckAfter := (← player swift).deck
  let swiftIds := deckAfter.filterMap fun c =>
    if c.enchantment.any (fun e => e.modelId == ModelId.mkEnchantment "SWIFT" && e.amount == 2)
    then some c.instanceId else none
  unless deckAfter.map (·.instanceId) == deck.map (·.instanceId) && deckAfter.drop 4 == deck.drop 4 &&
      (← player silver).deck == deck && (← player energy).deck == deck do
    throw "Nonupeipe changed permanent cards outside the selected effect"
  let silverRoom ← toBoss silver
  let silverCombat ← silverRoom.startAeonglassBoss env
  let before ← hero (← combat silverCombat)
  let afterRound ← send silverCombat (.combatInput .endTurn)
  let after ← hero (← combat afterRound)
  let energyRoom ← toBoss energy
  let energyStart ← energyRoom.startAeonglassBoss env
  let energyState ← combat energyStart
  let pcs ← playerCombat energyState
  let dazed := pcs.piles.allCards.filter (fun c => c.modelId == ModelId.mkCard "DAZED")
  unless dazed.all (fun c => c.ownerId == 1 && c.deckVersionId.isNone && c.hasKeyword .ethereal &&
      c.hasKeyword .unplayable) do throw "Antler produced a non-temporary Dazed"
  let wrongAct := { initial with nav.runState.currentActIndex := 1 }
  let modified := { initial with nav.runState.modifiers := [⟨"MODIFIER", "UNMODELED"⟩] }
  let noStream ← ({ initial with nav.playerRngs := [] } : Expedition).enterNonupeipe offers
  let left ← send silver .leaveRoom
  let rejected := fun s a => !(send s a).isOk
  let rejects := bits [!(wrongAct.enterNonupeipe offers).isOk, !(initial.enterNonupeipe [diadem, diadem, antler]).isOk,
    rejected entered .leaveRoom, rejected entered (.chooseAncientRelic 3), rejected optional (.chooseAncientRelic 0 (some [1])),
    rejected silver (.chooseAncientRelic 1), !(modified.enterNonupeipe offers).isOk,
    !(left.enterNonupeipe offers).isOk, rejected noStream (.chooseAncientRelic 1)]
  let valid := bits [validNonupeipeOffers p offers, validNonupeipeOffers p offers.reverse,
    validNonupeipeOffers p [diadem, diadem, antler], validNonupeipeOffers { p with deck := cards.take 4 } offers,
    validNonupeipeOffers { p with deck := cards.take 3 } offers, validNonupeipeOffers p more]
  let rng := (swift.nav.rngsFor 1).nonCombatGeneration.elim 0 (·.counter)
  let blur := before.getPowerAmount (ModelId.mkPower "BLUR_POWER")
  return s!"{entered.currentHp}:{entered.currentHp - initial.currentHp}:{entered.nav.runState.totalFloors}|{valid}|{rejects}|{String.intercalate "," (swiftIds.map toString)}:{rng}|{before.block}:{blur}:{after.currentHp}|{pcs.energy}:{dazed.length}:{energyState.shuffleRng.elim 0 (·.counter)}|{← glitterReward glossy}"

end Sts2Tests.Fixtures.NonupeipeFixture
