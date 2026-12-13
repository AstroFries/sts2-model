import Sts2Tests.SilentHarness

namespace Sts2Tests.Fixtures.PaelFixture

open Sts2Model.Core Sts2Model.Model Sts2Model.Run Sts2Model.Combat Sts2Model.Content
open Sts2Tests.SilentHarness (makeCard)

private def start : MapCoord := ⟨3, 0⟩
private def nearby : MapCoord := ⟨3, 1⟩
private def actMap : ActMap :=
  { startPoint := start, bossPoint := ⟨3, 2⟩,
    points := [⟨start, .ancient, [nearby]⟩, ⟨nearby, .monster, [⟨3, 2⟩]⟩, ⟨⟨3, 2⟩, .boss, []⟩] }

private def offers : List ModelId := ["PAELS_FLESH", "PAELS_CLAW", "PAELS_BLOOD"].map ModelId.mkRelic

private def apply (run : Expedition) (input : ExpeditionAction) : Except String Expedition :=
  run.step vanillaEffectEnv input

private def player (run : Expedition) : Except String Player := do
  let [p] := run.nav.runState.players | throw "fixture needs one player"
  return p

private def hand (run : Expedition) : Except String (List CardInstance) := do
  let some pcs := (run.combat.bind (·.findPlayer 1)).bind (·.combatState) | throw "fixture needs a hand"
  return pcs.piles.hand

private def startFixtureCombat (run : Expedition) (enemyHp : Nat) : Except String Expedition := do
  let left ← apply run .leaveRoom
  let arrived ← apply left (.enterPoint nearby .monster)
  let dummy : Creature :=
    { id := 2, side := .enemy, modelId := ModelId.mkMonster "BIG_DUMMY"
      currentHp := enemyHp, maxHp := enemyHp }
  apply arrived (.startEncounter { id := ⟨"ENCOUNTER", "TEST_DUMMY"⟩, enemies := [dummy] })

private def reportChoices (p : Player) : List Bool :=
  let onlyTwo := { p with deck := p.deck.take 2 }
  let exactlyThree := { p with deck := p.deck.take 3 }
  let wrongPool := [ModelId.mkRelic "PAELS_CLAW", ModelId.mkRelic "PAELS_FLESH", ModelId.mkRelic "PAELS_BLOOD"]
  let withTooth := offers.set 1 (ModelId.mkRelic "PAELS_TOOTH")
  let withLegion := offers.set 2 (ModelId.mkRelic "PAELS_LEGION")
  let egg : CardInstance :=
    { instanceId := 99, ownerId := 1, modelId := ModelId.mkCard "BYRDONIS_EGG", cardType := .quest
      rarity := .quest, targetType := .none, energyCost := CardEnergyCost.mkCanonical (-1), keywords := [.unplayable] }
  [validPaelOffers p offers, validPaelOffers exactlyThree offers,
   validPaelOffers onlyTwo offers, validPaelOffers p wrongPool,
   validPaelOffers p withTooth, validPaelOffers { p with deck := p.deck.take 4 } withTooth,
   validPaelOffers p withLegion, validPaelOffers { p with deck := p.deck ++ [egg] } withLegion]

private def bits (bs : List Bool) : String := String.intercalate "" (bs.map (fun b => if b then "1" else "0"))

/-- Both useful choices, using the same resolved deck and event. The no-opponent dummy
    isolates permanent card links and Blood's draw rule from enemy scripting. -/
def paelVector (ascension : Nat) : Except String String := do
  let defends ← (List.range 6).mapM fun i => makeCard "DEFEND_SILENT" (i + 1)
  let deck := defends.map fun c =>
    if c.instanceId == 5 then { c with enchantment := some { modelId := ModelId.mkEnchantment "ADROIT", amount := 2 } }
    else if c.instanceId == 6 then c.addKeyword .unplayable else c
  let attacks ← (List.range 12).mapM fun i => makeCard "STRIKE_SILENT" (i + 7)
  let p : Player :=
    { playerId := 1, creatureId := 1, characterId := ModelId.mkCharacter "SILENT", deck := deck ++ attacks
      relics := [{ modelId := ModelId.mkRelic "RING_OF_THE_SNAKE", rarity := .starter }] }
  let nav : RunNavigationState :=
    { runState := { currentActIndex := 1, ascensionLevel := ascension, players := [p] }, actMap, currentCoord := start }
  let before : Expedition := { nav, currentHp := 31, maxHp := 70, actCount := 3 }
  let after ← before.enterPael offers
  let unsupported ← before.enterPael (offers.set 2 (ModelId.mkRelic "PAELS_LEGION"))
  let claw ← apply after (.chooseAncientRelic 1)
  let blood ← apply after (.chooseAncientRelic 2)
  let clawPlayer ← player claw
  let bloodPlayer ← player blood
  let ids := (clawPlayer.deck.filterMap fun c =>
    if c.hasKeyword .exhaust && c.enchantment.any (fun e => e.modelId == ModelId.mkEnchantment "GOOPY" && e.amount == 1)
    then some c.instanceId else none)
  unless clawPlayer.deck.map (·.instanceId) == p.deck.map (·.instanceId) && bloodPlayer.deck == p.deck &&
      clawPlayer.deck[4]? == p.deck[4]? && clawPlayer.deck[5]? == p.deck[5]? do
    throw "wrong Pael permanent deck identity"
  let clawCombat ← startFixtureCombat claw 6
  let bloodCombat ← startFixtureCombat blood 80
  let clawHand ← hand clawCombat
  let bloodHand ← hand bloodCombat
  let some goopy := clawHand.find? (fun c => c.enchantment.any (·.modelId == ModelId.mkEnchantment "GOOPY")) |
    throw "missing Goopy combat copy"
  let some link := goopy.deckVersionId | throw "missing permanent link"
  let played ← apply clawCombat (.combatInput (.playCard goopy.instanceId))
  let some strike := (← hand played).find? (·.modelId == ModelId.mkCard "STRIKE_SILENT") |
    throw "missing test Strike"
  let finished ← apply played (.combatInput (.playCard strike.instanceId (some 2)))
  unless finished.phase == .rewards do throw "test fight did not settle"
  let persisted ← player finished
  let goopyAmount := (persisted.deck.find? (·.instanceId == link)).bind (·.enchantment) |>.elim 0 (·.amount)
  let nextBlood ← apply bloodCombat (.combatInput .endTurn)
  let rejected := fun run action => !(apply run action).isOk
  let rejects := [!({ before with nav.runState.currentActIndex := 0 }.enterPael offers).isOk,
    rejected after .leaveRoom, rejected unsupported (.chooseAncientRelic 2 (some [1])), rejected after (.chooseAncientRelic 3),
    rejected claw (.chooseAncientRelic 2), rejected claw (.obtainRelic (ModelId.mkRelic "PAELS_BLOOD")),
    !((← apply blood .leaveRoom).enterPael offers).isOk]
  let exactly := fun (p : Player) => String.intercalate "," (p.relics.map (·.modelId.entry))
  return s!"{after.currentHp}:{after.currentHp - before.currentHp}:{after.nav.runState.totalFloors}|{bits (reportChoices p)}|{bits rejects}|{String.intercalate "," (ids.map toString)}:{goopyAmount}|{exactly clawPlayer};{exactly bloodPlayer}|{clawHand.length},{bloodHand.length},{(← hand nextBlood).length}"

end Sts2Tests.Fixtures.PaelFixture
