/-
  Unified Special card definitions (68 cards, strictly sorted by `id`).
-/
import Sts2Model.Content.Types
import Sts2Model.Content.Cards.Hooks

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Combat Sts2Model.Command Sts2Model.Hook Sts2Model.Mechanics

def configureMadScience (card : CardInstance) (kind : CardType)
    (rider : String := "NONE") : CardInstance :=
  { card with
    cardType := kind
    targetType := if kind == .attack then .anyEnemy else .self
    gainsBlock := kind == .skill
    internalData := card.internalData.set InternalKey.madScienceRider (.str rider) }

def specialCardsChunk0 : List CardDef := [
  { id := "ABUNDANCE"
  , className := "Abundance"
  , baseCost := 1
  , cardType := .skill
  , rarity := .ancient
  , targetType := .self
  , keywords := [.exhaust]
  , upgradeOps := some [.energy (-1)]
  , onPlay := some (effSpec fun _ =>
      EffectM.chooseFromGeneratedPool .character (.cardType .power) 3 true false true) },
  { id := "APOTHEOSIS"
  , className := "Apotheosis"
  , baseCost := 2
  , cardType := .skill
  , rarity := .ancient
  , targetType := .self
  , keywords := [.exhaust, .innate]
  , upgradeOps := some [.energy (-1)]
  , onPlay := some (constSpec (EffectM.upgradeCombatCards none)) },
  { id := "APPARITION"
  , className := "Apparition"
  , baseCost := 1
  , cardType := .skill
  , rarity := .ancient
  , targetType := .self
  , keywords := [.ethereal, .exhaust]
  , upgradeOps := some [.removeKeyword .ethereal]
  , onPlay := some (constSpec (EffectM.applyPower .self (mkGenPower "INTANGIBLE_POWER" .buff .counter .none false) (Dec.ofInt 1))) },
  { id := "ASCENDERS_BANE"
  , className := "AscendersBane"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.eternal, .unplayable, .ethereal]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "BAD_LUCK"
  , className := "BadLuck"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.eternal, .unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndSelfDamage (fun _ => Dec.ofNat 13) DamageProps.cardHpLoss) },
  { id := "BECKON"
  , className := "Beckon"
  , baseCost := 1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndSelfDamage (fun _ => Dec.ofNat 6) DamageProps.cardHpLoss) },
  { id := "BRIGHTEST_FLAME"
  , className := "BrightestFlame"
  , baseCost := 0
  , cardType := .skill
  , rarity := .ancient
  , targetType := .self
  , onPlay := some (effSpec fun up =>
      if up then (do
        EffectM.gainEnergy 3
        let _ ← EffectM.draw 3
        EffectM.loseMaxHp .self (Dec.ofInt 2))
      else (do
        EffectM.gainEnergy 2
        let _ ← EffectM.draw 2
        EffectM.loseMaxHp .self (Dec.ofInt 2))) },
  { id := "BURN"
  , className := "Burn"
  , baseCost := -1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.unplayable]
  , baseDamage := Dec.ofInt 2
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndSelfDamage (fun _ => Dec.ofNat 2) DamageProps.cardUnpowered) },
  { id := "BYRDONIS_EGG"
  , className := "ByrdonisEgg"
  , baseCost := -1
  , cardType := .quest
  , rarity := .quest
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , restSiteHatchRelic := some (ModelId.mkRelic "BYRDPIP")
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "BYRD_SWOOP"
  , className := "ByrdSwoop"
  , baseCost := 0
  , cardType := .attack
  , rarity := .event
  , targetType := .anyEnemy
  , baseDamage := Dec.ofInt 14
  , upgradeOps := some [.damage (Dec.ofInt 4)]
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.attack .chosenTarget (Dec.ofInt 18) 1)
      else (EffectM.attack .chosenTarget (Dec.ofInt 14) 1)) },
  { id := "CALTROPS"
  , className := "Caltrops"
  , baseCost := 1
  , cardType := .power
  , rarity := .event
  , targetType := .self
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.applyPower .self (mkGenPower "THORNS_POWER" .buff .counter .none false) (Dec.ofInt 5))
      else (EffectM.applyPower .self (mkGenPower "THORNS_POWER" .buff .counter .none false) (Dec.ofInt 3))) },
  { id := "CLASH"
  , className := "Clash"
  , baseCost := 0
  , cardType := .attack
  , rarity := .event
  , targetType := .anyEnemy
  , baseDamage := Dec.ofInt 14
  , upgradeOps := some [.damage (Dec.ofInt 4)]
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.attack .chosenTarget (Dec.ofInt 18) 1)
      else (EffectM.attack .chosenTarget (Dec.ofInt 14) 1)) },
  { id := "CLUMSY"
  , className := "Clumsy"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable, .ethereal]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "CURSE_OF_THE_BELL"
  , className := "CurseOfTheBell"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.eternal, .unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "DAZED"
  , className := "Dazed"
  , baseCost := -1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.ethereal, .unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "DEBRIS"
  , className := "Debris"
  , baseCost := 1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.exhaust]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "DEBT"
  , className := "Debt"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => debtBehavior) },
  { id := "DECAY"
  , className := "Decay"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable]
  , baseDamage := Dec.ofInt 2
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndSelfDamage (fun _ => Dec.ofNat 2) DamageProps.cardUnpowered) },
  { id := "DEPRECATED_CARD"
  , className := "DeprecatedCard"
  , baseCost := 0
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.exhaust]
  , maxUpgradeLevel := 0
  , onPlay := some (constSpec (do
      let _ ← EffectM.draw 1
      EffectM.removeSourceDeckVersion)) },
  { id := "DINGY_DAGGER"
  , className := "DingyDagger"
  , baseCost := 0
  , cardType := .attack
  , rarity := .event
  , targetType := .anyEnemy
  , baseDamage := Dec.ofInt 7
  , maxUpgradeLevel := 999999999
  , upgradeOps := none
  , onPlay := some (constSpec EffectM.attackWithSourceDamage) },
  { id := "DISTRACTION"
  , className := "Distraction"
  , baseCost := 1
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , keywords := [.exhaust]
  , upgradeOps := some [.energy (-1)]
  , onPlay := some (effSpec fun _ =>
      EffectM.generatePoolCards .character (.cardType .skill) 1 true false .freeThisTurn) },
  { id := "DOUBT"
  , className := "Doubt"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndDebuff (ModelId.mkPower "WEAK_POWER")) },
  { id := "DOWSING"
  , className := "Dowsing"
  , baseCost := -1
  , cardType := .quest
  , rarity := .quest
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , unknownPointQuest := some ⟨4, "ABUNDANCE", [.monster, .elite]⟩
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "DUAL_WIELD"
  , className := "DualWield"
  , baseCost := 1
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , onPlay := some (effSpec fun up =>
      EffectM.cloneFromHand (.ofEitherType .attack .power) (if up then 2 else 1)) },
  { id := "ENLIGHTENMENT"
  , className := "Enlightenment"
  , baseCost := 0
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , onPlay := some (effSpec fun up =>
      let dur := if up then LocalCostModifierExpiration.endOfCombat else .endOfTurnOrWhenPlayed
      EffectM.modifyHandEnergyCosts ⟨1, .absolute, dur, true⟩ none false) }
]

def specialCardsChunk1 : List CardDef := [
  { id := "ENTHRALLED"
  , className := "Enthralled"
  , baseCost := 2
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.eternal]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => enthralledBehavior) },
  { id := "ENTRENCH"
  , className := "Entrench"
  , baseCost := 2
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , gainsBlock := true
  , upgradeOps := some [.energy (-1)]
  , onPlay := some (constSpec (do
        let blk ← EffectM.getActorBlock
        EffectM.gainBlock .self blk BlockProps.cardUnpowered)) },
  { id := "EXTERMINATE"
  , className := "Exterminate"
  , baseCost := 1
  , cardType := .attack
  , rarity := .event
  , targetType := .allEnemies
  , baseDamage := Dec.ofInt 3
  , upgradeOps := some [.damage (Dec.ofInt 1)]
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.attack .allEnemies (Dec.ofInt 4) 4)
      else (EffectM.attack .allEnemies (Dec.ofInt 3) 4)) },
  { id := "FEEDING_FRENZY"
  , className := "FeedingFrenzy"
  , baseCost := 0
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.applyPower .self (mkGenPower "FEEDING_FRENZY_POWER" .buff .counter .none false) (Dec.ofInt 7))
      else (EffectM.applyPower .self (mkGenPower "FEEDING_FRENZY_POWER" .buff .counter .none false) (Dec.ofInt 5))) },
  { id := "FOLLY"
  , className := "Folly"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable, .eternal, .innate, .ethereal]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "FRANTIC_ESCAPE"
  , className := "FranticEscape"
  , baseCost := 1
  , cardType := .status
  , rarity := .status
  , targetType := .self
  , maxUpgradeLevel := 0
  , onPlay := some (constSpec (do
        EffectM.modifyPowerTargetingActor (ModelId.mkPower "SANDPIT_POWER") Dec.one
        EffectM.addPlayedCardCombatCost 1)) },
  { id := "GOD_BYRD"
  , className := "GodByrd"
  , baseCost := 0
  , cardType := .skill
  , rarity := .event
  , targetType := .none
  , baseDamage := Dec.ofInt 30
  , upgradeOps := some [.damage (Dec.ofInt 10)]
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.applyPower .self (mkGenPower "GOD_BYRD_POWER" .buff .counter .none false) (Dec.ofInt 40))
      else (EffectM.applyPower .self (mkGenPower "GOD_BYRD_POWER" .buff .counter .none false) (Dec.ofInt 30))) },
  { id := "GREED"
  , className := "Greed"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.eternal, .unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "GUILTY"
  , className := "Guilty"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "HELLO_WORLD"
  , className := "HelloWorld"
  , baseCost := 1
  , cardType := .power
  , rarity := .event
  , targetType := .self
  , upgradeOps := some [.addKeyword .innate]
  , onPlay := some (constSpec (EffectM.applyPower .self (mkGenPower "HELLO_WORLD_POWER" .buff .counter .none false) (Dec.ofInt 1))) },
  { id := "INFECTION"
  , className := "Infection"
  , baseCost := -1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.unplayable]
  , baseDamage := Dec.ofInt 3
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndSelfDamage (fun _ => Dec.ofNat 3) DamageProps.cardUnpowered) },
  { id := "INJURY"
  , className := "Injury"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "LANTERN_KEY"
  , className := "LanternKey"
  , baseCost := -1
  , cardType := .quest
  , rarity := .quest
  , targetType := .self
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , forcedEventQuest := some ⟨2, ModelId.mkEvent "WAR_HISTORIAN_REPY"⟩
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "MAD_SCIENCE"
  , className := "MadScience"
  , baseCost := 1
  , cardType := .attack
  , rarity := .event
  , targetType := .anyEnemy
  , baseDamage := Dec.ofInt 12
  , baseBlock := Dec.ofInt 8
  , upgradeOps := some [.addKeyword .innate]
  , onPlay := some (effSpec fun _ => do
      let source := (← EffectM.getCtx).cardSource
      let kind := (source.map (·.cardType)).getD .attack
      let rider := (source.bind (·.internalData.getStr? InternalKey.madScienceRider)).getD "NONE"
      match kind with
      | .attack =>
          EffectM.attackWithSourceDamageHits (if rider == "VIOLENCE" then 3 else 1)
      | .skill =>
          EffectM.gainBlockWithSource
      | .power =>
          match rider with
          | "EXPERTISE" =>
              EffectM.applyPower .self (mkStrengthPower 2) (Dec.ofInt 2)
              EffectM.applyPower .self (mkDexterityPower 2) (Dec.ofInt 2)
          | "CURIOUS" =>
              EffectM.applyPower .self (mkGenPower "CURIOUS_POWER" .buff .counter .none false) (Dec.ofInt 1)
          | "IMPROVEMENT" =>
              EffectM.applyPower .self (mkGenPower "IMPROVEMENT_POWER" .buff .counter .none false) (Dec.ofInt 1)
          | _ => pure ()
      | _ => pure ()
      match rider with
      | "SAPPING" =>
          EffectM.applyPower .chosenTarget (mkWeakPower 2) (Dec.ofInt 2)
          EffectM.applyPower .chosenTarget (mkVulnerablePower 2) (Dec.ofInt 2)
      | "CHOKING" =>
          EffectM.applyPower .chosenTarget (mkGenPower "STRANGLE_POWER" .debuff .counter .instancedPerApplier false) (Dec.ofInt 6)
      | "ENERGIZED" =>
          EffectM.gainEnergy 2
      | "WISDOM" =>
          let _ ← EffectM.draw 3
      | "CHAOS" =>
          EffectM.generatePoolCards .character .all 1 true false .freeThisTurn
      | _ => pure ())
  , hooks := some (fun _ => madScienceBehavior) },
  { id := "MAUL"
  , className := "Maul"
  , baseCost := 1
  , cardType := .attack
  , rarity := .ancient
  , targetType := .anyEnemy
  , baseDamage := Dec.ofInt 5
  , upgradeOps := some [.damage (Dec.ofInt 1)]
  , onPlay := some (effSpec fun up => do
      EffectM.attackWithSourceDamageHits 2
      EffectM.addCombatDamageToMatching (·.modelId == ModelId.mkCard "MAUL") (Dec.ofInt (if up then 3 else 2))) },
  { id := "METAMORPHOSIS"
  , className := "Metamorphosis"
  , baseCost := 2
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , keywords := [.exhaust]
  , onPlay := some (effSpec fun up =>
      EffectM.generatePoolCards .character (.cardType .attack) (if up then 5 else 3)
        false false .freeThisCombat .draw .random) },
  { id := "MIGHTY_SHIELD"
  , className := "MightyShield"
  , baseCost := 1
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , baseBlock := Dec.ofInt 20
  , gainsBlock := true
  , upgradeOps := some [.block (Dec.ofInt 5)]
  , onPlay := some (effSpec fun up =>
      if up then (do
        EffectM.gainBlock .self (Dec.ofInt 25)
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false)
      else (do
        EffectM.gainBlock .self (Dec.ofInt 20)
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false)) },
  { id := "MIGHTY_WEAPON"
  , className := "MightyWeapon"
  , baseCost := 1
  , cardType := .attack
  , rarity := .event
  , targetType := .allEnemies
  , baseDamage := Dec.ofInt 25
  , upgradeOps := some [.damage (Dec.ofInt 5)]
  , onPlay := some (effSpec fun up =>
      if up then (do
        EffectM.attack .allEnemies (Dec.ofInt 30) 1
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false)
      else (do
        EffectM.attack .allEnemies (Dec.ofInt 25) 1
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false
        EffectM.addGeneratedCard "DAZED" .draw 1 .random false)) },
  { id := "NEOWS_FURY"
  , className := "NeowsFury"
  , baseCost := 1
  , cardType := .attack
  , rarity := .ancient
  , targetType := .anyEnemy
  , keywords := [.exhaust]
  , baseDamage := Dec.ofInt 10
  , upgradeOps := some [.damage (Dec.ofInt 4)]
  , onPlay := some (effSpec fun up =>
      do
        EffectM.attack .chosenTarget (Dec.ofNat (if up then 14 else 10))
        EffectM.returnChosenDiscardToHand (if up then 3 else 2) true) },
  { id := "NORMALITY"
  , className := "Normality"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => normalityBehavior) },
  { id := "OUTMANEUVER"
  , className := "Outmaneuver"
  , baseCost := 1
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.applyPower .self (mkGenPower "ENERGY_NEXT_TURN_POWER" .buff .counter .none false) (Dec.ofInt 3))
      else (EffectM.applyPower .self (mkGenPower "ENERGY_NEXT_TURN_POWER" .buff .counter .none false) (Dec.ofInt 2))) },
  { id := "PECK"
  , className := "Peck"
  , baseCost := 1
  , cardType := .attack
  , rarity := .event
  , targetType := .anyEnemy
  , baseDamage := Dec.ofInt 2
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.attack .chosenTarget (Dec.ofInt 2) 4)
      else (EffectM.attack .chosenTarget (Dec.ofInt 2) 3)) },
  { id := "POOR_SLEEP"
  , className := "PoorSleep"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable, .retain]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "REBOUND"
  , className := "Rebound"
  , baseCost := 1
  , cardType := .attack
  , rarity := .event
  , targetType := .anyEnemy
  , baseDamage := Dec.ofInt 9
  , upgradeOps := some [.damage (Dec.ofInt 3)]
  , onPlay := some (effSpec fun up =>
      if up then (do
        EffectM.attack .chosenTarget (Dec.ofInt 12) 1
        EffectM.applyPower .self (mkGenPower "REBOUND_POWER" .buff .counter .none false) (Dec.ofInt 1))
      else (do
        EffectM.attack .chosenTarget (Dec.ofInt 9) 1
        EffectM.applyPower .self (mkGenPower "REBOUND_POWER" .buff .counter .none false) (Dec.ofInt 1))) },
  { id := "REGRET"
  , className := "Regret"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => regretBehavior) }
]

def specialCardsChunk2 : List CardDef := [
  { id := "RELAX"
  , className := "Relax"
  , baseCost := 3
  , cardType := .skill
  , rarity := .ancient
  , targetType := .self
  , keywords := [.exhaust]
  , baseBlock := Dec.ofInt 16
  , gainsBlock := true
  , upgradeOps := some [.block (Dec.ofInt 2)]
  , onPlay := some (effSpec fun up =>
      if up then (do
        EffectM.gainBlock .self (Dec.ofInt 18)
        EffectM.applyPower .self (mkGenPower "DRAW_CARDS_NEXT_TURN_POWER" .buff .counter .none false) (Dec.ofInt 3)
        EffectM.applyPower .self (mkGenPower "ENERGY_NEXT_TURN_POWER" .buff .counter .none false) (Dec.ofInt 3))
      else (do
        EffectM.gainBlock .self (Dec.ofInt 16)
        EffectM.applyPower .self (mkGenPower "DRAW_CARDS_NEXT_TURN_POWER" .buff .counter .none false) (Dec.ofInt 2)
        EffectM.applyPower .self (mkGenPower "ENERGY_NEXT_TURN_POWER" .buff .counter .none false) (Dec.ofInt 2))) },
  { id := "RIP_AND_TEAR"
  , className := "RipAndTear"
  , baseCost := 1
  , cardType := .attack
  , rarity := .event
  , targetType := .randomEnemy
  , baseDamage := Dec.ofInt 7
  , upgradeOps := some [.damage (Dec.ofInt 2)]
  , onPlay := some (effSpec fun up =>
      if up then (EffectM.attack .randomEnemy (Dec.ofInt 9) 2)
      else (EffectM.attack .randomEnemy (Dec.ofInt 7) 2)) },
  { id := "SADNESS"
  , className := "Sadness"
  , baseCost := -1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.retain, .unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "SHAME"
  , className := "Shame"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndDebuff (ModelId.mkPower "FRAIL_POWER")) },
  { id := "SLIMED"
  , className := "Slimed"
  , baseCost := 1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.exhaust]
  , maxUpgradeLevel := 0
  , onPlay := some (constSpec (do
        let _ ← EffectM.draw 1)) },
  { id := "SOOT"
  , className := "Soot"
  , baseCost := -1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "SPOILS_MAP"
  , className := "SpoilsMap"
  , baseCost := -1
  , cardType := .quest
  , rarity := .quest
  , targetType := .self
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , spoilsMapQuest := some ⟨1, 600, none⟩
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "SPORE_MIND"
  , className := "SporeMind"
  , baseCost := 1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.exhaust]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "SQUASH"
  , className := "Squash"
  , baseCost := 1
  , cardType := .attack
  , rarity := .event
  , targetType := .anyEnemy
  , baseDamage := Dec.ofInt 10
  , upgradeOps := some [.damage (Dec.ofInt 2)]
  , onPlay := some (effSpec fun up =>
      if up then (do
        EffectM.attack .chosenTarget (Dec.ofInt 12) 1
        EffectM.applyPower .chosenTarget (mkGenPower "VULNERABLE_POWER" .debuff .counter .none false) (Dec.ofInt 3))
      else (do
        EffectM.attack .chosenTarget (Dec.ofInt 10) 1
        EffectM.applyPower .chosenTarget (mkGenPower "VULNERABLE_POWER" .debuff .counter .none false) (Dec.ofInt 2))) },
  { id := "STACK"
  , className := "Stack"
  , baseCost := 1
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , gainsBlock := true
  , onPlay := some (effSpec fun up =>
      if up then (do
        let cnt ← EffectM.getPileCount .discard
        EffectM.gainBlock .self (Dec.add (Dec.ofInt 3) (Dec.mul (Dec.ofInt 1) (Dec.ofNat cnt))))
      else (do
        let cnt ← EffectM.getPileCount .discard
        EffectM.gainBlock .self (Dec.ofNat cnt))) },
  { id := "TORIC_TOUGHNESS"
  , className := "ToricToughness"
  , baseCost := 2
  , cardType := .skill
  , rarity := .event
  , targetType := .self
  , baseBlock := Dec.ofInt 5
  , gainsBlock := true
  , upgradeOps := some [.block (Dec.ofInt 2)]
  , onPlay := some (effSpec fun up => do
      let blk ← EffectM.gainBlockVal .self (Dec.ofInt (if up then 7 else 5))
      EffectM.applyPowerAndPatch .self (mkGenPower "TORIC_TOUGHNESS_POWER" .buff .counter .instanced false)
        (Dec.ofInt 2) fun _ => [(InternalKey.toricToughnessBlock, some (.int blk.truncate))]) },
  { id := "TOXIC"
  , className := "Toxic"
  , baseCost := 1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.exhaust]
  , baseDamage := Dec.ofInt 5
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndSelfDamage (fun _ => Dec.ofNat 5) DamageProps.cardUnpowered) },
  { id := "VOID"
  , className := "Void"
  , baseCost := -1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.unplayable, .ethereal]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => voidCardBehavior) },
  { id := "WHISTLE"
  , className := "Whistle"
  , baseCost := 2
  , cardType := .attack
  , rarity := .ancient
  , targetType := .anyEnemy
  , keywords := [.exhaust]
  , baseDamage := Dec.ofInt 33
  , upgradeOps := some [.damage (Dec.ofInt 11)]
  , onPlay := some (effSpec fun up => do
      EffectM.attack .chosenTarget (Dec.ofInt (if up then 44 else 33))
      EffectM.stunTarget) },
  { id := "WISH"
  , className := "Wish"
  , baseCost := 0
  , cardType := .skill
  , rarity := .ancient
  , targetType := .self
  , keywords := [.exhaust]
  , upgradeOps := some [.addKeyword .retain]
  , onPlay := some (findInDrawSpec .all) },
  { id := "WITHER"
  , className := "Wither"
  , baseCost := -1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.unplayable]
  , baseDamage := Dec.ofInt 3
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec
  , hooks := some (fun _ => handEndSelfDamage (·.baseDamage) DamageProps.cardUnpowered) },
  { id := "WOUND"
  , className := "Wound"
  , baseCost := -1
  , cardType := .status
  , rarity := .status
  , targetType := .none
  , keywords := [.unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec },
  { id := "WRITHE"
  , className := "Writhe"
  , baseCost := -1
  , cardType := .curse
  , rarity := .curse
  , targetType := .none
  , keywords := [.innate, .unplayable]
  , maxUpgradeLevel := 0
  , inheritsEmptyOnPlay := true
  , onPlay := some emptyPlaySpec }
]

def specialCards : List CardDef :=
  specialCardsChunk0 ++ (specialCardsChunk1 ++ (specialCardsChunk2))

end Sts2Model.Content
