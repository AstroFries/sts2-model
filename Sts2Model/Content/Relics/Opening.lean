/-
  Combat-room entry, opening turn, and victory Relic behaviors.
  Reference: `reference/sts2/MegaCrit.Sts2.Core.Models.Relics/*.cs`
-/
import Sts2Model.Hook.Behavior

namespace Sts2Model.Content

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Hook

def combatRoomPowerRelic (power : ModelId) (allowNegative : Bool := false) (amount : Int := 1) : HookBehavior :=
  { afterCombatRoomEntered := fun ctx _ =>
      ctx.ownerId.elim [] fun owner => [.applyPowerById owner power amount .buff allowNegative (some owner)] }

private def openingBlockRelic (block : Nat) : HookBehavior :=
  { beforeCombatStart := fun ctx _ =>
      ctx.ownerId.elim [] fun owner => [.gainBlock owner (Dec.ofNat block) BlockProps.nonCardUnpowered] }

private def turnBlockRelic (turn block : Nat) : HookBehavior :=
  { afterBlockCleared := fun ctx cs creature =>
      if ctx.ownerId == some creature.id &&
          ((ctx.playerId.bind cs.findPlayer).bind (·.combatState)).any (·.turnNumber == turn) then
        [.gainBlock creature.id (Dec.ofNat block) BlockProps.nonCardUnpowered]
      else [] }

def openingEnemyDebuffRelic (power : ModelId) (amount : Int) : HookBehavior :=
  { beforeSideTurnStart := fun ctx cs _ participants =>
      match ctx.ownerId, (ctx.playerId.bind cs.findPlayer).bind (·.combatState) with
      | some owner, some pcs =>
          if participants.contains owner && pcs.turnNumber ≤ 1 then
            cs.hittableEnemies.map fun target =>
              .applyPowerById target.id power amount .debuff false (some owner)
          else []
      | _, _ => [] }

def openingHandGeneration (effect : BeforeHandDrawEffect) (includeTurnZero : Bool := false) : HookBehavior :=
  { beforeHandDraw := fun ctx _ player =>
      if ctx.ownerId == some player.creatureId &&
          player.combatState.any (fun pcs => pcs.turnNumber == 1 || (includeTurnZero && pcs.turnNumber == 0)) then
        [effect]
      else [] }

def blessedAntlerBehavior : HookBehavior :=
  { openingHandGeneration (.generateBatch [("DAZED", 3)] .draw .random) with
    modifyMaxEnergy := fun ctx player amount =>
      if ctx.ownerId == some player.creatureId then amount.add Dec.one else amount }

private def openingTurnHeal (amount : Nat) : HookBehavior :=
  { afterPlayerTurnStartLate := fun ctx _ player => pure <|
      if ctx.ownerId == some player.creatureId && player.combatState.any (·.turnNumber <= 1) then
        [.heal player.creatureId (Dec.ofNat amount)]
      else [] }

private def healOnVictory (amount : Nat) : HookBehavior :=
  { afterCombatVictory := fun ctx cs =>
      match ctx.ownerId.bind cs.findCreature with
      | some owner => if owner.isAlive then [.heal owner.id (Dec.ofNat amount)] else []
      | none => [] }

private def meatOnTheBoneBehavior : HookBehavior :=
  { afterCombatVictoryEarly := fun ctx cs =>
      match ctx.ownerId.bind cs.findCreature with
      | some owner =>
          if owner.isAlive && owner.currentHp <= owner.maxHp / 2 then [.heal owner.id (Dec.ofNat 12)]
          else []
      | none => [] }

def ownerSideStartRelic (effect : Player → List HookEffect) (firstOnly : Bool := false) : HookBehavior :=
  { afterSideTurnStart := fun ctx cs _ participants =>
      match ctx.playerId.bind cs.findPlayer with
      | some p =>
          if participants.contains p.creatureId && p.combatState.any (fun pcs => !firstOnly || pcs.turnNumber ≤ 1) then
            effect p
          else []
      | none => [] }

def openingRelicEffect (effect : PlayerId → HookEffect) : HookBehavior :=
  ownerSideStartRelic (fun p => [effect p.playerId]) true

private def infusedCoreBehavior : HookBehavior :=
  { openingRelicEffect (fun pid => .channelOrb pid .lightning 3) with
    modifyOrbValue := fun ctx p kind value =>
      if ctx.playerId == some p.playerId && kind == .lightning then value.add Dec.one else value }

private def boundPhylacteryBehavior : HookBehavior :=
  { beforeCombatStart := fun ctx _ =>
      ctx.playerId.elim [] fun pid => [.summonOsty pid Dec.one]
    afterEnergyResetLate := fun ctx player =>
      if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber != 1) then
        [.summonOsty player.playerId Dec.one]
      else [] }

private def phylacteryUnboundBehavior : HookBehavior :=
  { beforeCombatStart := fun ctx _ =>
      ctx.playerId.elim [] fun pid => [.summonOsty pid (Dec.ofInt 5)]
    afterSideTurnStart := fun ctx _ _ participants =>
      match ctx.ownerId, ctx.playerId with
      | some owner, some pid =>
          if participants.contains owner then [.summonOsty pid (Dec.ofInt 2)] else []
      | _, _ => [] }

def crackedCoreBehavior : HookBehavior :=
  { beforeSideTurnStart := fun ctx cs _ participants =>
      match ctx.ownerId, ctx.playerId, (ctx.playerId.bind cs.findPlayer).bind (·.combatState) with
      | some owner, some pid, some pcs =>
          if participants.contains owner && pcs.turnNumber ≤ 1 then [.channelOrb pid .lightning 1]
          else []
      | _, _, _ => [] }

def divineRightBehavior : HookBehavior :=
  { afterCombatRoomEntered := fun ctx _ =>
      ctx.playerId.elim [] fun pid => [.gainStars pid 3] }

def songBowBehavior : HookBehavior :=
  combatRoomPowerRelic (ModelId.mkPower "AIM_POWER") (amount := 6)

def powerCellBehavior : HookBehavior :=
  { beforeSideTurnStartPile := fun ctx cs _ participants =>
      match ctx.playerId.bind cs.findPlayer with
      | some p =>
          if participants.contains p.creatureId && p.combatState.any (·.turnNumber ≤ 1) then
            [.moveZeroCostDrawToHand p.playerId 2]
          else []
      | none => [] }

def distinctPoolSideStartRelic (entriesFor : Player → Bool → List String) (count : Nat) : HookBehavior :=
  { afterSideTurnStartPile := fun ctx cs _ participants =>
      match ctx.playerId.bind cs.findPlayer with
      | some p =>
          if participants.contains p.creatureId && p.combatState.any (·.turnNumber ≤ 1) then
            let entries := entriesFor p (cs.players.length > 1)
            if entries.isEmpty then [] else [.generateDistinctFromList p.playerId entries count .hand .bottom]
          else []
      | none => [] }

def distinctPoolBeforeDrawRelic (entriesFor : Player → Bool → List String) (count : Nat) : HookBehavior :=
  { beforeHandDraw := fun ctx cs player =>
      if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber ≤ 1) then
        let entries := entriesFor player (cs.players.length > 1)
        if entries.isEmpty then [] else [.generateDistinctFromList entries count .hand .bottom]
      else [] }

def symbioticVirusBehavior : HookBehavior :=
  openingRelicEffect (fun pid => .channelOrb pid .dark 1)

def exerciseMatBehavior : HookBehavior :=
  ownerSideStartRelic (fun p =>
    [.applyPowerById p.creatureId (ModelId.mkPower "STRETCH_POWER") 6 .buff false (some p.creatureId)]) true

private def turnEnergyRelic (targetTurn energy : Nat) : HookBehavior :=
  ownerSideStartRelic (fun p =>
    if p.combatState.any (·.turnNumber == targetTurn) then [.gainEnergy p.playerId energy] else [])

private def breadBehavior : HookBehavior :=
  { modifyMaxEnergy := fun ctx player amount =>
      if ctx.playerId == some player.playerId && !player.combatState.any (·.turnNumber == 1) then
        amount.add Dec.one
      else amount
    afterSideTurnStart := fun ctx cs _ participants =>
      match ctx.playerId.bind cs.findPlayer with
      | some p =>
          if participants.contains p.creatureId && p.combatState.any (·.turnNumber == 1) then
            [.loseEnergy p.playerId 2]
          else []
      | none => [] }

private def festivePopperBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player => pure <|
      if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber == 1) then
        [.damageEnemies player.creatureId (Dec.ofNat 9) DamageProps.nonCardUnpowered]
      else [] }

private def mercuryHourglassBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player => pure <|
      if ctx.playerId == some player.playerId then
        [.damageEnemies player.creatureId (Dec.ofNat 3) DamageProps.nonCardUnpowered]
      else [] }

private def bellowsBehavior : HookBehavior :=
  { afterPlayerTurnStart := fun ctx _ player => pure <|
      if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber ≤ 1) then
        [.upgradeHandCards player.playerId]
      else [] }

private def petrifiedToadBehavior : HookBehavior :=
  { beforeCombatStartLate := fun ctx _ =>
      ctx.playerId.elim [] fun pid => [.procurePotion pid (ModelId.mkPotion "POTION_SHAPED_ROCK")] }

private def sparklingRougeBehavior : HookBehavior :=
  { afterBlockCleared := fun ctx cs creature =>
      if ctx.ownerId == some creature.id &&
          ((ctx.playerId.bind cs.findPlayer).bind (·.combatState)).any (·.turnNumber == 3) then
        [ .applyPowerById creature.id (ModelId.mkPower "STRENGTH_POWER") 1 .buff true (some creature.id)
        , .applyPowerById creature.id (ModelId.mkPower "DEXTERITY_POWER") 1 .buff true (some creature.id) ]
      else [] }

private def gorgetBehavior : HookBehavior :=
  { afterCombatRoomEntered := fun ctx cs =>
      match ctx.playerId.bind cs.findPlayer with
      | none => []
      | some p =>
          [.applyPowerById p.creatureId (ModelId.mkPower "PLATING_POWER") 4 .buff false (some p.creatureId)] }

private def slingOfCourageBehavior : HookBehavior :=
  { afterCombatRoomEntered := fun ctx cs =>
      if cs.roomType != .elite then []
      else match ctx.playerId.bind cs.findPlayer with
      | none => []
      | some p =>
          [.applyPowerById p.creatureId (ModelId.mkPower "STRENGTH_POWER") 2 .buff true (some p.creatureId)] }

private def stoneCrackerBehavior : HookBehavior :=
  { afterCombatRoomEntered := fun ctx _ =>
      ctx.playerId.elim [] fun pid => [.upgradeRandomDrawCards pid 2] }

private def ghostSeedAffects (c : CardInstance) : Bool :=
  c.rarity == .basic && (c.hasTag .strike || c.hasTag .defend) && !c.hasKeyword .ethereal

private def ghostSeedBehavior : HookBehavior :=
  { afterCombatRoomEntered := fun ctx cs =>
      match ctx.playerId.bind cs.findPlayer with
      | none => []
      | some p =>
          match p.combatState with
          | none => []
          | some pcs =>
              pcs.piles.allCards.filterMap fun c =>
                if ghostSeedAffects c then some (.addCardKeyword p.playerId c.instanceId .ethereal)
                else none
    afterCardEnteredCombat := fun ctx _ card _ =>
      if ctx.playerId == some card.ownerId && ghostSeedAffects card then
        [.addCardKeyword card.ownerId card.instanceId .ethereal]
      else [] }

private def pantographBehavior : HookBehavior :=
  { beforeCombatStart := fun ctx cs =>
      if cs.roomType != .boss then []
      else match ctx.ownerId with
      | none => []
      | some cid =>
          if (cs.findCreature cid).any Creature.isAlive then [.heal cid (Dec.ofNat 25)] else [] }

private def venerableTeaSetBehavior (energy : Nat) : HookBehavior :=
  { afterEnergyReset := fun ctx player =>
      if ctx.playerId == some player.playerId &&
          ctx.internalData.getBoolD InternalKey.venerableTeaSetArmed false then
        [ .gainEnergy player.playerId energy
        , .updateRelicData player.playerId ctx.ref.modelId [(InternalKey.venerableTeaSetArmed, none)] ]
      else [] }

private def gamblingChipBehavior : HookBehavior :=
  { afterPlayerTurnStartChoice := fun ctx _ player =>
      if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber ≤ 1) then
        [.discardAndDrawAny player.playerId]
      else [] }

def giryaBehavior : HookBehavior :=
  { afterCombatRoomEntered := fun ctx cs =>
      let stored := ctx.internalData.getNatD InternalKey.giryaLifts 0
      let lifts := if stored > 0 then stored else if ctx.amount > 0 then ctx.amount.toNat else 0
      if lifts == 0 then []
      else match ctx.playerId.bind cs.findPlayer with
        | none => []
        | some p =>
            [.applyPowerById p.creatureId (ModelId.mkPower "STRENGTH_POWER") (Int.ofNat lifts) .buff true (some p.creatureId)] }

def openingRelicEntries : List (String × (CombatState → HookBehavior)) :=
  [ ("VAJRA", fun _ => combatRoomPowerRelic (ModelId.mkPower "STRENGTH_POWER") true)
  , ("ODDLY_SMOOTH_STONE", fun _ => combatRoomPowerRelic (ModelId.mkPower "DEXTERITY_POWER") true)
  , ("BRONZE_SCALES", fun _ => combatRoomPowerRelic (ModelId.mkPower "THORNS_POWER") (amount := 3))
  , ("DATA_DISK", fun _ => combatRoomPowerRelic (ModelId.mkPower "FOCUS_POWER") true)
  , ("RINGING_TRIANGLE", fun _ => combatRoomPowerRelic (ModelId.mkPower "RETAIN_HAND_POWER"))
  , ("ANCHOR", fun _ => openingBlockRelic 10)
  , ("FAKE_ANCHOR", fun _ => openingBlockRelic 4)
  , ("BLOOD_VIAL", fun _ => openingTurnHeal 2)
  , ("FAKE_BLOOD_VIAL", fun _ => openingTurnHeal 1)
  , ("BATH_TOWEL", fun _ => openingTurnHeal 8)
  , ("NINJA_SCROLL", fun _ => openingHandGeneration (.generateBatch [("SHIV", 3)] (requireOngoing := true)) true)
  , ("FUNERARY_MASK", fun _ => openingHandGeneration (.generate "SOUL" 3 .draw .random))
  , ("BLESSED_ANTLER", fun _ => blessedAntlerBehavior)
  , ("RADIANT_PEARL", fun _ => openingHandGeneration (.generateBatch [("LUMINESCE", 1)]))
  , ("BIZARRE_LAMP", fun _ => openingHandGeneration (.generateBatch [("JOY", 1), ("SADNESS", 1)]) true)
  , ("BURNING_BLOOD", fun _ => healOnVictory 6)
  , ("BLACK_BLOOD", fun _ => healOnVictory 12)
  , ("MEAT_ON_THE_BONE", fun _ => meatOnTheBoneBehavior)
  , ("HORN_CLEAT", fun _ => turnBlockRelic 2 14)
  , ("CAPTAINS_WHEEL", fun _ => turnBlockRelic 3 18)
  , ("BAG_OF_MARBLES", fun _ => openingEnemyDebuffRelic (ModelId.mkPower "VULNERABLE_POWER") 1)
  , ("RED_MASK", fun _ => openingEnemyDebuffRelic (ModelId.mkPower "WEAK_POWER") 1)
  , ("TWISTED_FUNNEL", fun _ => openingEnemyDebuffRelic (ModelId.mkPower "POISON_POWER") 4)
  , ("DIAMOND_DIADEM", fun _ => ownerSideStartRelic (fun p =>
      [.gainBlock p.creatureId (Dec.ofNat 20) BlockProps.nonCardUnpowered,
        .applyPowerById p.creatureId (ModelId.mkPower "BLUR_POWER") 1 .buff false (some p.creatureId)]) true)
  , ("AKABEKO", fun _ => ownerSideStartRelic (fun p =>
      [.applyPowerById p.creatureId (ModelId.mkPower "VIGOR_POWER") 8 .buff false (some p.creatureId)]) true)
  , ("SAI", fun _ => ownerSideStartRelic (fun p =>
      [.gainBlock p.creatureId (Dec.ofNat 7) BlockProps.nonCardUnpowered]))
  , ("LANTERN", fun _ => openingRelicEffect (fun pid => .gainEnergy pid 1))
  , ("RUNIC_CAPACITOR", fun _ => openingRelicEffect (fun pid => .addOrbSlots pid 3))
  , ("CRACKED_CORE", fun _ => crackedCoreBehavior)
  , ("DIVINE_RIGHT", fun _ => divineRightBehavior)
  , ("SONG_BOW", fun _ => songBowBehavior)
  , ("INFUSED_CORE", fun _ => infusedCoreBehavior)
  , ("BOUND_PHYLACTERY", fun _ => boundPhylacteryBehavior)
  , ("PHYLACTERY_UNBOUND", fun _ => phylacteryUnboundBehavior)
  , ("POWER_CELL", fun _ => powerCellBehavior)
  , ("SYMBIOTIC_VIRUS", fun _ => symbioticVirusBehavior)
  , ("EXERCISE_MAT", fun _ => exerciseMatBehavior)
  , ("FENCING_MANUAL", fun _ => HookBehavior.neutral) -- AfterSideTurnStart Forge 10 in Mechanics/Regent.lean:forgeAfterSideTurnStart
  , ("FESTIVE_POPPER", fun _ => festivePopperBehavior)
  , ("MERCURY_HOURGLASS", fun _ => mercuryHourglassBehavior)
  , ("CANDELABRA", fun _ => turnEnergyRelic 2 2)
  , ("CHANDELIER", fun _ => turnEnergyRelic 3 3)
  , ("VERY_HOT_COCOA", fun _ => openingRelicEffect (fun pid => .gainEnergy pid 4))
  , ("BREAD", fun _ => breadBehavior)
  , ("BELLOWS", fun _ => bellowsBehavior)
  , ("PETRIFIED_TOAD", fun _ => petrifiedToadBehavior)
  , ("SPARKLING_ROUGE", fun _ => sparklingRougeBehavior)
  , ("GORGET", fun _ => gorgetBehavior)
  , ("SLING_OF_COURAGE", fun _ => slingOfCourageBehavior)
  , ("STONE_CRACKER", fun _ => stoneCrackerBehavior)
  , ("GHOST_SEED", fun _ => ghostSeedBehavior)
  , ("PANTOGRAPH", fun _ => pantographBehavior)
  , ("VENERABLE_TEA_SET", fun _ => venerableTeaSetBehavior 2)
  , ("FAKE_VENERABLE_TEA_SET", fun _ => venerableTeaSetBehavior 1)
  , ("GAMBLING_CHIP", fun _ => gamblingChipBehavior)
  , ("GIRYA", fun _ => giryaBehavior)
  , ("BOOMING_CONCH", fun cs =>
      if cs.roomType != .elite then {}
      else
        { openingRelicEffect (fun pid => .gainEnergy pid 1) with
          modifyHandDraw := fun ctx player count =>
            if ctx.playerId == some player.playerId && player.combatState.any (·.turnNumber ≤ 1)
            then count.add (Dec.ofNat 2) else count })
  ]

end Sts2Model.Content
