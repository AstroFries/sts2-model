/-
  Wave 5C Act 1B Underdocks ordinary & shared events (all 11 remaining Underdocks events,
  completing `12 / 12` Underdocks events together with `SUNKEN_STATUE` in `Overgrowth.lean`).
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/AbyssalBaths.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/DoorsOfLightAndDark.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/DrowningBeacon.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/EndlessConveyor.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/PunchOff.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Encounters/PunchOffEventEncounter.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/SpiralingWhirlpool.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/SunkenTreasury.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/TrashHeap.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/WaterfallOfObviousSecrets.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/WaterloggedScriptorium.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/WuppyInTrouble.cs`
-/
import Sts2Model.Hook.RunBehavior

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

private def playerHasEventPetUnderdocks (p : Player) : Bool :=
  p.relics.any (fun r => ["BYRDINE", "BYRDPIP", "PAELS_LEGION", "WUPPY"].contains r.modelId.entry) ||
  p.deck.any (·.modelId == ModelId.mkCard "BYRDONIS_EGG")

/-- `AbyssalBaths.cs:11–106`:
    `INITIAL`: `IMMERSE` (+2 MaxHp, 3 unblockable unpowered dmg, escalates next dmg to 4) | `ABSTAIN` (heal 10);
    `IMMERSE` / `LINGER`: `LINGER` (+2 MaxHp, `damage` dmg, escalates `damage += 1`, caps `lingerCount` at 9) | `EXIT_BATHS`. -/
def abyssalBathsEvent : EventSpec :=
  { id := "ABYSSAL_BATHS"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "IMMERSE"
            , effects := [.gainMaxHp 2, .dealDamage 3 DamageProps.nonCardHpLoss]
            , postVars := fun _ _ _ v r => (v.set "damage" (.nat 4), r)
            , nextPage := fun _ => some "IMMERSE" }
          , { optionId := "ABSTAIN", effects := [.heal 10] } ]
      | "IMMERSE" | "LINGER" =>
          let dmg := vars.getNatD "damage" 4
          let linger := vars.getNatD "lingerCount" 0
          [ { optionId := "LINGER"
            , effects := [.gainMaxHp 2, .dealDamage dmg DamageProps.nonCardHpLoss]
            , postVars := fun _ _ _ v r =>
                let nextLinger := min 9 (linger + 1)
                ((v.set "damage" (.nat (dmg + 1))).set "lingerCount" (.nat nextLinger), r)
            , nextPage := fun _ => some "LINGER" }
          , { optionId := "EXIT_BATHS" } ]
      | _ => [] }

/-- `DoorsOfLightAndDark.cs:10–37`: `LIGHT` upgrades 1 chosen card; `DARK` removes 1 chosen card. -/
def doorsOfLightAndDarkEvent : EventSpec :=
  { id := "DOORS_OF_LIGHT_AND_DARK"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "LIGHT", effects := [.upgradeChosenCards 1] }
          , { optionId := "DARK", effects := [.removeChosenCards 1] } ]
      | _ => [] }

/-- `DrowningBeacon.cs:14–57`:
    `BOTTLE` offers `GLOWWATER_POTION`; `CLIMB` loses `13` MaxHp then obtains `FRESNEL_LENS`. -/
def drowningBeaconEvent : EventSpec :=
  { id := "DROWNING_BEACON"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "BOTTLE", effects := [.offerSpecificPotion "GLOWWATER_POTION"] }
          , { optionId := "CLIMB"
            , effects := [.loseMaxHp 13, .obtainRelic (ModelId.mkRelic "FRESNEL_LENS")] } ]
      | _ => [] }

private def pickWeightedDish (target : Float32) : Float32 → List (String × Float32) → String
  | _, [] => "CAVIAR"
  | _, [(id, _)] => id
  | acc, (id, w) :: rest =>
      let next := acc + w
      if target < next then id else pickWeightedDish target next rest

/-- `EndlessConveyor.RollDish` (`EndlessConveyor.cs:205–257`):
    every 5th grab deterministically offers `SEAPUNK_SALAD` without consuming RNG;
    otherwise rolls a weighted dish excluding `_lastDishId` using `Rng.NextFloat()`. -/
def endlessConveyorRollDish (rs : RunState) (curHp maxHp : Nat) (vars : InternalData) (rng : Rng) :
    InternalData × Rng :=
  let numGrabs := vars.getNatD "numGrabs" 0 + 1
  let lastDish := (vars.getStr? "lastDish").getD ""
  if numGrabs % 5 == 0 then
    let v' := ((vars.set "numGrabs" (.nat numGrabs)).set "lastDish" (.str "SEAPUNK_SALAD")).set "dish" (.str "SEAPUNK_SALAD")
    (v', rng)
  else
    let base : List (String × Float32) :=
      [ ("CAVIAR", (6.0 : Float32))
      , ("SPICY_SNAPPY", (3.0 : Float32))
      , ("JELLY_LIVER", (3.0 : Float32))
      , ("FRIED_EEL", (3.0 : Float32)) ] ++
      (if rs.players.any (fun p => p.potions.contains none) then [("SUSPICIOUS_CONDIMENT", (3.0 : Float32))] else []) ++
      (if curHp != maxHp then [("CLAM_ROLL", (6.0 : Float32))] else []) ++
      (if numGrabs > 1 then [("GOLDEN_FYSH", (1.0 : Float32))] else [])
    let eligible := base.filter (·.1 != lastDish)
    let total : Float32 := eligible.foldl (fun acc (_, w) => acc + w) (0.0 : Float32)
    let (sample, rng') := rng.nextFloat32
    let picked := pickWeightedDish (sample * total) (0.0 : Float32) eligible
    let v' := ((vars.set "numGrabs" (.nat numGrabs)).set "lastDish" (.str picked)).set "dish" (.str picked)
    (v', rng')

private def endlessConveyorDishEffects : String → List EventEffect
  | "CAVIAR" => [.loseGold 40, .gainMaxHp 4]
  | "SPICY_SNAPPY" => [.loseGold 40, .upgradeRandomDeckCard false]
  | "JELLY_LIVER" => [.loseGold 40, .transformChosenCardsRandom 1]
  | "FRIED_EEL" => [.loseGold 40, .addGeneratedRewardCard .colorlessDefaultOdds]
  | "SUSPICIOUS_CONDIMENT" => [.loseGold 40, .offerUniformPotion]
  | "CLAM_ROLL" => [.loseGold 40, .heal 10]
  | "GOLDEN_FYSH" => [.gainGold 75]
  | "SEAPUNK_SALAD" => [.loseGold 40, .addCard "FEEDING_FRENZY"]
  | _ => [.loseGold 40]

/-- `EndlessConveyor.cs:25–279`: allowed iff `gold ≥ 120`.
    Repeatable belt grabbing `40` gold dishes (`GOLDEN_FYSH` costs 0 gold once unlocked by `gold ≥ 40`;
    every 5th grab is deterministic `SEAPUNK_SALAD` granting `FEEDING_FRENZY`), or `OBSERVE_CHEF`
    (upgrade 1 random card via Event `Rng`) / `LEAVE`. -/
def endlessConveyorEvent : EventSpec :=
  { id := "ENDLESS_CONVEYOR"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.gold ≥ 120
  , calculateVars := fun rs curHp maxHp rng => endlessConveyorRollDish rs curHp maxHp InternalData.empty rng
  , options := fun page rs _ _ vars =>
      let dish := (vars.getStr? "dish").getD "CAVIAR"
      let grabOpt :=
        if rs.gold ≥ 40 then
          { optionId := dish
          , effects := endlessConveyorDishEffects dish
          , postVars := endlessConveyorRollDish
          , nextPage := fun _ => some "GRAB_SOMETHING_OFF_THE_BELT" }
        else
          { optionId := "LOCKED", isLocked := true }
      match page with
      | "INITIAL" =>
          [ grabOpt
          , { optionId := "OBSERVE_CHEF", effects := [.upgradeRandomDeckCard false] } ]
      | "GRAB_SOMETHING_OFF_THE_BELT" =>
          [ grabOpt
          , { optionId := "LEAVE" } ]
      | _ => [] }

/-- `PunchOff.cs:27–146` & `PunchOffEventEncounter.cs:7–26` (Shared combat event, floor ≥ 6):
    `CalculateVars` rolls `Gold = Rng.NextInt(91, 99)`.
    `NAB`: add `INJURY` curse and offer 1 `RelicReward`;
    `I_CAN_TAKE_THEM → FIGHT`: combat vs 2 `PUNCH_CONSTRUCT`s (first starts with `FAST_PUNCH_MOVE`,
    each reduces starting HP by `encRng.NextInt(2, 10)`) with extra `[RelicReward, PotionReward]`
    and `shouldResumeAfterCombat := false`. -/
def punchOffEvent : EventSpec :=
  { id := "PUNCH_OFF"
  , isShared := true
  , isAllowed := fun rs _ _ _ => rs.totalFloors ≥ 6
  , calculateVars := fun _ _ _ rng =>
      let (g, rng') := rng.nextIntRange 91 99
      (InternalData.empty.set "gold" (.nat g.toNat), rng')
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "NAB", effects := [.addCard "INJURY", .offerRewards [.relic]] }
          , { optionId := "I_CAN_TAKE_THEM", nextPage := fun _ => some "I_CAN_TAKE_THEM" } ]
      | "I_CAN_TAKE_THEM" =>
          [ { optionId := "FIGHT"
            , enterCombat := some fun rs =>
                let hp := if rs.ascensionLevel ≥ 8 then 60 else 55
                let encRng := Rng.forEncounter rs.rngSet.seed rs.totalFloors "PUNCH_OFF_EVENT_ENCOUNTER"
                let (red1, r1) := encRng.nextIntRange 2 10
                let (red2, _) := r1.nextIntRange 2 10
                { encounterId := ModelId.mkEncounter "PUNCH_OFF_EVENT_ENCOUNTER"
                , members :=
                    [ { entry := "PUNCH_CONSTRUCT", minHp := hp, maxHp := hp, startingHpReduction := red1.toNat }
                    , { entry := "PUNCH_CONSTRUCT", minHp := hp, maxHp := hp, startingHpReduction := red2.toNat } ]
                , openingMove := fun i => if i == 0 then some "FAST_PUNCH_MOVE" else none
                , extraRunRewards := [.relic, .potion]
                , shouldResume := false } } ]
      | _ => [] }

/-- `SpiralingWhirlpool.cs:18–61`: allowed iff every player has a `Spiral`-enchantable deck card.
    `OBSERVE`: enchant 1 chosen basic Strike/Defend with `Spiral(1)`; `DRINK`: heal `(int)(MaxHp * 0.33)`. -/
def spiralingWhirlpoolEvent : EventSpec :=
  { id := "SPIRALING_WHIRLPOOL"
  , isShared := false
  , isAllowed := fun rs _ _ _ =>
      !rs.players.isEmpty && rs.players.all fun p =>
        p.deck.any (DeckEnchantment.spiral.canEnchant · true)
  , calculateVars := fun _ _ maxHp rng =>
      (InternalData.empty.set "heal" (.nat (maxHp * 33 / 100)), rng)
  , options := fun page _ _ maxHp vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "OBSERVE", effects := [.enchantChosenCards .spiral 1 1] }
          , { optionId := "DRINK", effects := [.heal (vars.getNatD "heal" (maxHp * 33 / 100))] } ]
      | _ => [] }

/-- `SunkenTreasury.cs:12–53`:
    `CalculateVars` rolls `Small = 60 + (Rng.NextInt(16) - 8)` and `Large = 333 + (Rng.NextInt(61) - 30)`.
    `FIRST_CHEST`: gain `Small` gold; `SECOND_CHEST`: gain `Large` gold and add `GREED` curse. -/
def sunkenTreasuryEvent : EventSpec :=
  { id := "SUNKEN_TREASURY"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , calculateVars := fun _ _ _ rng =>
      let (d1, r1) := rng.nextInt 16
      let (d2, r2) := r1.nextInt 61
      let small := (60 + (Int.ofNat d1 - 8)).toNat
      let large := (333 + (Int.ofNat d2 - 30)).toNat
      ((InternalData.empty.set "smallGold" (.nat small)).set "largeGold" (.nat large), r2)
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "FIRST_CHEST", effects := [.gainGold (vars.getNatD "smallGold" 60)] }
          , { optionId := "SECOND_CHEST"
            , effects := [.gainGold (vars.getNatD "largeGold" 333), .addCard "GREED"] } ]
      | _ => [] }

/-- `TrashHeap.cs:17–77`: allowed iff `CurrentHp > 5`.
    `DIVE_IN`: take `8` unblockable unpowered damage then obtain 1 random relic from the 5-relic table via Event `Rng`;
    `GRAB`: gain `100` gold then add 1 random card from the 10-card table via Event `Rng`. -/
def trashHeapEvent : EventSpec :=
  { id := "TRASH_HEAP"
  , isShared := false
  , isAllowed := fun _ curHp _ _ => curHp > 5
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "DIVE_IN"
            , effects :=
                [ .dealDamage 8 DamageProps.nonCardHpLoss
                , .obtainRandomRelic ["DARKSTONE_PERIAPT", "DREAM_CATCHER", "HAND_DRILL", "MAW_BANK", "THE_BOOT"] ] }
          , { optionId := "GRAB"
            , effects :=
                [ .gainGold 100
                , .addRandomCard
                    [ "CALTROPS", "CLASH", "DISTRACTION", "DUAL_WIELD", "ENTRENCH"
                    , "HELLO_WORLD", "OUTMANEUVER", "REBOUND", "RIP_AND_TEAR", "STACK" ] ] } ]
      | _ => [] }

/-- `WaterfallOfObviousSecrets.cs:19–86`:
    `INITIAL`: `ENTER` → page `"ENTER"`;
    `"ENTER"`: `BE_NICE` (add `DINGY_DAGGER`), `BEAT_UP` (pull/obtain relic via Event `Rng` + 2× `GUILTY`),
    `NEGOTIATE` (if `gold ≥ 70`, else locked: spend `70` gold + add 1 uniform Rare class card without upgrade roll). -/
def waterfallOfObviousSecretsEvent : EventSpec :=
  { id := "WATERFALL_OF_OBVIOUS_SECRETS"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page rs _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "ENTER", nextPage := fun _ => some "ENTER" } ]
      | "ENTER" =>
          let negOpt :=
            if rs.gold ≥ 70 then
              { optionId := "NEGOTIATE"
              , effects := [.loseGold 70, .addGeneratedRewardCard .classRareUniformNoUpgrade] }
            else
              { optionId := "NEGOTIATE_LOCKED", isLocked := true }
          [ { optionId := "BE_NICE", effects := [.addCard "DINGY_DAGGER"] }
          , { optionId := "BEAT_UP"
            , effects := [.pullAndObtainRelic, .addCard "GUILTY", .addCard "GUILTY"] }
          , negOpt ]
      | _ => [] }

/-- `WaterloggedScriptorium.cs:21–106`: allowed iff `gold ≥ 55`.
    `BLOODY_INK`: +6 MaxHp; `TENTACLE_QUILL` (`55` gold): enchant 1 card with `Steady` (`Retain`);
    `PRICKLY_SPONGE` (`120` gold): enchant 2 cards with `Steady` (`Retain`). -/
def waterloggedScriptoriumEvent : EventSpec :=
  { id := "WATERLOGGED_SCRIPTORIUM"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.gold ≥ 55
  , options := fun page rs _ _ _ =>
      match page with
      | "INITIAL" =>
          let quillOpt :=
            if rs.gold ≥ 55 then
              { optionId := "TENTACLE_QUILL", effects := [.loseGold 55, .enchantChosenCards .steady 1 1] }
            else
              { optionId := "TENTACLE_QUILL_LOCKED", isLocked := true }
          let spongeOpt :=
            if rs.gold ≥ 120 then
              { optionId := "PRICKLY_SPONGE", effects := [.loseGold 120, .enchantChosenCards .steady 1 2] }
            else
              { optionId := "PRICKLY_SPONGE_LOCKED", isLocked := true }
          [ { optionId := "BLOODY_INK", effects := [.gainMaxHp 6] }
          , quillOpt
          , spongeOpt ]
      | _ => [] }

/-- `WuppyInTrouble.cs:22–121` (Shared event): allowed iff alive (`curHp > 0`) and no player owns an event pet.
    `CalculateVars` snapshots `HpLoss = (int)(CurrentHp * 0.05m)`.
    `HELP_IMMEDIATELY`: add `INJURY` curse + obtain `WUPPY` (`MaxHp = 60`);
    `BE_CAUTIOUS`: take `HpLoss` damage + obtain `WUPPY` (`MaxHp = 30`);
    `IGNORE`: offer 1 uniform unlocked potion via player `Rewards` RNG. -/
def wuppyInTroubleEvent : EventSpec :=
  { id := "WUPPY_IN_TROUBLE"
  , isShared := true
  , isAllowed := fun rs curHp _ _ => curHp > 0 && rs.players.all (!playerHasEventPetUnderdocks ·)
  , calculateVars := fun _ curHp _ rng =>
      (InternalData.empty.set "hpLoss" (.nat (curHp * 5 / 100)), rng)
  , options := fun page _ curHp _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "HELP_IMMEDIATELY"
            , effects := [.addCard "INJURY", .obtainRelic (ModelId.mkRelic "WUPPY")] }
          , { optionId := "BE_CAUTIOUS"
            , effects :=
                [ .dealDamage (vars.getNatD "hpLoss" (curHp * 5 / 100)) DamageProps.nonCardHpLoss
                , .obtainRelicWithData (ModelId.mkRelic "WUPPY")
                    (InternalData.empty.set InternalKey.wuppyMaxHp (.nat 30)) ] }
          , { optionId := "IGNORE", effects := [.offerUniformPotion] } ]
      | _ => [] }

def underdocksEventEntries : List (String × EventSpec) :=
  [ ("ABYSSAL_BATHS", abyssalBathsEvent)
  , ("DOORS_OF_LIGHT_AND_DARK", doorsOfLightAndDarkEvent)
  , ("DROWNING_BEACON", drowningBeaconEvent)
  , ("ENDLESS_CONVEYOR", endlessConveyorEvent)
  , ("PUNCH_OFF", punchOffEvent)
  , ("SPIRALING_WHIRLPOOL", spiralingWhirlpoolEvent)
  , ("SUNKEN_TREASURY", sunkenTreasuryEvent)
  , ("TRASH_HEAP", trashHeapEvent)
  , ("WATERFALL_OF_OBVIOUS_SECRETS", waterfallOfObviousSecretsEvent)
  , ("WATERLOGGED_SCRIPTORIUM", waterloggedScriptoriumEvent)
  , ("WUPPY_IN_TROUBLE", wuppyInTroubleEvent) ]

theorem underdocksEventEntries_length : underdocksEventEntries.length = 11 := rfl

theorem underdocksEventEntries_nodup : (underdocksEventEntries.map Prod.fst).Nodup := by
  decide

end Sts2Model.Content
