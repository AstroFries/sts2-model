/-
  Act 3 Glory ordinary events (9/9 = 100%).
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/{BattlewornDummy,GraveOfTheForgotten,HungryForMushrooms,Reflections,RoundTeaParty,ShrineOfTheWarlord,ThermaeNonupeipe,TinkerTime,Trial}.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/Nonupeipe.cs`
-/
import Sts2Model.Hook.RunBehavior

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

/-- `BattlewornDummy.cs:20–119`: shared combat event with 3 difficulty settings (`75 / 150 / 300` HP,
    3-turn `BATTLEWORN_DUMMY_TIME_LIMIT_POWER` escape timer, `shouldGiveRewards := false`,
    `shouldResume := true`). Defeating before time expires grants V1 uniform potion, V2 2 stable-shuffled
    random deck upgrades, or V3 event-RNG relic reward; escaping grants no reward. -/
def battlewornDummyEvent : EventSpec :=
  let mkSetting (optId encId monsterId resumePage : String) (hp : Nat) : EventOptionSpec :=
    { optionId := optId
    , enterCombat := some fun _ =>
        { encounterId := ModelId.mkEncounter encId
        , members := [{ entry := monsterId, minHp := hp, maxHp := hp }]
        , shouldGiveRewards := false
        , shouldResume := true
        , resumePage := some resumePage } }
  { id := "BATTLEWORN_DUMMY"
  , isShared := true
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ mkSetting "SETTING_1" "BATTLEWORN_DUMMY_EVENT_V1_ENCOUNTER" "BATTLE_FRIEND_V1" "V1" 75
          , mkSetting "SETTING_2" "BATTLEWORN_DUMMY_EVENT_V2_ENCOUNTER" "BATTLE_FRIEND_V2" "V2" 150
          , mkSetting "SETTING_3" "BATTLEWORN_DUMMY_EVENT_V3_ENCOUNTER" "BATTLE_FRIEND_V3" "V3" 300 ]
      | _ => []
  , onCombatResume := fun page escaped =>
      if escaped then []
      else match page with
        | "V1" => [.offerUniformPotion]
        | "V2" => [.upgradeRandomDeckCardsStable 2]
        | "V3" => [.offerEventRngRelic]
        | _ => [] }

/-- `GraveOfTheForgotten.cs:21–78`: allowed iff every player has a `SoulsPower`-enchantable card (`.exhaust`).
    `CONFRONT`: add `DECAY` + enchant 1 chosen card with `SoulsPower(1)` (removes `.exhaust`);
    `ACCEPT`: obtain `FORGOTTEN_SOUL`. -/
def graveOfTheForgottenEvent : EventSpec :=
  let hasSoulsPowerTarget (p : Player) : Bool :=
    p.deck.any (DeckEnchantment.soulsPower.canEnchant · true)
  { id := "GRAVE_OF_THE_FORGOTTEN"
  , isShared := false
  , isAllowed := fun rs _ _ _ => !rs.players.isEmpty && rs.players.all hasSoulsPowerTarget
  , options := fun page rs _ _ _ =>
      match page with
      | "INITIAL" =>
          let canConfront := match rs.players with | p :: _ => hasSoulsPowerTarget p | [] => false
          let opt0 :=
            if canConfront then
              { optionId := "CONFRONT", effects := [.addCard "DECAY", .enchantChosenCards .soulsPower 1 1] }
            else
              { optionId := "CONFRONT_LOCKED", isLocked := true }
          [ opt0
          , { optionId := "ACCEPT", effects := [.obtainRelic (ModelId.mkRelic "FORGOTTEN_SOUL")] } ]
      | _ => [] }

/-- `HungryForMushrooms.cs:9–31`:
    `BIG_MUSHROOM`: obtain `BIG_MUSHROOM`;
    `FRAGRANT_MUSHROOM`: obtain `FRAGRANT_MUSHROOM` (whose pickup deals 15 HP loss and upgrades 2 random cards). -/
def hungryForMushroomsEvent : EventSpec :=
  { id := "HUNGRY_FOR_MUSHROOMS"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "BIG_MUSHROOM", effects := [.obtainRelic (ModelId.mkRelic "BIG_MUSHROOM")] }
          , { optionId := "FRAGRANT_MUSHROOM", effects := [.obtainRelic (ModelId.mkRelic "FRAGRANT_MUSHROOM")] } ]
      | _ => [] }

/-- `Reflections.cs:17–79`:
    `TOUCH_A_MIRROR`: downgrade 2 distinct random upgraded cards, then upgrade 4 distinct random upgradable cards;
    `SHATTER`: clone every card currently in the deck in order, then add `BAD_LUCK`. -/
def reflectionsEvent : EventSpec :=
  { id := "REFLECTIONS"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "TOUCH_A_MIRROR"
            , effects := [.downgradeRandomDeckCards 2, .upgradeRandomDeckCardsDistinct 4] }
          , { optionId := "SHATTER"
            , effects := [.cloneEntireDeck, .addCard "BAD_LUCK"] } ]
      | _ => [] }

/-- `RoundTeaParty.cs:18–60`: allowed iff `CurrentHp ≥ 12`.
    `ENJOY_TEA`: obtain `ROYAL_POISON` + heal to full (`maxHp - curHp`);
    `PICK_FIGHT` → `CONTINUE_FIGHT`: take 11 unblockable unpowered damage + pull and obtain front relic. -/
def roundTeaPartyEvent : EventSpec :=
  { id := "ROUND_TEA_PARTY"
  , isShared := false
  , isAllowed := fun _ curHp _ _ => curHp ≥ 12
  , options := fun page _ curHp maxHp _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "ENJOY_TEA"
            , effects := [.obtainRelic (ModelId.mkRelic "ROYAL_POISON"), .heal (maxHp - curHp)] }
          , { optionId := "PICK_FIGHT", nextPage := fun _ => some "PICK_FIGHT" } ]
      | "PICK_FIGHT" =>
          [ { optionId := "CONTINUE_FIGHT"
            , effects := [.dealDamage 11 DamageProps.nonCardHpLoss, .pullAndObtainRelic] } ]
      | _ => [] }

/-- `ShrineOfTheWarlord.cs:15–65`: disallowed when current act's ancient is `TANX`.
    `TAKE_WEAPON`: add `MIGHTY_WEAPON`; `TAKE_SHIELD`: add `MIGHTY_SHIELD`;
    `TAKE_WINGS`: add `CLUMSY` + obtain `MIGHTY_WINGS`. -/
def shrineOfTheWarlordEvent : EventSpec :=
  { id := "SHRINE_OF_THE_WARLORD"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActAncient != some (ModelId.mkEvent "TANX")
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "TAKE_WEAPON", effects := [.addCard "MIGHTY_WEAPON"] }
          , { optionId := "TAKE_SHIELD", effects := [.addCard "MIGHTY_SHIELD"] }
          , { optionId := "TAKE_WINGS", effects := [.addCard "CLUMSY", .obtainRelic (ModelId.mkRelic "MIGHTY_WINGS")] } ]
      | _ => [] }

/-- Exact `Nonupeipe.AllPossibleOptions` excluding `LoomingFruit` (`Nonupeipe.cs:32–49`, `ThermaeNonupeipe.cs:68–70`). -/
private def thermaeDrinkRelicPool : List String :=
  [ "BLESSED_ANTLER", "BRILLIANT_SCARF", "DELICATE_FROND", "DIAMOND_DIADEM"
  , "FUR_COAT", "GLITTER", "JEWELRY_BOX", "SIGNET_RING", "BEAUTIFUL_BRACELET" ]

/-- `ThermaeNonupeipe.cs:18–118`: allowed iff `gold > 175`, `curHp ≤ 75% maxHp`, and current act ancient ≠ `NONUPEIPE`.
    `THERMAL_BATHS`: lose 88 gold + obtain `BATH_TOWEL`;
    `PRIVATE_OASIS`: lose all gold + obtain `BATH_ROBES`;
    `DRINK_WATERS`: take 31 unblockable unpowered damage + add 3× `GUILTY` + obtain rolled Nonupeipe relic. -/
def thermaeNonupeipeEvent : EventSpec :=
  { id := "THERMAE_NONUPEIPE"
  , isShared := false
  , isAllowed := fun rs curHp maxHp _ =>
      rs.gold > 175 && curHp * 100 ≤ maxHp * 75 &&
        rs.currentActAncient != some (ModelId.mkEvent "NONUPEIPE")
  , calculateVars := fun _ _ _ rng =>
      let (picked?, rng') := rng.nextItem thermaeDrinkRelicPool
      let relic := picked?.getD "BLESSED_ANTLER"
      (InternalData.empty.set "drinkRelic" (.str relic), rng')
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          let drinkRelic := (vars.getStr? "drinkRelic").getD "BLESSED_ANTLER"
          [ { optionId := "THERMAL_BATHS", effects := [.loseGold 88, .obtainRelic (ModelId.mkRelic "BATH_TOWEL")] }
          , { optionId := "PRIVATE_OASIS", effects := [.loseAllGold, .obtainRelic (ModelId.mkRelic "BATH_ROBES")] }
          , { optionId := "DRINK_WATERS"
            , effects :=
                [ .dealDamage 31 DamageProps.nonCardHpLoss
                , .addCard "GUILTY", .addCard "GUILTY", .addCard "GUILTY"
                , .obtainRelic (ModelId.mkRelic drinkRelic) ] } ]
      | _ => [] }

private def tinkerRidersFor : String → List String
  | "ATTACK" => ["SAPPING", "VIOLENCE", "CHOKING"]
  | "SKILL"  => ["ENERGIZED", "WISDOM", "CHAOS"]
  | "POWER"  => ["EXPERTISE", "CURIOUS", "IMPROVEMENT"]
  | _        => []

private def tinkerCardTypeOf : String → CardType
  | "SKILL" => .skill
  | "POWER" => .power
  | _       => .attack

/-- `TinkerTime.cs:17–205`:
    `INITIAL` → `CHOOSE_CARD_TYPE` (`TakeRandom(2)` from `[ATTACK, SKILL, POWER]`)
    → `CHOOSE_RIDER` (`TakeRandom(2)` from the chosen type's 3 riders)
    → adds configured `MAD_SCIENCE` to deck. -/
def tinkerTimeEvent : EventSpec :=
  { id := "TINKER_TIME"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "CHOOSE_CARD_TYPE"
            , postVars := fun _ _ _ v rng =>
                let (shuf, rng') := Rng.unstableShuffle ["ATTACK", "SKILL", "POWER"] rng
                let picked := shuf.take 2
                let v0 := v.set "typeCount" (.nat picked.length)
                let v1 := picked.zipIdx.foldl (fun acc (t, i) => acc.set s!"type{i}" (.str t)) v0
                (v1, rng')
            , nextPage := fun _ => some "CHOOSE_CARD_TYPE" } ]
      | "CHOOSE_CARD_TYPE" =>
          (List.range (vars.getNatD "typeCount" 0)).filterMap fun i =>
            (vars.getStr? s!"type{i}").map fun t =>
              { optionId := t
              , postVars := fun _ _ _ v rng =>
                  let (shuf, rng') := Rng.unstableShuffle (tinkerRidersFor t) rng
                  let picked := shuf.take 2
                  let v0 := (v.set "chosenType" (.str t)).set "riderCount" (.nat picked.length)
                  let v1 := picked.zipIdx.foldl (fun acc (r, j) => acc.set s!"rider{j}" (.str r)) v0
                  (v1, rng')
              , nextPage := fun _ => some "CHOOSE_RIDER" }
      | "CHOOSE_RIDER" =>
          let ct := tinkerCardTypeOf ((vars.getStr? "chosenType").getD "ATTACK")
          (List.range (vars.getNatD "riderCount" 0)).filterMap fun i =>
            (vars.getStr? s!"rider{i}").map fun r =>
              { optionId := r, effects := [.addMadScience ct r] }
      | _ => [] }

/-- `Trial.cs:26–218`:
    `INITIAL`: `ACCEPT` rolls defendant `Rng.NextInt(3)` (`0` Merchant, `1` Noble, `2` Nondescript);
    `REJECT` → `ACCEPT` or `DOUBLE_DOWN` (abandons run).
    Note: `CalculateVars` uses `Rng.Chaotic` for flavor `EntrantNumber` only and does not advance Event `Rng`. -/
def trialEvent : EventSpec :=
  let acceptOpt : EventOptionSpec :=
    { optionId := "ACCEPT"
    , postVars := fun _ _ _ v rng =>
        let (defendant, rng') := rng.nextInt 3
        (v.set "defendant" (.nat defendant), rng')
    , nextPage := fun _ => some "TRIAL" }
  { id := "TRIAL"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ acceptOpt
          , { optionId := "REJECT", nextPage := fun _ => some "REJECT" } ]
      | "REJECT" =>
          [ acceptOpt
          , { optionId := "DOUBLE_DOWN", effects := [.abandonRun] } ]
      | "TRIAL" =>
          match vars.getNatD "defendant" 0 with
          | 0 =>
              [ { optionId := "GUILTY", effects := [.addCard "REGRET", .pullAndObtainRelic, .pullAndObtainRelic] }
              , { optionId := "INNOCENT", effects := [.addCard "SHAME", .upgradeChosenCards 2] } ]
          | 1 =>
              [ { optionId := "GUILTY", effects := [.heal 10] }
              , { optionId := "INNOCENT", effects := [.addCard "REGRET", .gainGold 300] } ]
          | _ =>
              [ { optionId := "GUILTY", effects := [.addCard "DOUBT", .offerRewards [.cards false, .cards false]] }
              , { optionId := "INNOCENT", effects := [.addCard "DOUBT", .transformChosenCardsRandom 2] } ]
      | _ => [] }

def gloryEventEntries : List (String × EventSpec) :=
  [ ("BATTLEWORN_DUMMY", battlewornDummyEvent)
  , ("GRAVE_OF_THE_FORGOTTEN", graveOfTheForgottenEvent)
  , ("HUNGRY_FOR_MUSHROOMS", hungryForMushroomsEvent)
  , ("REFLECTIONS", reflectionsEvent)
  , ("ROUND_TEA_PARTY", roundTeaPartyEvent)
  , ("SHRINE_OF_THE_WARLORD", shrineOfTheWarlordEvent)
  , ("THERMAE_NONUPEIPE", thermaeNonupeipeEvent)
  , ("TINKER_TIME", tinkerTimeEvent)
  , ("TRIAL", trialEvent) ]

theorem gloryEventEntries_length : gloryEventEntries.length = 9 := rfl

theorem gloryEventEntries_nodup : (gloryEventEntries.map Prod.fst).Nodup := by
  decide

end Sts2Model.Content
