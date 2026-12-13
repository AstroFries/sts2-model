/-
  Wave 5A quest events (`ByrdonisNest`, `TheLanternKey`, `WarHistorianRepy`, `TheLegendsWereTrue`)
  and `vanillaEventRegistry`.
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/ByrdonisNest.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/TheLanternKey.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/WarHistorianRepy.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/TheLegendsWereTrue.cs`
-/
import Sts2Model.Hook.RunBehavior

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

private def playerHasEventPet (p : Player) : Bool :=
  p.relics.any (fun r => ["BYRDINE", "BYRDPIP", "PAELS_LEGION", "WUPPY"].contains r.modelId.entry) ||
  p.deck.any (·.modelId == ModelId.mkCard "BYRDONIS_EGG")

/-- `ByrdonisNest.cs:15–51` (Act 1 Overgrowth): allowed iff no player owns an event pet.
    Option 0 (`EAT`): `+7 MaxHp`; Option 1 (`TAKE`): add `BYRDONIS_EGG` to deck. -/
def byrdonisNestEvent : EventSpec :=
  { id := "BYRDONIS_NEST"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.players.all (!playerHasEventPet ·)
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "EAT", effects := [.gainMaxHp 7] }
          , { optionId := "TAKE", effects := [.addCard "BYRDONIS_EGG"] } ]
      | _ => [] }

/-- `TheLanternKey.cs:14–57` (Act 2 Hive shared combat event):
    Option 0 (`RETURN_THE_KEY`): `+100 Gold`;
    Option 1 (`KEEP_THE_KEY`) → Page `"KEEP_THE_KEY"` Option 0 (`FIGHT`): combat vs
    `MysteriousKnightEventEncounter` (`MYSTERIOUS_KNIGHT`, HP 101 / A8 108) with extra
    `SpecialCardReward(LANTERN_KEY)` and `shouldResumeAfterCombat := false`. -/
def theLanternKeyEvent : EventSpec :=
  { id := "THE_LANTERN_KEY"
  , isShared := true
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "RETURN_THE_KEY", effects := [.gainGold 100] }
          , { optionId := "KEEP_THE_KEY", nextPage := fun _ => some "KEEP_THE_KEY" } ]
      | "KEEP_THE_KEY" =>
          [ { optionId := "FIGHT"
            , enterCombat := some fun rs =>
                let hp := if rs.ascensionLevel ≥ 8 then 108 else 101
                { encounterId := ModelId.mkEncounter "MYSTERIOUS_KNIGHT_EVENT_ENCOUNTER"
                , members := [{ entry := "MYSTERIOUS_KNIGHT", minHp := hp, maxHp := hp }]
                , extraSpecialCards := ["LANTERN_KEY"]
                , shouldResume := false } } ]
      | _ => [] }

/-- `WarHistorianRepy.cs:14–133` (Shared event, `IsAllowed = false`; reached only via
    `LanternKey.ModifyNextEvent` in Act 3):
    Solo initial choice removes only the first `LANTERN_KEY` and offers the opposite choice on
    a second page if another `LANTERN_KEY` remains; multiplayer removes all keys immediately. -/
def warHistorianRepyEvent : EventSpec :=
  let lanternKeyId := ModelId.mkCard "LANTERN_KEY"
  let shouldGetSecondReward (rs : RunState) : Bool :=
    rs.players.length ≤ 1 && rs.players.any fun p => p.deck.any (·.modelId == lanternKeyId)
  let chestRewards : List RunRewardSpec := [.potion, .potion, .relic, .relic]
  { id := "WAR_HISTORIAN_REPY"
  , isShared := true
  , isAllowed := fun _ _ _ _ => false
  , options := fun page rs _ _ _ =>
      let firstOnly := rs.players.length ≤ 1
      match page with
      | "INITIAL" =>
          [ { optionId := "UNLOCK_CAGE"
            , effects :=
                [ .completeAndRemoveDeckCards lanternKeyId firstOnly
                , .setExtraFlag "freedRepy"
                , .obtainRelic (ModelId.mkRelic "HISTORY_COURSE") ]
            , nextPage := fun rs' => if shouldGetSecondReward rs' then some "SECOND_CHEST" else none }
          , { optionId := "UNLOCK_CHEST"
            , effects :=
                [ .completeAndRemoveDeckCards lanternKeyId firstOnly
                , .offerRewards chestRewards ]
            , nextPage := fun rs' => if shouldGetSecondReward rs' then some "SECOND_CAGE" else none } ]
      | "SECOND_CHEST" =>
          [ { optionId := "UNLOCK_CHEST"
            , effects :=
                [ .completeAndRemoveDeckCards lanternKeyId false
                , .offerRewards chestRewards ] } ]
      | "SECOND_CAGE" =>
          [ { optionId := "UNLOCK_CAGE"
            , effects :=
                [ .completeAndRemoveDeckCards lanternKeyId false
                , .setExtraFlag "freedRepy"
                , .obtainRelic (ModelId.mkRelic "HISTORY_COURSE") ] } ]
      | _ => [] }

/-- `TheLegendsWereTrue.cs:19–63` (Shared event, Act 1 only, non-empty deck, HP ≥ 10):
    Option 0 (`NAB_THE_MAP`): add `SPOILS_MAP` to deck;
    Option 1 (`SLOWLY_FIND_AN_EXIT`): take `8` unblockable unpowered damage and receive a
    uniformly rolled `PotionReward` from unlocked character + shared potions (`Rewards` RNG). -/
def theLegendsWereTrueEvent : EventSpec :=
  { id := "THE_LEGENDS_WERE_TRUE"
  , isShared := false
  , isAllowed := fun rs curHp _ _ =>
      rs.currentActIndex == 0 && !rs.players.isEmpty &&
        rs.players.all (fun p => !p.deck.isEmpty) && curHp ≥ 10
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "NAB_THE_MAP", effects := [.addCard "SPOILS_MAP"] }
          , { optionId := "SLOWLY_FIND_AN_EXIT"
            , effects := [.dealDamage 8 DamageProps.nonCardHpLoss, .offerUniformPotion] } ]
      | _ => [] }

def questEventEntries : List (String × EventSpec) :=
  [ ("BYRDONIS_NEST", byrdonisNestEvent)
  , ("THE_LANTERN_KEY", theLanternKeyEvent)
  , ("THE_LEGENDS_WERE_TRUE", theLegendsWereTrueEvent)
  , ("WAR_HISTORIAN_REPY", warHistorianRepyEvent) ]

def vanillaEventRegistry : EventRegistry :=
  fun id => questEventEntries.lookup id

theorem questEventEntries_length : questEventEntries.length = 4 := rfl

theorem questEventEntries_nodup : (questEventEntries.map Prod.fst).Nodup := by
  decide

end Sts2Model.Content
