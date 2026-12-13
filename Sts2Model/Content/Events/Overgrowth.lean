/-
  Wave 5B Act 1 Overgrowth ordinary & shared events (all 12 remaining Overgrowth events,
  completing `13 / 13` Overgrowth events together with `BYRDONIS_NEST` in `Quests.lean`).
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/AromaOfChaos.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/DenseVegetation.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Encounters/DenseVegetationEventEncounter.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/JungleMazeAdventure.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/LuminousChoir.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/MorphicGrove.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/SapphireSeed.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/SunkenStatue.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/TabletOfTruth.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/UnrestSite.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/Wellspring.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/WhisperingHollow.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/WoodCarvings.cs`
-/
import Sts2Model.Hook.RunBehavior

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

/-- `AromaOfChaos.cs:15–49`: transform 1 chosen card via Event `Rng`, or upgrade 1 chosen card. -/
def aromaOfChaosEvent : EventSpec :=
  { id := "AROMA_OF_CHAOS"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "LET_GO", effects := [.transformChosenCardsRandom 1] }
          , { optionId := "MAINTAIN_CONTROL", effects := [.upgradeChosenCards 1] } ]
      | _ => [] }

/-- `DenseVegetation.cs:24–107` & `DenseVegetationEventEncounter.cs:7–30` (Shared combat event):
    `CalculateVars` rolls `Gold = Rng.NextInt(61, 100)`.
    `TRUDGE_ON`: take `8` unblockable unpowered damage then gain rolled gold;
    `REST`: `MimicRestSiteHeal` (including rest-site relics/rewards) → page `"REST"` `FIGHT` vs
    4 `WRIGGLER`s in slots `wriggler1..wriggler4` (`StartStunned = false`, HP `17..21` / A8 `18..22`). -/
def denseVegetationEvent : EventSpec :=
  { id := "DENSE_VEGETATION"
  , isShared := true
  , isAllowed := fun rs curHp _ _ => rs.players.length == 1 || curHp > 8
  , calculateVars := fun _ _ _ rng =>
      let (g, rng') := rng.nextIntRange 61 100
      (InternalData.empty.set "gold" (.nat g.toNat), rng')
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "TRUDGE_ON"
            , effects := [.dealDamage 8 DamageProps.nonCardHpLoss, .gainGold (vars.getNatD "gold" 61)] }
          , { optionId := "REST"
            , effects := [.mimicRestSiteHeal]
            , nextPage := fun _ => some "REST" } ]
      | "REST" =>
          [ { optionId := "FIGHT"
            , enterCombat := some fun rs =>
                let minHp := if rs.ascensionLevel ≥ 8 then 18 else 17
                let maxHp := if rs.ascensionLevel ≥ 8 then 22 else 21
                { encounterId := ModelId.mkEncounter "DENSE_VEGETATION_EVENT_ENCOUNTER"
                , members := List.replicate 4 { entry := "WRIGGLER", minHp, maxHp }
                , slotName := fun i => s!"wriggler{i + 1}"
                , shouldResume := false } } ]
      | _ => [] }

/-- `JungleMazeAdventure.cs:21–114` (Shared event):
    `CalculateVars` rolls `SoloGold = 150 + Rng.NextFloat(-15, 15)` and
    `JoinForcesGold = 50 + Rng.NextFloat(-15, 15)`.
    `SOLO_QUEST`: take `18` unblockable unpowered damage then gain `SoloGold`;
    `JOIN_FORCES`: gain `JoinForcesGold`. -/
def jungleMazeAdventureEvent : EventSpec :=
  { id := "JUNGLE_MAZE_ADVENTURE"
  , isShared := true
  , isAllowed := fun rs curHp _ _ => rs.players.length == 1 || curHp > 18
  , calculateVars := fun _ _ _ rng =>
      let (f1, r1) := rng.nextFloatRange (-15.0) 15.0
      let (f2, r2) := r1.nextFloatRange (-15.0) 15.0
      let solo := (Dec.ofNat 150).add (Dec.ofFloat32 f1)
      let join := (Dec.ofNat 50).add (Dec.ofFloat32 f2)
      let vars := (InternalData.empty.set "soloGold" (.dec solo)).set "joinGold" (.dec join)
      (vars, r2)
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "SOLO_QUEST"
            , effects :=
                [ .dealDamage 18 DamageProps.nonCardHpLoss
                , .gainGoldDec ((vars.getDec? "soloGold").getD (Dec.ofNat 150)) ] }
          , { optionId := "JOIN_FORCES"
            , effects := [.gainGoldDec ((vars.getDec? "joinGold").getD (Dec.ofNat 50))] } ]
      | _ => [] }

/-- `LuminousChoir.cs:19–68`: allowed iff `gold ≥ 149` and `HasAvailableRelics`.
    `CalculateVars` subtracts `Rng.NextInt(0, 50)` from `149`.
    `REACH_INTO_THE_FLESH`: remove 2 chosen cards and add `SPORE_MIND` curse;
    `OFFER_TRIBUTE` (locked if `gold < rolledGold`): spend rolled gold and pull/obtain a relic via Event `Rng`. -/
def luminousChoirEvent : EventSpec :=
  { id := "LUMINOUS_CHOIR"
  , isShared := false
  , isAllowed := fun rs _ _ hasRelics => rs.gold ≥ 149 && hasRelics
  , calculateVars := fun _ _ _ rng =>
      let (delta, rng') := rng.nextInt 50
      (InternalData.empty.set "gold" (.nat (149 - delta)), rng')
  , options := fun page rs _ _ vars =>
      match page with
      | "INITIAL" =>
          let cost := vars.getNatD "gold" 149
          let tributeOpt :=
            if rs.gold ≥ cost then
              { optionId := "OFFER_TRIBUTE", effects := [.loseGold cost, .pullAndObtainRelic] }
            else
              { optionId := "OFFER_TRIBUTE_LOCKED", isLocked := true }
          [ { optionId := "REACH_INTO_THE_FLESH", effects := [.removeChosenCards 2, .addCard "SPORE_MIND"] }
          , tributeOpt ]
      | _ => [] }

/-- `MorphicGrove.cs:16–54` (Shared event): allowed iff `gold ≥ 100` and ≥ 2 transformable deck cards.
    `GROUP`: lose all gold and transform 2 chosen cards via Event `Rng`;
    `LONER`: gain `5` MaxHp. -/
def morphicGroveEvent : EventSpec :=
  { id := "MORPHIC_GROVE"
  , isShared := true
  , isAllowed := fun rs _ _ _ =>
      rs.gold ≥ 100 && !rs.players.isEmpty &&
        rs.players.all fun p => p.deck.countP (·.isRemovable) ≥ 2
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "GROUP", effects := [.loseAllGold, .transformChosenCardsRandom 2] }
          , { optionId := "LONER", effects := [.gainMaxHp 5] } ]
      | _ => [] }

/-- `SapphireSeed.cs:17–63`:
    `EAT`: heal `9` HP then upgrade 1 chosen card;
    `PLANT`: enchant 1 chosen card with `Sown` (`1`). -/
def sapphireSeedEvent : EventSpec :=
  { id := "SAPPHIRE_SEED"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "EAT", effects := [.heal 9, .upgradeChosenCards 1] }
          , { optionId := "PLANT", effects := [.enchantChosenCards .sown 1 1] } ]
      | _ => [] }

/-- `SunkenStatue.cs:13–54`: `CalculateVars` rolls `Gold = 111 + Rng.NextInt(-10, 11)`.
    `GRAB_SWORD`: obtain `SWORD_OF_STONE`;
    `DIVE_INTO_WATER`: gain rolled gold then take `7` unblockable unpowered damage. -/
def sunkenStatueEvent : EventSpec :=
  { id := "SUNKEN_STATUE"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , calculateVars := fun _ _ _ rng =>
      let (delta, rng') := rng.nextIntRange (-10) 11
      (InternalData.empty.set "gold" (.nat (111 + delta).toNat), rng')
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "GRAB_SWORD", effects := [.obtainRelic (ModelId.mkRelic "SWORD_OF_STONE")] }
          , { optionId := "DIVE_INTO_WATER"
            , effects := [.gainGold (vars.getNatD "gold" 111), .dealDamage 7 DamageProps.nonCardHpLoss] } ]
      | _ => [] }

/-- `TabletOfTruth.cs:16–126`:
    `SMASH`: heal `20` HP and finish;
    `DECIPHER` (5 escalating steps: MaxHp cost `3, 6, 12, 24, MaxHp - 1`):
    if `cost ≥ MaxHp`, lose `MaxHp - 1` and `Kill` without upgrading;
    otherwise lose `cost` MaxHp and upgrade 1 random upgradable card via Event `Rng` (steps 1–4)
    or ALL upgradable cards in the deck (step 5, finishing the event). -/
def tabletOfTruthEvent : EventSpec :=
  { id := "TABLET_OF_TRUTH"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ maxHp _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "DECIPHER_1"
            , effects := [.loseMaxHpOrKill 3, .upgradeRandomDeckCard false]
            , nextPage := fun _ => some "DECIPHER_1" }
          , { optionId := "SMASH", effects := [.heal 20] } ]
      | "DECIPHER_1" =>
          [ { optionId := "DECIPHER"
            , effects := [.loseMaxHpOrKill 6, .upgradeRandomDeckCard false]
            , nextPage := fun _ => some "DECIPHER_2" }
          , { optionId := "GIVE_UP" } ]
      | "DECIPHER_2" =>
          [ { optionId := "DECIPHER"
            , effects := [.loseMaxHpOrKill 12, .upgradeRandomDeckCard false]
            , nextPage := fun _ => some "DECIPHER_3" }
          , { optionId := "GIVE_UP" } ]
      | "DECIPHER_3" =>
          [ { optionId := "DECIPHER"
            , effects := [.loseMaxHpOrKill 24, .upgradeRandomDeckCard false]
            , nextPage := fun _ => some "DECIPHER_4" }
          , { optionId := "GIVE_UP" } ]
      | "DECIPHER_4" =>
          [ { optionId := "DECIPHER"
            , effects := [.loseMaxHpOrKill (maxHp - 1), .upgradeRandomDeckCard true] }
          , { optionId := "GIVE_UP" } ]
      | _ => [] }

/-- `UnrestSite.cs:16–59`: allowed iff `CurrentHp ≤ MaxHp * 0.70` (`10 * curHp ≤ 7 * maxHp`).
    `CalculateVars` snapshots `Heal = MaxHp - CurrentHp`.
    `REST`: heal to full and add `POOR_SLEEP` curse;
    `KILL`: lose `8` MaxHp then pull/obtain a relic via Event `Rng`. -/
def unrestSiteEvent : EventSpec :=
  { id := "UNREST_SITE"
  , isShared := false
  , isAllowed := fun _ curHp maxHp _ => 10 * curHp ≤ 7 * maxHp
  , calculateVars := fun _ curHp maxHp rng =>
      (InternalData.empty.set "heal" (.nat (maxHp - curHp)), rng)
  , options := fun page _ curHp maxHp vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "REST"
            , effects := [.heal (vars.getNatD "heal" (maxHp - curHp)), .addCard "POOR_SLEEP"] }
          , { optionId := "KILL", effects := [.loseMaxHp 8, .pullAndObtainRelic] } ]
      | _ => [] }

/-- `Wellspring.cs:15–56`:
    `BOTTLE`: offer 1 uniform unlocked potion via player `Rewards` RNG;
    `BATHE`: remove 1 chosen removable card and add `GUILTY` curse. -/
def wellspringEvent : EventSpec :=
  { id := "WELLSPRING"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "BOTTLE", effects := [.offerUniformPotion] }
          , { optionId := "BATHE", effects := [.removeChosenCards 1, .addCard "GUILTY"] } ]
      | _ => [] }

/-- `WhisperingHollow.cs:19–71`: allowed iff `gold ≥ 44`.
    `CalculateVars` rolls `Gold = 35 + Rng.NextInt(-9, 10)`.
    `GOLD`: spend rolled gold and offer 2 `PotionReward`s;
    `HUG`: transform 1 chosen card via Event `Rng` then take `9` unblockable unpowered damage. -/
def whisperingHollowEvent : EventSpec :=
  { id := "WHISPERING_HOLLOW"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.gold ≥ 44
  , calculateVars := fun _ _ _ rng =>
      let (delta, rng') := rng.nextIntRange (-9) 10
      (InternalData.empty.set "gold" (.nat (35 + delta).toNat), rng')
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "GOLD"
            , effects := [.loseGold (vars.getNatD "gold" 35), .offerRewards [.potion, .potion]] }
          , { optionId := "HUG"
            , effects := [.transformChosenCardsRandom 1, .dealDamage 9 DamageProps.nonCardHpLoss] } ]
      | _ => [] }

/-- `WoodCarvings.cs:21–87`: allowed iff every player has a removable `Basic` card in deck.
    `BIRD`: transform 1 chosen Basic card into fresh `PECK`;
    `SNAKE` (locked if no deck card accepts `Slither`): enchant 1 chosen card with `Slither` (`1`);
    `TORUS`: transform 1 chosen Basic card into fresh `TORIC_TOUGHNESS`. -/
def woodCarvingsEvent : EventSpec :=
  { id := "WOOD_CARVINGS"
  , isShared := false
  , isAllowed := fun rs _ _ _ =>
      !rs.players.isEmpty && rs.players.all fun p =>
        p.deck.any fun c => c.rarity == .basic && c.isRemovable
  , options := fun page rs _ _ _ =>
      match page with
      | "INITIAL" =>
          let canSlither := rs.players.any fun p =>
            p.deck.any (DeckEnchantment.slither.canEnchant · true)
          let snakeOpt :=
            if canSlither then
              { optionId := "SNAKE", effects := [.enchantChosenCards .slither 1 1] }
            else
              { optionId := "SNAKE_LOCKED", isLocked := true }
          [ { optionId := "BIRD", effects := [.transformChosenBasicTo "PECK"] }
          , snakeOpt
          , { optionId := "TORUS", effects := [.transformChosenBasicTo "TORIC_TOUGHNESS"] } ]
      | _ => [] }

def overgrowthEventEntries : List (String × EventSpec) :=
  [ ("AROMA_OF_CHAOS", aromaOfChaosEvent)
  , ("DENSE_VEGETATION", denseVegetationEvent)
  , ("JUNGLE_MAZE_ADVENTURE", jungleMazeAdventureEvent)
  , ("LUMINOUS_CHOIR", luminousChoirEvent)
  , ("MORPHIC_GROVE", morphicGroveEvent)
  , ("SAPPHIRE_SEED", sapphireSeedEvent)
  , ("SUNKEN_STATUE", sunkenStatueEvent)
  , ("TABLET_OF_TRUTH", tabletOfTruthEvent)
  , ("UNREST_SITE", unrestSiteEvent)
  , ("WELLSPRING", wellspringEvent)
  , ("WHISPERING_HOLLOW", whisperingHollowEvent)
  , ("WOOD_CARVINGS", woodCarvingsEvent) ]

theorem overgrowthEventEntries_length : overgrowthEventEntries.length = 12 := rfl

theorem overgrowthEventEntries_nodup : (overgrowthEventEntries.map Prod.fst).Nodup := by
  decide

end Sts2Model.Content
