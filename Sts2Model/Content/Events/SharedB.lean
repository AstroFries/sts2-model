/-
  Shared Pool events — Part 2 (final 8 events: `CRYSTAL_SPHERE`, `FAKE_MERCHANT`,
  `RANWID_THE_ELDER`, `RELIC_TRADER`, `SLIPPERY_BRIDGE`, `STONE_OF_ALL_TIME`,
  `THE_FUTURE_OF_POTIONS`, `WELCOME_TO_WONGOS` → 19/19 Shared = 100%, 62/62 ALL vanilla events = 100%).
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/{CrystalSphere,FakeMerchant,RanwidTheElder,RelicTrader,SlipperyBridge,StoneOfAllTime,TheFutureOfPotions,WelcomeToWongos}.cs`
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Encounters/FakeMerchantEventEncounter.cs`
-/
import Sts2Model.Hook.RunBehavior
import Sts2Model.Content.CombatPools

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

/-- `CrystalSphere.cs:16–82`: allowed in Acts 2+ with `gold ≥ 100`.
    `CalculateVars` rolls `UncoverFutureCost = 50 + Rng.NextInt(1, 50)`.
    `UNCOVER_FUTURE`: spend cost + 3 divinations; `PAYMENT_PLAN`: add `DEBT` + 6 divinations. -/
def crystalSphereEvent : EventSpec :=
  { id := "CRYSTAL_SPHERE"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.gold ≥ 100 && rs.currentActIndex > 0
  , calculateVars := fun _ _ _ rng =>
      let (delta, rng') := rng.nextIntRange 1 50
      (InternalData.empty.set "cost" (.nat (50 + delta.toNat)), rng')
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "UNCOVER_FUTURE"
            , effects := [.loseGold (vars.getNatD "cost" 51), .startCrystalSphere 3] }
          , { optionId := "PAYMENT_PLAN"
            , effects := [.addCard "DEBT", .startCrystalSphere 6] } ]
      | _ => [] }

/-- Exact `_inventoryRelics` order (`FakeMerchant.cs:28–39`). -/
private def fakeMerchantInventoryPool : List String :=
  [ "FAKE_ANCHOR", "FAKE_BLOOD_VIAL", "FAKE_HAPPY_FLOWER"
  , "FAKE_LEES_WAFFLE", "FAKE_MANGO", "FAKE_ORICHALCUM"
  , "FAKE_SNECKO_EYE", "FAKE_STRIKE_DUMMY", "FAKE_VENERABLE_TEA_SET" ]

/-- `FakeMerchant.cs:21–171` & `FakeMerchantEventEncounter.cs:7–29`: solo-only shared combat event in Acts 2+
    requiring `gold ≥ 100` or holding `FOUL_POTION`.
    Shuffles 6 of 9 fake relics (`UnstableShuffle`, base `relicCost = 50` gold each); throwing `FOUL_POTION`
    launches `FAKE_MERCHANT_EVENT_ENCOUNTER` (`FAKE_MERCHANT_MONSTER`, slot `"merchant"`, `300` fixed gold,
    `FAKE_MERCHANTS_RUG` + all remaining stocked fake relics as extra rewards, `shouldResume := false`). -/
def fakeMerchantEvent : EventSpec :=
  let hasFoulPotion (p : Player) : Bool :=
    p.potions.any fun slot => slot.any (·.modelId == ModelId.mkPotion "FOUL_POTION")
  { id := "FAKE_MERCHANT"
  , isShared := true
  , isAllowed := fun rs _ _ _ =>
      rs.currentActIndex ≥ 1 && rs.players.length == 1 &&
        rs.players.all fun p => rs.gold ≥ 100 || hasFoulPotion p
  , calculateVars := fun _ _ _ rng =>
      let (shuf, rng') := Rng.unstableShuffle fakeMerchantInventoryPool rng
      let picked := shuf.take 6
      let vars := picked.zipIdx.foldl (fun acc (entry, i) =>
        (acc.set s!"slot{i}" (.str entry)).set s!"stocked{i}" (.bool true)) InternalData.empty
      (vars, rng')
  , options := fun page rs _ _ vars =>
      match page with
      | "INITIAL" =>
          let buyOpts : List EventOptionSpec := (List.range 6).filterMap fun i =>
            if !vars.getBoolD s!"stocked{i}" false then none
            else (vars.getStr? s!"slot{i}").map fun entry =>
              if rs.gold ≥ 50 then
                { optionId := s!"BUY_{i}"
                , effects := [.loseGold 50, .obtainRelic (ModelId.mkRelic entry)]
                , postVars := fun _ _ _ v r => (v.set s!"stocked{i}" (.bool false), r)
                , nextPage := fun _ => some "INITIAL" }
              else
                { optionId := s!"BUY_{i}_LOCKED", isLocked := true }
          let foulOpt : List EventOptionSpec :=
            match rs.players with
            | p :: _ =>
                match p.potions.findIdx? (fun s => s.any (·.modelId == ModelId.mkPotion "FOUL_POTION")) with
                | some pSlot =>
                    let remaining := (List.range 6).filterMap fun i =>
                      if vars.getBoolD s!"stocked{i}" false then vars.getStr? s!"slot{i}" else none
                    [ { optionId := "THROW_FOUL_POTION"
                      , effects := [.discardPotionAt pSlot]
                      , enterCombat := some fun postRs =>
                          let hp := if postRs.ascensionLevel ≥ 8 then 175 else 165
                          { encounterId := ModelId.mkEncounter "FAKE_MERCHANT_EVENT_ENCOUNTER"
                          , members := [{ entry := "FAKE_MERCHANT_MONSTER", minHp := hp, maxHp := hp }]
                          , slotName := fun _ => "merchant"
                          , fixedGoldReward := some 300
                          , extraRunRewards :=
                              RunRewardSpec.specificRelic (ModelId.mkRelic "FAKE_MERCHANTS_RUG") ::
                                remaining.map (fun e => RunRewardSpec.specificRelic (ModelId.mkRelic e))
                          , shouldGiveRewards := true
                          , shouldResume := false } } ]
                | none => []
            | [] => []
          buyOpts ++ [{ optionId := "LEAVE" }] ++ foulOpt
      | _ => [] }

/-- `RanwidTheElder.cs:15–135`: locks potions while active; allowed in Acts 2+ with `gold ≥ 100`,
    ≥ 1 potion, and ≥ 1 tradable relic.
    Rolls 1 held potion and 1 tradable relic via Event `Rng`:
    `POTION` (discard + 1 front relic), `GOLD` (lose 100g + 1 front relic), `RELIC` (remove + 2 front relics). -/
def ranwidTheElderEvent : EventSpec :=
  { id := "RANWID_THE_ELDER"
  , isShared := false
  , locksPotions := true
  , isAllowedWithEnv := fun _ isTradable rs _ _ _ =>
      rs.currentActIndex != 0 && !rs.players.isEmpty && rs.players.all fun p =>
        p.relics.any isTradable && rs.gold ≥ 100 && p.potions.any Option.isSome
  , calculateVarsWithEnv := some fun _ isTradable rs _ _ rng =>
      match rs.players with
      | p :: _ =>
          let potSlots := p.potions.zipIdx.filterMap fun (opt, i) => opt.map fun _ => i
          let (pot?, rng1) := rng.nextItem potSlots
          let relSlots := p.relics.zipIdx.filterMap fun (r, i) => if isTradable r then some i else none
          let (rel?, rng2) := rng1.nextItem relSlots
          let v0 := match pot? with
            | some idx => (InternalData.empty.set "hasPotion" (.bool true)).set "potionSlot" (.nat idx)
            | none => InternalData.empty.set "hasPotion" (.bool false)
          let v1 := match rel? with
            | some idx => (v0.set "hasRelic" (.bool true)).set "relicIdx" (.nat idx)
            | none => v0.set "hasRelic" (.bool false)
          (v1, rng2)
      | [] => (InternalData.empty, rng)
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          let opt0 :=
            if vars.getBoolD "hasPotion" false then
              { optionId := "POTION"
              , effects := [.discardPotionAt (vars.getNatD "potionSlot" 0), .pullAndObtainRelic] }
            else { optionId := "POTION_LOCKED", isLocked := true }
          let opt1 := { optionId := "GOLD", effects := [.loseGold 100, .pullAndObtainRelic] }
          let opt2 :=
            if vars.getBoolD "hasRelic" false then
              { optionId := "RELIC"
              , effects := [.removeRelicAt (vars.getNatD "relicIdx" 0), .pullAndObtainRelic, .pullAndObtainRelic] }
            else { optionId := "RELIC_LOCKED", isLocked := true }
          [opt0, opt1, opt2]
      | _ => [] }

/-- `RelicTrader.cs:16–170`: allowed in Acts 2+ with ≥ 5 tradable relics.
    `StableShuffle`s tradable owned relics (`take 3`) then pulls 3 front relics (`initActions`).
    Offers `TOP`, `MIDDLE`, `BOTTOM` 1-for-1 trades (or `PROCEED` if 0 tradable). -/
def relicTraderEvent : EventSpec :=
  { id := "RELIC_TRADER"
  , isShared := false
  , isAllowedWithEnv := fun _ isTradable rs _ _ _ =>
      rs.currentActIndex != 0 && !rs.players.isEmpty && rs.players.all fun p =>
        p.relics.countP isTradable ≥ 5
  , calculateVarsWithEnv := some fun _ isTradable rs _ _ rng =>
      match rs.players with
      | p :: _ =>
          let tradable := p.relics.zipIdx.filter fun (r, _) => isTradable r
          let sorted := tradable.mergeSort fun a b => a.1.modelId.entry ≤ b.1.modelId.entry
          let (shuf, rng') := Rng.unstableShuffle sorted rng
          let picked := shuf.take 3
          let v0 := InternalData.empty.set "ownedCount" (.nat picked.length)
          let vars := picked.zipIdx.foldl (fun acc ((_, idx), i) => acc.set s!"ownedIdx{i}" (.nat idx)) v0
          (vars, rng')
      | [] => (InternalData.empty, rng)
  , initActions := [.pullRelicsFromFront 3 "newRelic"]
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          let count := min 3 (vars.getNatD "ownedCount" 0)
          if count == 0 then
            [ { optionId := "PROCEED" } ]
          else
            let names := ["TOP", "MIDDLE", "BOTTOM"]
            (List.range count).map fun i =>
              let ownedIdx := vars.getNatD s!"ownedIdx{i}" 0
              let newRelic := (vars.getStr? s!"newRelic{i}").getD "CIRCLET"
              { optionId := names[i]!
              , effects := [.removeRelicAt ownedIdx, .obtainRelic (ModelId.mkRelic newRelic)] }
      | _ => [] }

/-- `SlipperyBridge.cs:19–162`: allowed when `TotalFloor > 6` and every player has ≥ 1 removable card.
    Picks an initial non-Basic removable card (fallback: any removable card).
    `OVERCOME` removes the offered card; `HOLD_ON` deals `3 + holdOns` unblockable unpowered damage,
    records the skipped card instance, and rolls a fresh removable card excluding skipped instances and
    the previous card's `modelId` (fallback: any removable card). -/
def slipperyBridgeEvent : EventSpec :=
  let storePicked (v : InternalData) (picked? : Option CardInstance) : InternalData :=
    match picked? with
    | some c => (v.set "cardId" (.nat c.instanceId)).set "cardModel" (.str c.modelId.entry)
    | none => v
  { id := "SLIPPERY_BRIDGE"
  , isShared := false
  , isAllowed := fun rs _ _ _ =>
      rs.totalFloors > 6 && !rs.players.isEmpty && rs.players.all fun p => p.deck.any (·.isRemovable)
  , calculateVars := fun rs _ _ rng =>
      match rs.players with
      | p :: _ =>
          let nonBasic := p.deck.filter fun c => c.rarity != .basic && c.isRemovable
          let pool := if nonBasic.isEmpty then p.deck.filter (·.isRemovable) else nonBasic
          let (picked?, rng') := rng.nextItem pool
          let v0 := (InternalData.empty.set "holdOns" (.nat 0)).set "skipCount" (.nat 0)
          (storePicked v0 picked?, rng')
      | [] => (InternalData.empty, rng)
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" | "HOLD_ON" =>
          let cid := vars.getNatD "cardId" 0
          let prevModel := (vars.getStr? "cardModel").getD ""
          let holdOns := vars.getNatD "holdOns" 0
          let hpLoss := 3 + holdOns
          [ { optionId := "OVERCOME", effects := [.removeCardByInstanceId cid] }
          , { optionId := "HOLD_ON"
            , effects := [.dealDamage hpLoss DamageProps.nonCardHpLoss]
            , postVars := fun postRs _ _ v rng =>
                match postRs.players with
                | p :: _ =>
                    let sc := v.getNatD "skipCount" 0
                    let prevSkipped := (List.range sc).map fun i => v.getNatD s!"skip{i}" 0
                    let skipped := cid :: prevSkipped
                    let vSkip := ((v.set s!"skip{sc}" (.nat cid)).set "skipCount" (.nat (sc + 1))).set "holdOns" (.nat (holdOns + 1))
                    let cand := p.deck.filter fun c =>
                      c.isRemovable && c.modelId.entry != prevModel && !skipped.contains c.instanceId
                    let pool := if cand.isEmpty then p.deck.filter (·.isRemovable) else cand
                    let (picked?, rng') := rng.nextItem pool
                    (storePicked vSkip picked?, rng')
                | [] => (v, rng)
            , nextPage := fun _ => some "HOLD_ON" } ]
      | _ => [] }

/-- `StoneOfAllTime.cs:19–116`: locks potions while active; allowed in Act 2 (`CurrentActIndex == 1`) with ≥ 1 potion.
    `LIFT`: discard rolled potion + gain 10 max HP (+ trailing `Rng.NextInt(100)`);
    `PUSH` (locked if no `Vigorous`-enchantable card): take 6 HP loss + enchant 1 chosen card with `Vigorous(8)` (+ trailing `Rng.NextInt(100)`). -/
def stoneOfAllTimeEvent : EventSpec :=
  { id := "STONE_OF_ALL_TIME"
  , isShared := false
  , locksPotions := true
  , isAllowed := fun rs _ _ _ =>
      rs.currentActIndex == 1 && !rs.players.isEmpty && rs.players.all fun p => p.potions.any Option.isSome
  , calculateVars := fun rs _ _ rng =>
      match rs.players with
      | p :: _ =>
          let potSlots := p.potions.zipIdx.filterMap fun (opt, i) => opt.map fun _ => i
          let (pot?, rng') := rng.nextItem potSlots
          let vars := match pot? with
            | some slot => (InternalData.empty.set "hasPotion" (.bool true)).set "potionSlot" (.nat slot)
            | none => InternalData.empty.set "hasPotion" (.bool false)
          (vars, rng')
      | [] => (InternalData.empty, rng)
  , options := fun page rs _ _ vars =>
      match page with
      | "INITIAL" =>
          let canPush := match rs.players with
            | p :: _ => p.deck.any (DeckEnchantment.vigorous.canEnchant · true)
            | [] => false
          let opt0 :=
            if vars.getBoolD "hasPotion" false then
              { optionId := "LIFT"
              , effects := [.discardPotionAt (vars.getNatD "potionSlot" 0), .gainMaxHp 10]
              , postVars := fun _ _ _ v r => (v, (r.nextInt 100).2) }
            else { optionId := "LIFT_LOCKED", isLocked := true }
          let opt1 :=
            if canPush then
              { optionId := "PUSH"
              , effects := [.dealDamage 6 DamageProps.nonCardHpLoss, .enchantChosenCards .vigorous 8 1]
              , postVars := fun _ _ _ v r => (v, (r.nextInt 100).2) }
            else { optionId := "PUSH_LOCKED", isLocked := true }
          [opt0, opt1]
      | _ => [] }

private def allCharacterPotionRarities : List (String × PotionRarity) :=
  [ ("BLOOD_POTION", .common), ("SOLDIERS_STEW", .rare), ("ASHWATER", .uncommon)
  , ("POISON_POTION", .common), ("GHOST_IN_A_JAR", .rare), ("CUNNING_POTION", .uncommon)
  , ("FOCUS_POTION", .common), ("ESSENCE_OF_DARKNESS", .rare), ("POTION_OF_CAPACITY", .uncommon)
  , ("POTION_OF_DOOM", .common), ("POT_OF_GHOULS", .rare), ("BONE_BREW", .uncommon)
  , ("STAR_POTION", .common), ("COSMIC_CONCOCTION", .rare), ("KINGS_COURAGE", .uncommon)
  , ("PRECISION_POTION", .common), ("BOTTLED_SONG", .uncommon), ("CRYSTALLINE_EUPHORIA", .rare) ]

private def lookupPotionRarity (entry : String) : PotionRarity :=
  match entry with
  | "AMBERGRIS" | "FOUL_POTION" | "GLOWWATER_POTION" => .event
  | "POTION_SHAPED_ROCK" => .token
  | _ =>
      match sharedPotionPoolEntries.find? (fun (id, _, _, _) => id == entry) with
      | some (_, r, _, _) => r
      | none => (allCharacterPotionRarities.lookup entry).getD .common

private def potionRarityToCardRarityStr : PotionRarity → String
  | .rare | .event => "RARE"
  | .uncommon      => "UNCOMMON"
  | _              => "COMMON"

private def cardTypeToStr : CardType → String
  | .skill => "SKILL"
  | .power => "POWER"
  | _      => "ATTACK"

private def strToCardRarity : Option String → CardRarity
  | some "RARE"     => .rare
  | some "UNCOMMON" => .uncommon
  | _               => .common

private def strToCardType : Option String → CardType
  | some "SKILL" => .skill
  | some "POWER" => .power
  | _            => .attack

/-- `TheFutureOfPotions.cs:18–163`: locks potions while active; allowed when every player holds ≥ 2 potions.
    `PotionToCardType` rolls a `CardType` (`[Attack, Skill]` for Common/Token, `[Attack, Skill, Power]` otherwise)
    for every held potion in order, then exposes up to 3 trade options discarding the potion for a 3-card
    upgraded uniform filtered class reward (`Rare/Event → Rare`, `Uncommon → Uncommon`, `Common/Token → Common`). -/
def theFutureOfPotionsEvent : EventSpec :=
  { id := "THE_FUTURE_OF_POTIONS"
  , isShared := false
  , locksPotions := true
  , isAllowed := fun rs _ _ _ =>
      !rs.players.isEmpty && rs.players.all fun p => p.potions.countP Option.isSome ≥ 2
  , calculateVars := fun rs _ _ rng =>
      match rs.players with
      | p :: _ =>
          let held := p.potions.zipIdx.filterMap fun (opt, slot) => opt.map fun pot => (slot, pot)
          let (rolled, rng') := held.foldl (fun (acc, r) (slot, pot) =>
            let pRar := lookupPotionRarity pot.modelId.entry
            let pool := if pRar == .common || pRar == .token
              then [CardType.attack, .skill] else [CardType.attack, .skill, .power]
            let (ct?, r') := r.nextItem pool
            (acc ++ [(slot, potionRarityToCardRarityStr pRar, cardTypeToStr (ct?.getD .attack))], r'))
            ([], rng)
          let shown := rolled.take 3
          let v0 := InternalData.empty.set "optCount" (.nat shown.length)
          let vars := shown.zipIdx.foldl (fun acc ((slot, rarStr, ctStr), i) =>
            ((acc.set s!"optSlot{i}" (.nat slot)).set s!"optRarity{i}" (.str rarStr)).set s!"optType{i}" (.str ctStr)) v0
          (vars, rng')
      | [] => (InternalData.empty, rng)
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          (List.range (vars.getNatD "optCount" 0)).map fun i =>
            let slot := vars.getNatD s!"optSlot{i}" 0
            let rar := strToCardRarity (vars.getStr? s!"optRarity{i}")
            let ct := strToCardType (vars.getStr? s!"optType{i}")
            { optionId := s!"POTION_{i}"
            , effects := [.discardPotionAt slot, .offerRewards [.filteredClassCards rar ct true]] }
      | _ => [] }

/-- `WelcomeToWongos.cs:21–198`: allowed in Act 2 (`CurrentActIndex == 1`) with `gold ≥ 100`.
    `initActions` pulls 1 Rare shop-eligible relic (`featuredRelic`).
    `BARGAIN_BIN` (`100g`, Common shop-eligible relic, `+32` Wongo points),
    `FEATURED_ITEM` (`200g`, `featuredRelic`, `+16` Wongo points),
    `MYSTERY_BOX` (`300g`, `WONGOS_MYSTERY_TICKET`, `+8` Wongo points),
    `LEAVE` (downgrade 1 random upgraded deck card). Reaching `2000` points awards `WONGO_CUSTOMER_APPRECIATION_BADGE`. -/
def welcomeToWongosEvent : EventSpec :=
  { id := "WELCOME_TO_WONGOS"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActIndex == 1 && rs.gold ≥ 100
  , initActions := [.pullShopRelicOfRarity .rare "featuredRelic"]
  , options := fun page rs _ _ vars =>
      match page with
      | "INITIAL" =>
          let featured := (vars.getStr? "featuredRelic").getD "CIRCLET"
          [ if rs.gold ≥ 100 then
              { optionId := "BARGAIN_BIN"
              , effects := [.loseGold 100, .pullAndObtainShopRelic .common, .addWongoPoints 32] }
            else { optionId := "BARGAIN_BIN_LOCKED", isLocked := true }
          , if rs.gold ≥ 200 then
              { optionId := "FEATURED_ITEM"
              , effects := [.loseGold 200, .obtainRelic (ModelId.mkRelic featured), .addWongoPoints 16] }
            else { optionId := "FEATURED_ITEM_LOCKED", isLocked := true }
          , if rs.gold ≥ 300 then
              { optionId := "MYSTERY_BOX"
              , effects := [.loseGold 300, .obtainRelic (ModelId.mkRelic "WONGOS_MYSTERY_TICKET"), .addWongoPoints 8] }
            else { optionId := "MYSTERY_BOX_LOCKED", isLocked := true }
          , { optionId := "LEAVE", effects := [.downgradeRandomDeckCards 1] } ]
      | _ => [] }

def sharedBEventEntries : List (String × EventSpec) :=
  [ ("CRYSTAL_SPHERE", crystalSphereEvent)
  , ("FAKE_MERCHANT", fakeMerchantEvent)
  , ("RANWID_THE_ELDER", ranwidTheElderEvent)
  , ("RELIC_TRADER", relicTraderEvent)
  , ("SLIPPERY_BRIDGE", slipperyBridgeEvent)
  , ("STONE_OF_ALL_TIME", stoneOfAllTimeEvent)
  , ("THE_FUTURE_OF_POTIONS", theFutureOfPotionsEvent)
  , ("WELCOME_TO_WONGOS", welcomeToWongosEvent) ]

theorem sharedBEventEntries_length : sharedBEventEntries.length = 8 := rfl

theorem sharedBEventEntries_nodup : (sharedBEventEntries.map Prod.fst).Nodup := by
  decide

end Sts2Model.Content
