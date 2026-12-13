/-
  Shared Pool events — Part 1 (9 events: `BRAIN_LEECH`, `DOLL_ROOM`, `MUSEUM_OF_TORTURE`,
  `POTION_COURIER`, `ROOM_FULL_OF_CHEESE`, `SELF_HELP_BOOK`, `SYMBIOTE`, `TEA_MASTER`, `THIS_OR_THAT`).
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/{BrainLeech,DollRoom,MuseumOfTorture,PotionCourier,RoomFullOfCheese,SelfHelpBook,Symbiote,TeaMaster,ThisOrThat}.cs`
-/
import Sts2Model.Hook.RunBehavior

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

/-- `BrainLeech.cs:19–74`: allowed in Acts 0–1 (`CurrentActIndex < 2`).
    `SHARE_KNOWLEDGE`: choose 1 of 5 generated class cards (non-combat default odds) from grid;
    `RIP`: take 5 unblockable unpowered damage + offer 1 Colorless card reward (`NoRarityModification | NoCardPoolModifications`). -/
def brainLeechEvent : EventSpec :=
  { id := "BRAIN_LEECH"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActIndex < 2
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "SHARE_KNOWLEDGE", effects := [.chooseGeneratedCardsGrid .classDefaultOdds 5 1] }
          , { optionId := "RIP", effects := [.dealDamage 5 DamageProps.nonCardHpLoss, .offerRewards [.colorlessCards]] } ]
      | _ => [] }

/-- `DollRoom.cs:41–58` raw array order (`ChooseRandom` uses `Rng.NextItem(_dolls)`). -/
private def dollRoomRawOrder : List String :=
  ["DAUGHTER_OF_THE_WIND", "MR_STRUGGLES", "BING_BONG"]

/-- `DollRoom.cs:23–33` sorted order (`DollChoice.CompareTo` delegates to `RelicModel.CompareTo` = lexicographical ID order). -/
private def dollRoomSortedOrder : List String :=
  ["BING_BONG", "DAUGHTER_OF_THE_WIND", "MR_STRUGGLES"]

/-- `DollRoom.cs:21–173`: allowed in Act 2 (`CurrentActIndex == 1`).
    `RANDOM`: obtain 1 random doll without HP loss;
    `TAKE_SOME_TIME`: take 5 HP loss + choose 1 of 2 `StableShuffle`d dolls;
    `EXAMINE`: take 15 HP loss + choose 1 of all 3 `StableShuffle`d dolls. -/
def dollRoomEvent : EventSpec :=
  let storeDolls (takeN : Nat) : RunState → Nat → Nat → InternalData → Rng → InternalData × Rng :=
    fun _ _ _ v rng =>
      let (shuf, rng') := Rng.unstableShuffle dollRoomSortedOrder rng
      let picked := shuf.take takeN
      let v0 := v.set "dollCount" (.nat picked.length)
      let v1 := picked.zipIdx.foldl (fun acc (d, i) => acc.set s!"doll{i}" (.str d)) v0
      (v1, rng')
  { id := "DOLL_ROOM"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActIndex == 1
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "RANDOM", effects := [.obtainRandomRelic dollRoomRawOrder] }
          , { optionId := "TAKE_SOME_TIME"
            , effects := [.dealDamage 5 DamageProps.nonCardHpLoss]
            , postVars := storeDolls 2
            , nextPage := fun _ => some "TAKE_SOME_TIME" }
          , { optionId := "EXAMINE"
            , effects := [.dealDamage 15 DamageProps.nonCardHpLoss]
            , postVars := storeDolls 3
            , nextPage := fun _ => some "EXAMINE" } ]
      | "TAKE_SOME_TIME" | "EXAMINE" =>
          (List.range (vars.getNatD "dollCount" 0)).filterMap fun i =>
            (vars.getStr? s!"doll{i}").map fun d =>
              { optionId := d, effects := [.obtainRelic (ModelId.mkRelic d)] }
      | _ => [] }

/-- `MuseumOfTorture.cs:21–122`: allowed in Act 2 (`CurrentActIndex == 1`).
    `CalculateVars` rolls `OfferedRelic` from `[OBSIDIAN_VICE, THUMBSCREW, TORMENTOUS_COLLAR]`.
    `INITIAL` → `LOCKED` → `DISPLAY`: `TAKE` (obtain relic + random modifier curse from `NonCombatGeneration`)
    or `BREAK_OUT` (lose 10 max HP). -/
def museumOfTortureEvent : EventSpec :=
  { id := "MUSEUM_OF_TORTURE"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActIndex == 1
  , calculateVars := fun _ _ _ rng =>
      let (picked?, rng') := rng.nextItem ["OBSIDIAN_VICE", "THUMBSCREW", "TORMENTOUS_COLLAR"]
      (InternalData.empty.set "offeredRelic" (.str (picked?.getD "OBSIDIAN_VICE")), rng')
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "CONTINUE", nextPage := fun _ => some "LOCKED" } ]
      | "LOCKED" =>
          [ { optionId := "CONTINUE", nextPage := fun _ => some "DISPLAY" } ]
      | "DISPLAY" =>
          let relic := (vars.getStr? "offeredRelic").getD "OBSIDIAN_VICE"
          [ { optionId := "TAKE", effects := [.obtainRelic (ModelId.mkRelic relic), .addRandomCurse] }
          , { optionId := "BREAK_OUT", effects := [.loseMaxHp 10] } ]
      | _ => [] }

/-- `PotionCourier.cs:16–62`: allowed in Acts 2+ (`CurrentActIndex > 0`).
    `GRAB_POTIONS`: offer 3× `FOUL_POTION` in one custom reward screen;
    `RANSACK`: offer 1 uniform Uncommon unlocked potion via player `Rewards` RNG. -/
def potionCourierEvent : EventSpec :=
  { id := "POTION_COURIER"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActIndex > 0
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "GRAB_POTIONS", effects := [.offerSpecificPotion "FOUL_POTION" 3] }
          , { optionId := "RANSACK", effects := [.offerPotionOfRarity .uncommon] } ]
      | _ => [] }

/-- `RoomFullOfCheese.cs:19–53`: allowed in Acts 0–1 (`CurrentActIndex < 2`).
    `GORGE`: choose 2 of 8 generated Common class cards from grid;
    `SEARCH`: take 14 unblockable unpowered damage + obtain `CHOSEN_CHEESE`. -/
def roomFullOfCheeseEvent : EventSpec :=
  { id := "ROOM_FULL_OF_CHEESE"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActIndex < 2
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "GORGE", effects := [.chooseGeneratedCardsGrid .classCommonUniform 8 2] }
          , { optionId := "SEARCH"
            , effects := [.dealDamage 14 DamageProps.nonCardHpLoss, .obtainRelic (ModelId.mkRelic "CHOSEN_CHEESE")] } ]
      | _ => [] }

/-- `SelfHelpBook.cs:19–141`: checks deck for `Sharp`-enchantable Attack, `Nimble`-enchantable Skill,
    and `Swift`-enchantable Power. If any exist, offers all 3 options (individually locked if unavailable);
    otherwise offers single `NO_OPTIONS` skip. -/
def selfHelpBookEvent : EventSpec :=
  let hasTarget (p : Player) (kind : DeckEnchantment) (ct : CardType) : Bool :=
    p.deck.any fun c => c.cardType == ct && kind.canEnchant c true
  { id := "SELF_HELP_BOOK"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page rs _ _ _ =>
      match page with
      | "INITIAL" =>
          match rs.players with
          | p :: _ =>
              let hasAtk := hasTarget p .sharp .attack
              let hasSkl := hasTarget p .nimble .skill
              let hasPow := hasTarget p .swift .power
              if hasAtk || hasSkl || hasPow then
                [ if hasAtk then
                    { optionId := "READ_THE_BACK", effects := [.enchantChosenCardsFiltered .sharp 2 1 (some .attack)] }
                  else { optionId := "READ_THE_BACK_LOCKED", isLocked := true }
                , if hasSkl then
                    { optionId := "READ_PASSAGE", effects := [.enchantChosenCardsFiltered .nimble 2 1 (some .skill)] }
                  else { optionId := "READ_PASSAGE_LOCKED", isLocked := true }
                , if hasPow then
                    { optionId := "READ_ENTIRE_BOOK", effects := [.enchantChosenCardsFiltered .swift 2 1 (some .power)] }
                  else { optionId := "READ_ENTIRE_BOOK_LOCKED", isLocked := true } ]
              else
                [ { optionId := "NO_OPTIONS" } ]
          | [] => []
      | _ => [] }

/-- `Symbiote.cs:21–81`: allowed in Acts 2+ (`CurrentActIndex > 0`).
    `APPROACH` (locked if no `Corrupted`-enchantable card): enchant 1 chosen card with `Corrupted(1)`;
    `KILL_WITH_FIRE`: transform 1 chosen card randomly via event `Rng`. -/
def symbioteEvent : EventSpec :=
  { id := "SYMBIOTE"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActIndex > 0
  , options := fun page rs _ _ _ =>
      match page with
      | "INITIAL" =>
          let canApproach := match rs.players with
            | p :: _ => p.deck.any (DeckEnchantment.corrupted.canEnchant · true)
            | [] => false
          [ if canApproach then
              { optionId := "APPROACH", effects := [.enchantChosenCards .corrupted 1 1] }
            else { optionId := "APPROACH_LOCKED", isLocked := true }
          , { optionId := "KILL_WITH_FIRE", effects := [.transformChosenCardsRandom 1] } ]
      | _ => [] }

/-- `TeaMaster.cs:15–85`: allowed in Acts 0–1 with `gold ≥ 150`.
    `BONE_TEA` (`50g`), `EMBER_TEA` (`150g`), or free `TEA_OF_DISCOURTESY`. -/
def teaMasterEvent : EventSpec :=
  { id := "TEA_MASTER"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.currentActIndex < 2 && rs.gold ≥ 150
  , options := fun page rs _ _ _ =>
      match page with
      | "INITIAL" =>
          [ if rs.gold ≥ 50 then
              { optionId := "BONE_TEA", effects := [.loseGold 50, .obtainRelic (ModelId.mkRelic "BONE_TEA")] }
            else { optionId := "BONE_TEA_LOCKED", isLocked := true }
          , if rs.gold ≥ 150 then
              { optionId := "EMBER_TEA", effects := [.loseGold 150, .obtainRelic (ModelId.mkRelic "EMBER_TEA")] }
            else { optionId := "EMBER_TEA_LOCKED", isLocked := true }
          , { optionId := "TEA_OF_DISCOURTESY", effects := [.obtainRelic (ModelId.mkRelic "TEA_OF_DISCOURTESY")] } ]
      | _ => [] }

/-- `ThisOrThat.cs:14–51`: `CalculateVars` rolls `Gold = Rng.NextInt(41, 69)`.
    `PLAIN`: take 6 unblockable unpowered damage + gain rolled gold;
    `ORNATE`: pull and obtain front relic via event `Rng` + add `CLUMSY`. -/
def thisOrThatEvent : EventSpec :=
  { id := "THIS_OR_THAT"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , calculateVars := fun _ _ _ rng =>
      let (gold, rng') := rng.nextIntRange 41 69
      (InternalData.empty.set "gold" (.nat gold.toNat), rng')
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "PLAIN"
            , effects := [.dealDamage 6 DamageProps.nonCardHpLoss, .gainGold (vars.getNatD "gold" 41)] }
          , { optionId := "ORNATE", effects := [.pullAndObtainRelic, .addCard "CLUMSY"] } ]
      | _ => [] }

def sharedAEventEntries : List (String × EventSpec) :=
  [ ("BRAIN_LEECH", brainLeechEvent)
  , ("DOLL_ROOM", dollRoomEvent)
  , ("MUSEUM_OF_TORTURE", museumOfTortureEvent)
  , ("POTION_COURIER", potionCourierEvent)
  , ("ROOM_FULL_OF_CHEESE", roomFullOfCheeseEvent)
  , ("SELF_HELP_BOOK", selfHelpBookEvent)
  , ("SYMBIOTE", symbioteEvent)
  , ("TEA_MASTER", teaMasterEvent)
  , ("THIS_OR_THAT", thisOrThatEvent) ]

theorem sharedAEventEntries_length : sharedAEventEntries.length = 9 := rfl

theorem sharedAEventEntries_nodup : (sharedAEventEntries.map Prod.fst).Nodup := by
  decide

end Sts2Model.Content
