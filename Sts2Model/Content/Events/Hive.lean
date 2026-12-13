/-
  Act 2 Hive ordinary events (9 remaining → 10/10 = 100% with `THE_LANTERN_KEY`).
  Reference:
  - `reference/sts2/MegaCrit.Sts2.Core.Models.Events/{Amalgamator,Bugslayer,ColorfulPhilosophers,ColossalFlower,FieldOfManSizedHoles,InfestedAutomaton,LostWisp,SpiritGrafter,ZenWeaver}.cs`
-/
import Sts2Model.Hook.RunBehavior

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Model Sts2Model.Hook

private def amalgamatorValid (tag : CardTag) (c : CardInstance) : Bool :=
  c.hasTag tag && c.rarity == .basic && c.isRemovable

/-- `Amalgamator.cs:19–81`: allowed iff every player has ≥ 2 basic removable Strikes AND ≥ 2 basic
    removable Defends.
    `COMBINE_STRIKES`: remove 2 chosen basic Strikes + add `ULTIMATE_STRIKE`;
    `COMBINE_DEFENDS`: remove 2 chosen basic Defends + add `ULTIMATE_DEFEND`. -/
def amalgamatorEvent : EventSpec :=
  { id := "AMALGAMATOR"
  , isShared := false
  , isAllowed := fun rs _ _ _ =>
      !rs.players.isEmpty && rs.players.all fun p =>
        p.deck.countP (amalgamatorValid .strike) ≥ 2 &&
          p.deck.countP (amalgamatorValid .defend) ≥ 2
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "COMBINE_STRIKES"
            , effects := [.removeChosenCardsMatching .strike true 2, .addCard "ULTIMATE_STRIKE"] }
          , { optionId := "COMBINE_DEFENDS"
            , effects := [.removeChosenCardsMatching .defend true 2, .addCard "ULTIMATE_DEFEND"] } ]
      | _ => [] }

/-- `Bugslayer.cs:13–46`:
    `EXTERMINATION`: add `EXTERMINATE`; `SQUASH`: add `SQUASH`. -/
def bugslayerEvent : EventSpec :=
  { id := "BUGSLAYER"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "EXTERMINATION", effects := [.addCard "EXTERMINATE"] }
          , { optionId := "SQUASH", effects := [.addCard "SQUASH"] } ]
      | _ => [] }

/-- Exact `ColorfulPhilosophers.CardPoolColorOrder` (`ColorfulPhilosophers.cs:18–26`). -/
private def colorfulPhilosophersOrder : List String :=
  ["NECROBINDER", "IRONCLAD", "REGENT", "FOOL", "SILENT", "DEFECT"]

private def trimPoolsToThree : Nat → List String → Rng → List String × Rng
  | 0, pools, rng => (pools, rng)
  | fuel + 1, pools, rng =>
      if pools.length ≤ 3 then (pools, rng)
      else
        let (idx, rng') := rng.nextInt pools.length
        trimPoolsToThree fuel (pools.eraseIdx idx) rng'

/-- `ColorfulPhilosophers.cs:16–68`: allowed iff unlocked non-Fool character pools > 1.
    Rolls up to 3 other unlocked character pools in `CardPoolColorOrder` via `Rng.NextInt(list.Count)`,
    and offers `[Common, Uncommon, Rare]` uniform 3-card rewards from the chosen pool. -/
def colorfulPhilosophersEvent : EventSpec :=
  { id := "COLORFUL_PHILOSOPHERS"
  , isShared := false
  , isAllowedWithEnv := fun unlockedClasses _ rs _ _ _ =>
      !rs.players.isEmpty && rs.players.all fun p =>
        (unlockedClasses p).countP (· != ModelId.mkCharacter "FOOL") > 1
  , calculateVarsWithEnv := some fun unlockedClasses _ rs _ _ rng =>
      match rs.players with
      | p :: _ =>
          let unlocked := unlockedClasses p
          let candidates := colorfulPhilosophersOrder.filter fun entry =>
            let cid := ModelId.mkCharacter entry
            cid != p.characterId && unlocked.contains cid
          let (picked, rng') := trimPoolsToThree candidates.length candidates rng
          let v0 := InternalData.empty.set "poolCount" (.nat picked.length)
          let vars := picked.zipIdx.foldl (fun acc (entry, i) => acc.set s!"pool{i}" (.str entry)) v0
          (vars, rng')
      | [] => (InternalData.empty, rng)
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          let count := vars.getNatD "poolCount" 0
          (List.range count).filterMap fun i =>
            (vars.getStr? s!"pool{i}").map fun entry =>
              let cid := ModelId.mkCharacter entry
              { optionId := entry
              , effects := [.offerRewards
                  [ .classUniformCards cid .common
                  , .classUniformCards cid .uncommon
                  , .classUniformCards cid .rare ]] }
      | _ => [] }

/-- `ColossalFlower.cs:16–111`: allowed iff `CurrentHp ≥ 19`.
    Up to 3 digs (`5, 6, 7` unblockable unpowered damage) escalating gold cash-out (`35, 75, 135`)
    or claiming `POLLINOUS_CORE` after the 3rd dig's 7 damage. -/
def colossalFlowerEvent : EventSpec :=
  { id := "COLOSSAL_FLOWER"
  , isShared := false
  , isAllowed := fun _ curHp _ _ => curHp ≥ 19
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "EXTRACT_CURRENT_PRIZE_1", effects := [.gainGold 35] }
          , { optionId := "REACH_DEEPER_1"
            , effects := [.dealDamage 5 DamageProps.nonCardHpLoss]
            , nextPage := fun _ => some "REACH_DEEPER_1" } ]
      | "REACH_DEEPER_1" =>
          [ { optionId := "EXTRACT_CURRENT_PRIZE_2", effects := [.gainGold 75] }
          , { optionId := "REACH_DEEPER_2"
            , effects := [.dealDamage 6 DamageProps.nonCardHpLoss]
            , nextPage := fun _ => some "REACH_DEEPER_2" } ]
      | "REACH_DEEPER_2" =>
          [ { optionId := "EXTRACT_INSTEAD", effects := [.gainGold 135] }
          , { optionId := "POLLINOUS_CORE"
            , effects := [.dealDamage 7 DamageProps.nonCardHpLoss, .obtainRelic (ModelId.mkRelic "POLLINOUS_CORE")] } ]
      | _ => [] }

/-- `FieldOfManSizedHoles.cs:20–66`: allowed iff every player has a `PerfectFit`-enchantable card.
    `RESIST`: remove 2 chosen deck cards + add `NORMALITY`;
    `ENTER_YOUR_HOLE`: enchant 1 chosen deck card with `PerfectFit(1)`. -/
def fieldOfManSizedHolesEvent : EventSpec :=
  { id := "FIELD_OF_MAN_SIZED_HOLES"
  , isShared := false
  , isAllowed := fun rs _ _ _ =>
      !rs.players.isEmpty && rs.players.all fun p =>
        p.deck.any (DeckEnchantment.perfectFit.canEnchant · true)
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "RESIST", effects := [.removeChosenCards 2, .addCard "NORMALITY"] }
          , { optionId := "ENTER_YOUR_HOLE", effects := [.enchantChosenCards .perfectFit 1 1] } ]
      | _ => [] }

/-- `InfestedAutomaton.cs:15–53`:
    `STUDY`: add 1 Power card from class pool with default non-combat odds;
    `TOUCH_CORE`: add 1 0-cost non-X card from class pool with default non-combat odds. -/
def infestedAutomatonEvent : EventSpec :=
  { id := "INFESTED_AUTOMATON"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "STUDY", effects := [.addGeneratedRewardCard .classPowerDefaultOdds] }
          , { optionId := "TOUCH_CORE", effects := [.addGeneratedRewardCard .classZeroCostDefaultOdds] } ]
      | _ => [] }

/-- `LostWisp.cs:13–59`:
    `CalculateVars` rolls `Gold = 60 + Rng.NextInt(-15, 16)`.
    `CLAIM`: add `DECAY` + obtain `LOST_WISP`; `SEARCH`: gain rolled gold. -/
def lostWispEvent : EventSpec :=
  { id := "LOST_WISP"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , calculateVars := fun _ _ _ rng =>
      let (delta, rng') := rng.nextIntRange (-15) 16
      (InternalData.empty.set "gold" (.nat (60 + delta).toNat), rng')
  , options := fun page _ _ _ vars =>
      match page with
      | "INITIAL" =>
          [ { optionId := "CLAIM", effects := [.addCard "DECAY", .obtainRelic (ModelId.mkRelic "LOST_WISP")] }
          , { optionId := "SEARCH", effects := [.gainGold (vars.getNatD "gold" 60)] } ]
      | _ => [] }

/-- `SpiritGrafter.cs:16–55`:
    `LET_IT_IN`: heal 25 + add `METAMORPHOSIS`;
    `REJECTION`: upgrade 1 chosen deck card + take 10 unblockable unpowered damage. -/
def spiritGrafterEvent : EventSpec :=
  { id := "SPIRIT_GRAFTER"
  , isShared := false
  , isAllowed := fun _ _ _ _ => true
  , options := fun page _ _ _ _ =>
      match page with
      | "INITIAL" =>
          [ { optionId := "LET_IT_IN", effects := [.heal 25, .addCard "METAMORPHOSIS"] }
          , { optionId := "REJECTION"
            , effects := [.upgradeChosenCards 1, .dealDamage 10 DamageProps.nonCardHpLoss] } ]
      | _ => [] }

/-- `ZenWeaver.cs:17–80`: allowed iff `gold ≥ 125`.
    `BREATHING_TECHNIQUES`: lose 25 gold + add `ENLIGHTENMENT`;
    `EMOTIONAL_AWARENESS` (locked if `< 125`): remove 1 chosen card + lose 125 gold;
    `ARACHNID_ACUPUNCTURE` (locked if `< 250`): remove 2 chosen cards + lose 250 gold. -/
def zenWeaverEvent : EventSpec :=
  { id := "ZEN_WEAVER"
  , isShared := false
  , isAllowed := fun rs _ _ _ => rs.gold ≥ 125
  , options := fun page rs _ _ _ =>
      match page with
      | "INITIAL" =>
          let opt2 :=
            if rs.gold ≥ 125 then
              { optionId := "EMOTIONAL_AWARENESS", effects := [.removeChosenCards 1, .loseGold 125] }
            else
              { optionId := "LOCKED", isLocked := true }
          let opt3 :=
            if rs.gold ≥ 250 then
              { optionId := "ARACHNID_ACUPUNCTURE", effects := [.removeChosenCards 2, .loseGold 250] }
            else
              { optionId := "LOCKED", isLocked := true }
          [ { optionId := "BREATHING_TECHNIQUES", effects := [.loseGold 25, .addCard "ENLIGHTENMENT"] }
          , opt2
          , opt3 ]
      | _ => [] }

def hiveEventEntries : List (String × EventSpec) :=
  [ ("AMALGAMATOR", amalgamatorEvent)
  , ("BUGSLAYER", bugslayerEvent)
  , ("COLORFUL_PHILOSOPHERS", colorfulPhilosophersEvent)
  , ("COLOSSAL_FLOWER", colossalFlowerEvent)
  , ("FIELD_OF_MAN_SIZED_HOLES", fieldOfManSizedHolesEvent)
  , ("INFESTED_AUTOMATON", infestedAutomatonEvent)
  , ("LOST_WISP", lostWispEvent)
  , ("SPIRIT_GRAFTER", spiritGrafterEvent)
  , ("ZEN_WEAVER", zenWeaverEvent) ]

theorem hiveEventEntries_length : hiveEventEntries.length = 9 := rfl

theorem hiveEventEntries_nodup : (hiveEventEntries.map Prod.fst).Nodup := by
  decide

end Sts2Model.Content
