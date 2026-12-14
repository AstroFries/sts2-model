# `sts2_ideal` 开发者交接与续做路线图

本文档汇总当前仓库已完成的里程碑、精确行为覆盖快照、剩余可接力工作拆解（Tracks A–E）、不可违背的工程红线与标准验收命令，方便人类或 AI 贡献者直接接手推进。

- 原版规则真相源：本地反编译 C# 参考源码 `reference/sts2/`，基线锁定 **STS2 `v0.113.1` (`d09d48e5`)**（不可提交，详见 [README.md](../README.md#从本机安装重建-c-参考源码)）。
- 架构与核心抽象说明：见 [architecture.md](./architecture.md)；原版源码逐项溯源见 [traceability.md](./traceability.md)；Mod 建模指南见 [modder_guide.md](./modder_guide.md)；多 Agent Git 并行协作规约、任务卡清单与防过度防御/过度测试红线见 [collaboration.md](./collaboration.md)。

---

## 当前接力：Wave 9

**优先完成全解锁、所有幕与首领均已发现的标准 A10 和恐惧 A10，二者都覆盖单人及 2–4 人。** 目标是从种子和有序角色列表出发，按显式玩家选择推进并可核对状态，不是开发联机客户端。恐惧固定进阶 10，不能把所有 A10 局都视作恐惧。

| 阶段 | 已有能力与交付边界 |
|---|---|
| [9A 基线（PR #33）](https://github.com/EricTianC/sts2-model/pull/33) | `--seeded-start 05MF1ERX5VEU FOOL`：标准单人 A0，六角色、两种遗物袋、三幕队列；这是保留的实机回归，不是 A10 或地图见证。 |
| 9B-1 开局 | `--seeded-start FJCF0ZF4J1M1 --dread SILENT FOOL IRONCLAD`；换 `--a10` 可比较标准模式。输出截至三幕队列和末幕双首领抽取，未执行入幕钩子。 |
| 9B-2 至 9B-4 地图 | `--seeded-map 05MF1ERX5VEU 3 --dread SILENT FOOL IRONCLAD --path 3,0 2,1` 可预览末幕双首领地图和下一步。路线预览可独立于房间执行。路线预览不消耗房间游标。 |
| 9C-1 入幕与进房 | `SeededRun.begin` 进入首幕 Neow。`PartyRun.choose` 接受从零开始的席位和个人动作。`travelParty` 与 `PartyRun.sharedEvent` 接受完整的有序投票。`advancePartyAct` 消耗预先抽好的后续幕。 |
| 9C-2 队伍战斗 | `startPartyCombat` 消费当前遭遇或共享事件生成的敌人。`PartyBattle.act` 按席位执行至战斗胜负，支持独立暂停与逆序恢复。 |
| 9C-3 结算与终局 | 从 `PartyBattle.run` 和终态 `combat` 接入逐席结算。写回共享随机流、实例编号、队列计数与选择同步器，再接奖励、商店、休息、事件返回和跨幕。核对双首领和四组显式选择重放的账目及最终 RNG。 |

**接手顺序**：先看 [任务卡与依赖](./collaboration.md#wave-9) 和 [未合并 PR](https://github.com/EricTianC/sts2-model/pulls)，按依赖认领第一张未完成卡。`SeededRun.toExpedition`、`Run/Expedition.lean` 多处仍有单人或 A0 前提；`Mechanics/Dread.lean`、`Multiplayer/` 有独立原语，不代表种子到终局已接通。保留这些边界，逐项用原版依据替换，禁止只删守卫。下方 Tracks A–E 是历史和专题索引，不是当前优先级。

**远期 TODO（非主线）**：部分解锁、首局教程与发现进度；其余进阶组合、Blitz、每日挑战、自定义模式和修饰符；账号连胜与轮换选角、网络连接与断线恢复。更多实机样本、无头客户端与模型驱动的大规模对拍可后续扩展，不作为本轮接口约束或交付前置。

## 1. Wave 2C 验收基线

**Wave 7 已完成：8/8 位古神支持标准单人原生选项抽签**，详见 Track C。此前 Wave 4B-11 已覆盖 `316/316` 遗物与单人古神 `101/101`，Wave 5A–5G 已覆盖 `717/717` 卡牌、`114` 怪物与 `62/62` 普通/共享事件，Wave 6A–6D 已覆盖 `304/304` 能力。`lake test` 累计 `780` 项单元/见证与 `2,461` 条黄金向量，范围见 [collaboration.md](./collaboration.md)。以下里程碑和统计表记录 Wave 2C 截止时的基线。

已完成里程碑：
1. **五阶段架构重构**：四库单向分层（`Sts2Model` / `Sts2Proofs` / `Sts2Tests` / `Sts2Sim`）、Engine 与 Content 彻底分离、`EffectM` 一等续体单子、统一 `CardDef` + `InternalData` + `HashMap` O(1) `Registry`、`Run/` 收敛为 7 个通用模块、全量 2,459 条黄金回归向量纯 Lean 化。
2. **猎手（Silent）全路径打通**：Silent 全部卡牌与三幕 A0 通关局外主线（奖励池、商店报价、遗物袋、Pael / Nonupeipe 古神、Architect 终局）打通，[SilentVictoryFixture.lean](../Sts2Tests/Fixtures/SilentVictoryFixture.lean) 在 `lake test` 中稳定通过。
3. **Direction 4 Waves 1–4**：补齐跨角色共享战斗原语、RNG 选牌/球/附魔/消耗、能力驱动与自动出牌、全角色战斗生成池（卡牌/药水）与 `MAD_SCIENCE`，可执行 `CardDef` 覆盖提升至 **`707 / 717`**。
4. **Direction A（药水 100% 完备）**：补齐全部剩余 27 瓶药水实现 **`68 / 68`（100%）** 覆盖，新增 `PotionUsage`、`afterPreventingDeath`（`FAIRY_IN_A_BOTTLE` 自动防死）、`afterTakingExtraTurn` + `EXTRA_TURN_POWER`（`AMBERGRIS`）、可暂停/恢复药水选牌管线 `execUsePotionResumable` 及局外药水生成池/流（`ENTROPIC_BREW` + `nonCombatGenerationRng`）。
5. **Track C 收官（全 6 名可玩角色与初始遗物 100%）**：通用化 `CharacterPoolData` / `CharacterNativeUnlocks`，补齐 3 个缺失初始遗物（`CRACKED_CORE` / `DIVINE_RIGHT` / `SONG_BOW`）与 `Ironclad` / `Defect` / `Necrobinder` / `Regent` / `Fool` 全部起始配置、Epoch 解锁、遗物袋、奖励池与商店池，实现 **`6 / 6` 角色**与 **`6 / 6` 初始遗物**全覆盖及端到端 `Expedition` 验证。
6. **全职业遗物收官（`48 / 48` = 100%）**：新增核心引擎 `AfterCurrentHpChanged`、`AfterModifyingPowerAmountReceived`、`AfterDiedToDoom` 及 `Before/AfterSideTurnStartPile` 原语，补齐全部 16 个缺失职业遗物（`BRIMSTONE`、`PAPER_PHROG`、`RED_SKULL`、`RUINED_HELMET`、`PAPER_KRANE`、`POWER_CELL`、`SYMBIOTIC_VIRUS`、`BIG_HAT`、`BOOK_REPAIR_KNIFE`、`BOOKMARK` 显式登记、`UNDYING_SIGIL`、`FENCING_MANUAL`、`ORANGE_DOUGH`、`CONDUCTORS_BATON` + `CONDUCTORS_BATON_POWER`、`EXERCISE_MAT`、`OCARINA`），经 `allCharacterClassRelics_modeled` 纯内核证明并由 [ClassRelicTests.lean](../Sts2Tests/ClassRelicTests.lean) 全覆盖。
7. **Stage 1 Wave 1A（24 件纯战斗共享遗物，共享池 `75 / 118`）**：新增 `BeforePowerAmountChanged`、`AfterModifyingBlockAmount`、`AfterHandEmptied`、`AfterPlayerTurnStartPile` 及 `LizardTail` 延迟防死/手牌免费原语，补齐 `LIZARD_TAIL`、`ART_OF_WAR`、`HAPPY_FLOWER`、`CENTENNIAL_PUZZLE`、`MUMMIFIED_HAND`、`MERCURY_HOURGLASS`、`GREMLIN_HORN`、`BREAD`、`CANDELABRA`、`CHANDELIER`、`PENDULUM`、`RAINBOW_RING`、`SPARKLING_ROUGE`、`UNCEASING_TOP`、`UNSETTLING_LAMP`、`VAMBRACE`、`VERY_HOT_COCOA`、`MINIATURE_CANNON`、`MYSTIC_LIGHTER`、`BELLOWS`、`FESTIVE_POPPER`、`GAME_PIECE`、`PETRIFIED_TOAD`、`VEXING_PUZZLEBOX`，共 24 组行为测试位于 [SharedRelicWave1ATests.lean](../Sts2Tests/SharedRelicWave1ATests.lean)。
8. **Stage 1 Wave 1B（通用 `RunRelicBehavior` 分发层 + 25 件局外/混合共享遗物，共享池 `100 / 118`）**：新增纯内核/运行时 O(1) 的 [Hook/RunBehavior.lean](../Sts2Model/Hook/RunBehavior.lean) 与 [Content/Relics/Run.lean](../Sts2Model/Content/Relics/Run.lean)（`51` 项 `runRelicEntries`，零硬编码共享遗物 ID 于 `Sts2Model/Run/`），补齐 `AfterPotionDiscarded`、`AfterPlayerTurnStartChoice`、`upgradeRandomDrawCards`、商店 Courier 补货与双折扣乘法截断、精英房奖励与 `PRAYER_WHEEL`/`WHITE_STAR` 额外掉卡及可暂停 Turn-1 `beginCombatResumable`，全量实现 `MANGO`、`PEAR`、`STRAWBERRY`、`LEES_WAFFLE`、`LOOMING_FRUIT`、`OLD_COIN`、`POTION_BELT`、`ETERNAL_FEATHER`、`MEAL_TICKET`、`PLANISPHERE`、`REGAL_PILLOW`、`MEMBERSHIP_CARD`、`THE_COURIER`、`PRAYER_WHEEL`、`WHITE_STAR`、`VENERABLE_TEA_SET`、`BELT_BUCKLE`、`GORGET`、`SLING_OF_COURAGE`、`STONE_CRACKER`、`GHOST_SEED`、`PANTOGRAPH`、`STONE_CALENDAR`、`GAMBLING_CHIP`、`TOOLBOX`，共 25 组行为测试位于 [SharedRelicWave1BTests.lean](../Sts2Tests/SharedRelicWave1BTests.lean)。
9. **Stage 1 Wave 1C（最后 18 件共享遗物收官，共享池 `118 / 118` = 100%）**：补齐 `HookEffect.gainMaxHp`、`HookBehavior.{modifyGoldGained, afterGoldGained}` 与 `gainPlayerGoldWithHooks`（战斗内 `Fatal` 金币联动），扩展通用 `RunRelicBehavior`（`DeckEnchantment.royallyApproved`、`DeckSelection.shuffledRange`、`onDeckCardAdded`、问号房黑名单、自定义药水/选卡奖励、奇偶战斗计数与营火 `Lift`/`Dig`/多选项保留），实现最后 18 件共享遗物 `AMETHYST_AUBERGINE`、`BOOK_OF_FIVE_RINGS`、`BOWLER_HAT`、`CAULDRON`、`DINGY_RUG`、`DOLLYS_MIRROR`、`DRAGON_FRUIT`、`GIRYA`、`JUZU_BRACELET`、`LASTING_CANDY`、`LUCKY_FYSH`、`MINIATURE_TENT`、`ORRERY`、`ROYAL_STAMP`、`SHOVEL`、`TINY_MAILBOX`、`WAR_PAINT`、`WHETSTONE`（`151` 战斗钩子 + `69` 局外 `runRelicEntries`），经 `allSharedRelics_modeled` 纯内核核证并由 [SharedRelicWave1CTests.lean](../Sts2Tests/SharedRelicWave1CTests.lean) 18 组行为测试覆盖。
10. **Stage 2 Wave 2A（Overgrowth 6 项怪物能力 + 10 个普通/召唤怪物，怪物 `38 / 122`、能力 `161 / 304`）**：在核心层零 `Content` 导入下扩展 `MoveRepeatType` + `RandomBranchTarget` 动态分支选择、[Hook/Behavior.lean](../Sts2Model/Hook/Behavior.lean) 与 [CreatureCmd.lean](../Sts2Model/Command/CreatureCmd.lean) 复活/生怪/按宿主清理别能力原语（对齐 `wasRemovalPrevented` 与 `shouldOtherPowerBeRemovedOnDeath`），补齐 6 项 Overgrowth 能力（`TERRITORIAL_POWER`、`SLOW_POWER`、`RINGING_POWER`、`PLOW_POWER`、`INFESTED_POWER`、`ILLUSION_POWER`，`139` `powerEntries`）与 10 个 Overgrowth 普通/召唤怪物（`CROSSBOW_RUBY_RAIDER`、`FLYCONID`、`INKLET`、`LEAF_SLIME_M`、`LEAF_SLIME_S`、`MAWLER`、`SNAPPING_JAXFRUIT`、`TRACKER_RUBY_RAIDER`、`TWIG_SLIME_M`、`WRIGGLER`，`act1MonsterDefs` 增至 `24`），补齐 6 项形式化证明并由 [OvergrowthWave2ATests.lean](../Sts2Tests/OvergrowthWave2ATests.lean) 16 组行为测试覆盖。
11. **Stage 2 Wave 2B（Overgrowth 剩余 9 个普通/精英/Boss 怪物收官，Overgrowth `29 / 29` = 100%、总怪物 `47 / 122`）**：补齐 `CombatState`/`RunState` 的 `isDread` 独立标志、`EffectM.{isDreadMode, actorHasPower, spawnMonster}`、`SpawnMonsterSpec.shouldDisappearFromDoom`、`enterMonsterReviveState` 防连续复活死循环、`MINION_POWER` 自动挂 `ownerIsSecondaryEnemy`、`prepareEncounterEnemies` 槽位命名及 `CEREMONIAL_BEAST` Dread `RITUAL_POWER` 联动，完整实现 `BYGONE_EFFIGY`、`BYRDONIS`、`CEREMONIAL_BEAST`、`CUBEX_CONSTRUCT`、`EYE_WITH_TEETH`、`FOGMOG`、`KIN_FOLLOWER`、`KIN_PRIEST`、`PHROG_PARASITE` 并升级 `VANTOM` 的 Dread 与 `shouldDisappearFromDoom` 行为；经 `allOvergrowthMonsters_modeled` 纯内核核证 29/29 Overgrowth 全表，补齐 4 项 `Sts2Proofs` 定理并由 [OvergrowthWave2BTests.lean](../Sts2Tests/OvergrowthWave2BTests.lean) 14 组行为测试覆盖。
12. **Stage 2 Wave 2C（Overgrowth 全 22 遭遇与通用幕抽签引擎收官，Stage 2 Overgrowth `100%` 达成）**：在 `Core` 新增 `EncounterTag` (16 枚举)、`ModelId.{mkAct,mkEvent,mkAncientEvent,mkEncounter}`、纯内核 UTF-8 + `xxh64String`、`Rng.nextItem` 与 `Rng.forEncounter`；在 [Run/Rooms.lean](../Sts2Model/Run/Rooms.lean) 零 `Content` 依赖实现通用 `GrabBag`、`EncounterSpec`、`ActUnlockContext`、`ActRosterSpec`、`ActRoomSet`、`swapToOrCreateAtIndex`、`addWithoutRepeatingTags`、`generateActRooms`（含标签去重、多人/Blitz 房间数、首局教学序、Boss 发现序、Epoch 门控与 A10 Double Boss）及 `prepareSpawnEntries`；在 [Content/Encounters/Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) 实现全部 22 个 Overgrowth 遭遇（`4` Weak + `12` Regular + `3` Elite + `3` Boss，含随机变体与 Dread 缩放）及 `Expedition.startOvergrowthEncounter`；经 `overgrowthEncounters_nodup`、`overgrowthEncounterCounts`、`allOvergrowthEncounterMonsters_modeled`、`xxh64String_matches_native_rng_streams`（16 个原生 RNG 流全核证）与 `RoomInvariants` 7 项新定理纯内核证明，并由 [OvergrowthWave2CTests.lean](../Sts2Tests/OvergrowthWave2CTests.lean) 16 组行为测试全覆盖。

| 维度 | 静态目录 / 参考总数 | 当前已建模可执行数 | 入口文件 / 审计方式 |
|---|---:|---:|---|
| **Cards (`CardDef`)** | **717 / 717** | **707 / 717**（含 28 显式空 `OnPlay`；6 大角色池 + Colorless 100%） | `lake exe sts2sim --audit-card-programs` / [Cards/Verify.lean](../Sts2Model/Content/Cards/Verify.lean) |
| **Powers** | **304**（[Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean)） | **161 / 304**（`139` `powerEntries` 含 `EXTRA_TURN_POWER`、`CONDUCTORS_BATON_POWER` 与 Overgrowth 6 项 + `22` [Temporary.lean](../Sts2Model/Content/Powers/Temporary.lean)） | [Content/Registry.lean](../Sts2Model/Content/Registry.lean) / `Content/Powers/*` |
| **Relics** | **316**（[Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean)） | **151** 战斗钩子（`relicEntries`）+ **69** 局外 `runRelicEntries`（**`6/6` 初始遗物、`48/48` 全职业遗物与 `118/118` 共享遗物池 100%**，`allSharedRelics_modeled` 内核核证） | [Content/Registry.lean](../Sts2Model/Content/Registry.lean) · [Content/Relics/Run.lean](../Sts2Model/Content/Relics/Run.lean) |
| **Card / Ench / Monster / Potion Hooks** | — | `46` 卡牌钩子 · `6` 钩子附魔 · `1` 怪物钩子（`AEONGLASS`）· `1` 药水钩子（`FAIRY_IN_A_BOTTLE`） | [Cards/Hooks.lean](../Sts2Model/Content/Cards/Hooks.lean) · [Enchantments.lean](../Sts2Model/Content/Enchantments.lean) · [Monsters/Hooks.lean](../Sts2Model/Content/Monsters/Hooks.lean) · [Potions/Hooks.lean](../Sts2Model/Content/Potions/Hooks.lean) |
| **Potions** | **68**（[model_behavior_inventory.json](./model_behavior_inventory.json)） | **68 / 68 (100%)** `PotionDef`（`50` 通用 + `18` 角色，`allPotionDefs_length = 68`） | [Potions/Verify.lean](../Sts2Model/Content/Potions/Verify.lean) |
| **Monsters** | **122**（[model_behavior_inventory.json](./model_behavior_inventory.json)） | **47 / 122** `MonsterDef`（`allMonsterDefs_length = 47`，Act 1 Overgrowth **29 / 29 = 100%**，`allOvergrowthMonsters_modeled` 内核核证） | [Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean) |
| **Characters & Pools** | 6 角色 | **6 / 6 (100%)** 局外 `CharacterTemplate` / `CharacterPoolData`；**6 / 6** 战斗生成池 | [Characters/Verify.lean](../Sts2Model/Content/Characters/Verify.lean) · [CombatPools.lean](../Sts2Model/Content/CombatPools.lean) |
| **Encounters & Ancients** | Act 1 Overgrowth **22** 遭遇 | **22 / 22 (100%)** Overgrowth 遭遇 + `overgrowthActSpec` 幕抽签 · **2** 古神（`PAEL` / `NONUPEIPE`）· **7** 幕 1–3 遭遇构造 | [Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) · [Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean) · [Acts.lean](../Sts2Model/Content/Encounters/Acts.lean) |
| **Hooks / Proofs / Tests** | **154** 钩子 | **10** 证明模块 · **340** 单元/见证 · **5 域 19 族 2,460** 黄金向量 | [Sts2Proofs.lean](../Sts2Proofs.lean) · [Sts2Tests.lean](../Sts2Tests.lean) · [Corpus.lean](../Sts2Tests/Corpus.lean) |

**717 张卡牌分池现状**（`707 / 717`）：
- `Ironclad` `90/90` · `Silent` `91/91` · `Defect` `91/91` · `Necrobinder` `91/91` · `Regent` `91/91` · `Fool` `90/90` · `Colorless` `66/66`
- `Tokens` `34/39` · `Special` `63/68`

---

## 2. 接力工作拆解（Tracks A–E）

### Track A — 四个幕选项的怪物、遭遇与幕抽签已覆盖
- **药水（68/68 已完成 100%）**：[Common.lean](../Sts2Model/Content/Potions/Common.lean)（50）与 [Character.lean](../Sts2Model/Content/Potions/Character.lean)（18）已全量覆盖并经 [Potions/Verify.lean](../Sts2Model/Content/Potions/Verify.lean) 纯内核 `Nodup` 核证；`FAIRY_IN_A_BOTTLE` 钩子位于 [Potions/Hooks.lean](../Sts2Model/Content/Potions/Hooks.lean)。
- **四幕进度与防冲突并行拆解**：
  - **Act 1A `Overgrowth`**：`29/29` 怪物（[Act1.lean](../Sts2Model/Content/Monsters/Act1.lean)）与 `22/22` 遭遇及 `overgrowthActSpec` 抽签（[Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean)）已 **100% 完成**。
  - **Act 1B `Underdocks`**：22 只怪物与 [20 个遭遇及幕抽签](../Sts2Model/Content/Encounters/Underdocks.lean) 已覆盖。
  - **Act 2 `Hive`**：26 只怪物与 [20 个遭遇及幕抽签](../Sts2Model/Content/Encounters/Hive.lean) 已覆盖，Knowledge Demon 的 5 张选择牌已接入。
  - **Act 3 `Glory`**：27 只怪物与 [18 个遭遇及幕抽签](../Sts2Model/Content/Encounters/Glory.lean) 已覆盖。`gloryEncounterRoster_exact` 与 `gloryRosterIds` 双向核对。`Expedition.startGloryEncounter` 仅启动单人战斗；多人房间数与 Blitz 在 `generateActRooms` 处理。古神抽签只选 ID，不表示其选项和遗物已实现。
  - 完整多 Agent 并行认领表、文件所有权矩阵与 Codex / GPT 任务卡派发模板见 [collaboration.md](./collaboration.md)。

### Track B — 补齐剩余事件/古神遗物与能力
- **Wave 4B-1**：[20 件可领取遗物](../Sts2Model/Content/Relics/Run.lean)，含 14 件事件遗物和 6 件古神遗物。Snecko Eye、Throwing Axe 复用既有战斗钩子，其他 18 件首次注册。`relicEntries` 170 项、`runRelicEntries` 98 项，去重 219/316；古神可领取共 25 件。见 [16 项回归](../Sts2Tests/EventRelicWave4B1Tests.lean)。
- **Wave 4B-2**：新增 18 件可领取遗物（10 古神、8 事件），11 个新 ID。`relicEntries` 170 项、`runRelicEntries` 116 项，去重 230/316；古神可领取 35 件。永久牌升级、移除、拾取伤害与营火结算见 [16 项回归](../Sts2Tests/EventRelicWave4B2Tests.lean)。
- **Wave 4B-3**：新增 16 件可领取遗物（10 古神、6 事件），11 个新 ID。战斗 171 项、局外 131 项，去重 241/316；古神可领取 45 件。固定加牌、诅咒和复制联动见 [16 项回归](../Sts2Tests/EventRelicWave4B3Tests.lean)。
- **Wave 4B-4**：新增 15 个遗物 ID（10 古神、5 事件）。战斗 176 项、局外 146 项，去重 256/316；古神可领取 55 件。见 [12 项奖励与拾取回归](../Sts2Tests/EventRelicWave4B4Tests.lean) 和 [4 项战斗回归](../Sts2Tests/EventRelicWave4B4CombatTests.lean)。
- **Wave 4B-5** 新增 15 个遗物 ID，含 8 件古神遗物、3 件战斗遗物和 4 件继承空钩子的遗物。战斗 179 项、局外 161 项，去重 271/316，古神可领取 63 件。见 [15 项行为回归](../Sts2Tests/EventRelicWave4B5Tests.lean)。玩家初始化须带独立的 `Transformations` 流。直接选牌使用 `chooseRelicCard`，传入从 0 开始的下标或用 `none` 跳过。
- **Wave 4B-6** 新增 18 个古神/事件遗物 ID（16 件古神 + 2 件事件）并补齐 Touch of Orobas 所需的 4 件升级起始遗物局外条目。战斗 185 项、局外 183 项，去重 `289/316`（尚余 27 件），古神可领取 `79` 件。见 [12 项局外/拾取回归](../Sts2Tests/EventRelicWave4B6Tests.lean) 与 [6 项战斗行为回归](../Sts2Tests/EventRelicWave4B6CombatTests.lean)。
- **Wave 4B-7** 新增 10 件古神遗物。战斗 189、局外 193，去重 `299/316`，古神可领取 `89` 件；Guilty 已接入战后移除。见 [8 项局外回归](../Sts2Tests/EventRelicWave4B7Tests.lean) 与 [5 项战斗回归](../Sts2Tests/EventRelicWave4B7CombatTests.lean)。[PaelFixture](../Sts2Tests/Fixtures/PaelFixture.lean) 的未支持领取负例现为 `PAELS_LEGION`，不是 `PAELS_FLESH`。
- **Wave 4B-8** 新增 6 件古神遗物。战斗 189、局外 292，去重 `305/316`，古神可领取 `95` 件。局外补登了 93 件已有战斗钩子且继承空拾取的普通掉落遗物。见 [9 项奖励与回放回归](../Sts2Tests/EventRelicWave4B8Tests.lean)、[2 项 Dowsing 回归](../Sts2Tests/EventRelicWave4B8QuestTests.lean) 和 [2 项 Pael’s Tooth 回归](../Sts2Tests/EventRelicWave4B8ToothTests.lean)。
- **Wave 4B-9** 新增黄金罗盘、毛皮大衣与多人卷轴。战斗 190、局外 295，去重 `308/316`，单人古神可领取 97 件。见 [8 项回归](../Sts2Tests/EventRelicWave4B9Tests.lean)。
- **Wave 4B-10** 新增领主阳伞，补齐商店池领取。战斗 190、局外 309，去重 `309/316`，单人古神可领取 98 件。见 [8 项回归](../Sts2Tests/EventRelicWave4B10Tests.lean)。
- **Wave 4B-11** 收官最后 7 件事件/古神遗物（回合自动出牌组 `HISTORY_COURSE`、`PAELS_EYE`、`WHISPERING_EARRING`，宠物组 `BYRDPIP`、`BYRDINE`、`WUPPY`、`PAELS_LEGION`）及 2 项配套能力（`WUPPYS_LOYALTY_POWER`、`GOD_BYRD_POWER`）。战斗 `197` 项、局外 `316` 项，去重 **`316/316`（100%）** 经 `runRelicEntries_count`、`allCatalogRelics_perm` 与 `allCatalogRelics_modeled` 纯内核核证，单人古神可领取 **`101/101`（100%）**（另含多人 `MASSIVE_SCROLL`）；[PaelFixture](../Sts2Tests/Fixtures/PaelFixture.lean) 未支持负例已迁至非法附加选牌并保持 `Sts2Tests/Data/run.tsv` 零改动。见 [10 项端到端回归](../Sts2Tests/EventRelicWave4B11Tests.lean)。
- **能力（Powers）— Wave 6A–6D 全面收官（`304 / 304` = 100%）**：
  - **Wave 6A**：在核心层（零 `Content` 导入）补齐 Wave 6 全部正交引擎原语（状态/延迟队列 `pendingPowerReactions` / `drainPowerReactions`、战后奖励累积 `extraGoldRewards` / `extraCardRemovalCount`、`BeforeCardGenerated` / `AfterBlockGained` / `AfterOrbChanneled` / `AfterTurnEnd` / `AfterShuffle` 等钩子扩展及 `Sts2Proofs` 5 项新不变量定理），补齐 [Powers/Wave6Core.lean](../Sts2Model/Content/Powers/Wave6Core.lean) 38 项核心/属性/领域能力与 `CRUELTY_POWER` / `DEBILITATE_POWER` 易伤虚弱缩放（[14 项回归](../Sts2Tests/PowerWave6ATests.lean)，累计 `244 / 304`）。
  - **Wave 6B**：补齐 [Powers/Wave6Combat.lean](../Sts2Model/Content/Powers/Wave6Combat.lean) 23 项战斗反应、多人承伤/协作与战后奖励能力（含 `ROYALTIES` / `FORBIDDEN_GRIMOIRE` 接入 `Expedition` 战后领取，[14 项回归](../Sts2Tests/PowerWave6BTests.lean)，累计 `267 / 304`）。
  - **Wave 6C**：补齐 [Powers/Wave6CardFlow.lean](../Sts2Model/Content/Powers/Wave6CardFlow.lean) 24 项牌流、改费与抽牌触发能力并移除 `TANGLED_POWER` 旧守卫（[14 项回归](../Sts2Tests/PowerWave6CTests.lean)，累计 `291 / 304`）。
  - **Wave 6D**：补齐 [Powers/Wave6Pools.lean](../Sts2Model/Content/Powers/Wave6Pools.lean) 最后 13 项池生成、变形与交互选牌能力并移除 `SOULBOUND_POWER` 旧守卫（[13 项回归](../Sts2Tests/PowerWave6DTests.lean)）。[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 以无闭包纯字符串 ID 列表 + 结构递归 O(N log N) 归并排序在纯内核中证明 `powerEntries_length`（`282`）、`allCatalogPowers_perm`、`powerEntries_nodup` 与 `allCatalogPowers_modeled`（**`304 / 304` = 100%**，`282` 项 `powerEntries` + `22` 项 [Temporary.lean](../Sts2Model/Content/Powers/Temporary.lean)，零 `native_decide`）。
- **遗物（Relics）**：战斗遗物钩子放在 `Content/Relics/{Opening,Combat,CardFlow}.lean` 与 `Content/Registry.lean` `poolRelicEntries`（`relicEntries_nodup` 已使用 `nodup_of_sortStr`）；局外遗物策略统一注册在 [Content/Relics/Run.lean](../Sts2Model/Content/Relics/Run.lean) 并经由 [Hook/RunBehavior.lean](../Sts2Model/Hook/RunBehavior.lean) 与 [Run/Acquisition.lean](../Sts2Model/Run/Acquisition.lean) / [Run/Rooms.lean](../Sts2Model/Run/Rooms.lean) 通用派发。全 6 名角色 48 个职业遗物、6 个初始遗物及 **118 个共享遗物池已 100% 完备**（均经纯内核定理核证），后续仅余事件/古神池外专属遗物。
  - **已知有意守卫**：[Run/Expedition.lean](../Sts2Model/Run/Expedition.lean) 对尚未建模的 `SOZU` 药水禁令保留显式拒收守卫，并在 [OvergrowthFixture.lean](../Sts2Tests/Fixtures/OvergrowthFixture.lean) 有回归断言；`BELT_BUCKLE` 已在 Wave 1B 完整建模并移除旧守卫。

### Track C — 更多古神与事件（全 6 名角色局外模板已 6/6 完成 100%）
- 6 个角色的**战斗内生成池**（[CombatPools.lean](../Sts2Model/Content/CombatPools.lean)）与**局外角色模板 / 解锁 / 遗物袋 / 商店报价池**（[Ironclad.lean](../Sts2Model/Content/Characters/Ironclad.lean)、[Silent.lean](../Sts2Model/Content/Characters/Silent.lean)、[Defect.lean](../Sts2Model/Content/Characters/Defect.lean)、[Necrobinder.lean](../Sts2Model/Content/Characters/Necrobinder.lean)、[Regent.lean](../Sts2Model/Content/Characters/Regent.lean)、[Fool.lean](../Sts2Model/Content/Characters/Fool.lean)，经 [Verify.lean](../Sts2Model/Content/Characters/Verify.lean) 内核核证）已全部 100% 就绪。
- **Wave 4A**：[八位古神](../Sts2Model/Content/Encounters/Ancients.lean)均可经 `Expedition.enterResolvedAncient` 校验标准单人已解析选项。新增 13 件可领取遗物：Neow（Booming Conch、Golden Pearl、Nutritious Oyster、Silken Tress、Silver Crucible），Darv（Runic Pyramid、二幕限定 Ectoplasm），Orobas（Radiant Pearl），Tezcatara（Very Hot Cocoa），Tanx（Sai、Spiked Gauntlets、Tri-Boomerang），Vakuu（Fiddle）。加上 Pael、Nonupeipe 共 19 件。当时尚未覆盖所有拾取效果或事件选项 RNG；不支持的选择显式报错。新增行为见 [13 项回归](../Sts2Tests/AncientWave4ATests.lean)。

- **Wave 7**：`Expedition.enterNativeAncient rooms` 直接接收幕房间表，按独立事件种子抽取显示槽并接入 Wave 4 的领取流程。已有选项的回放继续使用 `enterResolvedAncient`。见 [11 项固定种子回归](../Sts2Tests/AncientWave7Tests.lean)。自定义局的 16 个修改器不在本波范围内。

### Track D — 最后 3 张任务牌（`717 / 717` = 100% 已完成）

- **Wave 5A 已收官**：在核心层（零 `Content` 导入）新增通用 `EventSpec` / `EventOptionSpec` / `EventEffect` / `EventCombatLaunch`、`ActRoomSet.{eventRng,modifyNextEvent,pullNextEvent}`、`Expedition.{enterEvent,chooseEventOption,restHatch,openTreasureChest,enterNextActEvent}` 与 `ExpeditionEncounter.extraRewards`；补齐 [Cards/Special.lean](../Sts2Model/Content/Cards/Special.lean) 最后 3 张任务牌 `BYRDONIS_EGG`、`LANTERN_KEY`、`SPOILS_MAP`、事件怪物 `MYSTERIOUS_KNIGHT`（总怪物 `110`）与 [Events/Quests.lean](../Sts2Model/Content/Events/Quests.lean) 4 个任务事件（`BYRDONIS_NEST`、`THE_LANTERN_KEY`、`WAR_HISTORIAN_REPY`、`THE_LEGENDS_WERE_TRUE`）。
- 全量 **`717 / 717`（100%）** 原版卡牌均已具备可执行 `onPlay` 并经 [Cards/Verify.lean](../Sts2Model/Content/Cards/Verify.lean) 纯内核定理 `allCardDefs_allModeled` 与 `allCardDefs_modeled_length` 核证；[RoomInvariants.lean](../Sts2Proofs/RoomInvariants.lean) 新增 4 项纯内核不变量定理，[EventQuestWave5ATests.lean](../Sts2Tests/EventQuestWave5ATests.lean) 覆盖 12 项端到端回归。
- **Wave 5B 已收官（Act 1 Overgrowth 全部 `13 / 13` = 100% 事件全覆盖）**：在核心层（零 `Content` 导入）扩展 `EventSpec.calculateVars` / `isAllowed(..., hasAvailableRelics)` / `EventOptionSpec.isLocked`、事件 `Rng` 跨效果与跨页推进、`Dec.ofFloat32` / `Rng.nextFloatRange`、`DeckEnchantment.{sown,slither}`、`RelicGrabBag.hasAvailableRelics` 与 10 项正交 `EventEffect`（`gainGoldDec`、`loseAllGold`、`loseMaxHpOrKill`、`mimicRestSiteHeal`、`removeChosenCards`、`upgradeChosenCards`、`upgradeRandomDeckCard`、`transformChosenCardsRandom`、`transformChosenBasicTo`、`enchantChosenCards`、`pullAndObtainRelic`）；补齐 [Events/Overgrowth.lean](../Sts2Model/Content/Events/Overgrowth.lean) 全部 12 个剩余 Overgrowth 事件（`AROMA_OF_CHAOS`、`DENSE_VEGETATION` + 4× `WRIGGLER` 事件战、`JUNGLE_MAZE_ADVENTURE`、`LUMINOUS_CHOIR`、`MORPHIC_GROVE`、`SAPPHIRE_SEED`、`SUNKEN_STATUE`、`TABLET_OF_TRUTH`、`UNREST_SITE`、`WELLSPRING`、`WHISPERING_HOLLOW`、`WOOD_CARVINGS`）与 [Enchantments.lean](../Sts2Model/Content/Enchantments.lean) `SLITHER` 抽牌改费钩子；经 `allOvergrowthEvents_modeled`、`vanillaEventEntries_nodup`（共 16 事件）及 4 项新引擎不变量纯内核证明，并由 [EventOvergrowthWave5BTests.lean](../Sts2Tests/EventOvergrowthWave5BTests.lean) 14 项端到端回归覆盖。
- **Wave 5C 已收官（Act 1B Underdocks 全部 `12 / 12` = 100% 事件全覆盖）**：在核心层（零 `Content` 导入）新增 `DeckEnchantment.{spiral,steady}`、`EventOptionSpec.postVars`（有状态多轮事件变迁）、`EventCombatMember.startingHpReduction`、`EventCombatLaunch.extraRunRewards` / `Expedition.extraRewardSpecs`、`obtainRelicWithData` 与 5 项正交 `EventEffect`（`offerSpecificPotion`、`addRandomCard`、`obtainRandomRelic`、`obtainRelicWithData`、`addGeneratedRewardCard`）；补齐 [Events/Underdocks.lean](../Sts2Model/Content/Events/Underdocks.lean) 全部 11 个剩余 Underdocks 事件（`ABYSSAL_BATHS`、`DOORS_OF_LIGHT_AND_DARK`、`DROWNING_BEACON`、`ENDLESS_CONVEYOR`、`PUNCH_OFF` + 双 `PUNCH_CONSTRUCT` 事件战、`SPIRALING_WHIRLPOOL`、`SUNKEN_TREASURY`、`TRASH_HEAP`、`WATERFALL_OF_OBVIOUS_SECRETS`、`WATERLOGGED_SCRIPTORIUM`、`WUPPY_IN_TROUBLE`）；经 `allUnderdocksEvents_modeled`、`vanillaEventEntries_nodup`（共 27 事件）及 `spiral_requires_basic_strike_or_defend` / `steady_adds_retain_keyword` 纯内核证明，并由 [EventUnderdocksWave5CTests.lean](../Sts2Tests/EventUnderdocksWave5CTests.lean) 12 项端到端回归覆盖。
- **Wave 5D 已收官（Act 2 Hive 全部 `10 / 10` = 100% 事件全覆盖 + Wave 5 全套剩余核心原语收口）**：在核心层一次性补齐覆盖 Hive / Glory / Shared 全部剩余事件的最小正交原语（`DeckEnchantment.{perfectFit,soulsPower,vigorous,corrupted}`、`applyPerfectFitShuffleOrder` 非初始洗牌置顶、`HookEffect.escapeCreature`、[Run/CrystalSphere.lean](../Sts2Model/Run/CrystalSphere.lean) 纯状态机、`RelicGrabBag.pullFromFrontMatching`、事件战斗恢复与 `EventInitAction` / `EventEffect` 全集）；补齐 [Events/Hive.lean](../Sts2Model/Content/Events/Hive.lean) 全部 9 个剩余 Hive 事件（`AMALGAMATOR`、`BUGSLAYER`、`COLORFUL_PHILOSOPHERS`、`COLOSSAL_FLOWER`、`FIELD_OF_MAN_SIZED_HOLES`、`INFESTED_AUTOMATON`、`LOST_WISP`、`SPIRIT_GRAFTER`、`ZEN_WEAVER`）；经 `allHiveEvents_modeled`、`vanillaEventEntries_nodup`（共 36 事件）及 4 项新 `RoomInvariants` 定理纯内核证明，并由 [EventHiveWave5DTests.lean](../Sts2Tests/EventHiveWave5DTests.lean) 10 项端到端回归覆盖。
- **Wave 5E 已收官（Act 3 Glory 全部 `9 / 9` = 100% 事件全覆盖，四幕专属事件全部 100%）**：补齐 `BATTLE_FRIEND_V1/V2/V3`（总怪物 `113`）、`BATTLEWORN_DUMMY_TIME_LIMIT_POWER`（3 回合倒计时逃跑）与 [Events/Glory.lean](../Sts2Model/Content/Events/Glory.lean) 全部 9 个 Glory 事件（`BATTLEWORN_DUMMY`、`GRAVE_OF_THE_FORGOTTEN`、`HUNGRY_FOR_MUSHROOMS`、`REFLECTIONS`、`ROUND_TEA_PARTY`、`SHRINE_OF_THE_WARLORD`、`THERMAE_NONUPEIPE`、`TINKER_TIME`、`TRIAL`）；[Encounters/Glory.lean](../Sts2Model/Content/Encounters/Glory.lean) 经 `allGloryEvents_modeled` 纯内核核证 Glory 全部 **`9 / 9`（100%）** 事件完备，[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 累计 `45` 事件经 `vanillaEventEntries_nodup` 核证；修复 `startEncounter` 在 `shouldGiveRewards := false` 时跳过标准奖励校验；并由 [EventGloryWave5ETests.lean](../Sts2Tests/EventGloryWave5ETests.lean) 11 项端到端回归覆盖。
- **Wave 5F 已收官（Shared Pool Part 1 全部 `9` 事件，累计 `54 / 62` 事件）**：将 `EventEffect.offerSpecificPotion` 泛化为支持同屏数量 `count`（对齐 `PotionCourier.cs:38–43` 单屏 3× `FOUL_POTION`），补齐 [Events/SharedA.lean](../Sts2Model/Content/Events/SharedA.lean) 全部 9 个共享事件（`BRAIN_LEECH`、`DOLL_ROOM`、`MUSEUM_OF_TORTURE`、`POTION_COURIER`、`ROOM_FULL_OF_CHEESE`、`SELF_HELP_BOOK`、`SYMBIOTE`、`TEA_MASTER`、`THIS_OR_THAT`）；[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 累计 `54` 事件经 `vanillaEventEntries_nodup` 核证；并由 [EventSharedWave5FTests.lean](../Sts2Tests/EventSharedWave5FTests.lean) 10 项端到端回归覆盖。
- **Wave 5G 已收官（Shared Pool Part 2 最终 `8` 事件 → `19/19` Shared = 100%，全量 `62/62` = 100% 原版普通与共享事件全面收官）**：补齐 `FAKE_MERCHANT_MONSTER`（`allMonsterDefs_length = 114`，含 `ENRAGE_MOVE` 3 回合冷却）与 [Events/SharedB.lean](../Sts2Model/Content/Events/SharedB.lean) 最终 8 个共享事件（`CRYSTAL_SPHERE`、`FAKE_MERCHANT`、`RANWID_THE_ELDER`、`RELIC_TRADER`、`SLIPPERY_BRIDGE`、`STONE_OF_ALL_TIME`、`THE_FUTURE_OF_POTIONS`、`WELCOME_TO_WONGOS`）；[Encounters/Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) 经 `allSharedEvents_modeled` 纯内核核证全部 19 个共享事件完备，[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 经 `vanillaEventEntries_length = 62` 与 `vanillaEventEntries_nodup` 核证全量 62 事件互异完备；并由 [EventSharedWave5GTests.lean](../Sts2Tests/EventSharedWave5GTests.lean) 11 项端到端回归覆盖（累计 **697/697** 单元/见证 + **2,461/2,461** 黄金向量）。

### Track E — 形式化证明补充与游戏版本追赶
- **Wave 8（单步差分工具）**：见 [运行与结果说明](../contrib/README.md#wave-8单步出牌差分)。以本地标准单人 `full_recorder.v1` 的普通出牌为单位，独立执行动作并报告字段差异。大规模采样、整局连续回放与自动游戏不在本波范围。工具不计入 `lake test` 的覆盖统计。
- **证明补充**：为新增引擎原语、状态转换不变量或队列/回放约束在 `Sts2Proofs/` 补齐定理，并用 `#print axioms` 核验仅依赖标准公理。
- **游戏版本更新**：当 STS2 发布新补丁时，先用 [scripts/decompile_reference.py](../scripts/decompile_reference.py) 重建新 `reference/sts2/`，再用 `tools/Sts2VersionAudit` 执行 `--inventory` 与 `--diff` 精准定位变动类与钩子签名。

---

## 3. 接手必守工程红线与避坑清单

1. **四库单向分层隔离**：`Sts2Model/{Core,Model,Hook,Command,Mechanics,Multiplayer,Combat,Replay,Run}/` **严禁** `import Sts2Model.Content.*`；`Replay/` **严禁**导入 `Run/`；`Run/` 不硬编码具体角色或古神；新增内容文件须同步在 [Sts2Model.lean](../Sts2Model.lean)（或测试/证明伞形文件）导出。
2. **可信核（TCB）底线**：纯 Lean `v4.36.0`（`Std`），零 `Mathlib`，零 `sorry` / `axiom` / `native_decide`，零构建警告；`fnv1aString` 保持纯内核可归约。
3. **严格隔离 RNG 流**：战斗与局外严格区分 `combatCardGenerationRng`、`combatPotionGenerationRng`、`combatEnergyCostsRng`、`combatCardSelectionRng`、`shuffle`、`combatTargets` 等独立流，缺流严格返回错误，绝不回退或复用其他流。
4. **回归失败不退让**：若 `lake test` 单元/见证或黄金向量失败，必须回到 `reference/sts2/` 核对原版 C# 行为并修复真实语义偏差，严禁篡改 `Sts2Tests/Data/*.tsv` 黄金预期或放宽断言。
5. **保密与忽略边界**：`reference/`、`sts2.zip`、`.lake/`、`.agent_works/` 与 `.NET` `bin/`/`obj/` 均为本地目录，**严禁提交到 Git**。

---

## 4. 接手标准验收命令

```bash
# 1. 全量编译（须 0 errors / 0 warnings）
lake build
lake build sts2test

# 2. 运行 780 项单元/见证测试 + 5 域 2,461 条黄金回归向量
lake test

# 3. 核验零 sorry / axiom / native_decide（不应有实际代码命中）
rg -n '(\baxiom\b|\bnative_decide\b|by\s+sorry|:=\s*sorry)' Sts2Model Sts2Proofs Sts2Tests Sts2Sim

# 4. 核验核心引擎未反向导入 Content
rg -n 'import Sts2Model\.Content' Sts2Model/Core Sts2Model/Model Sts2Model/Hook Sts2Model/Command Sts2Model/Mechanics Sts2Model/Multiplayer Sts2Model/Combat Sts2Model/Replay Sts2Model/Run

# 5. 审计 717 张卡牌 OnPlay 覆盖并导出/校验外部 JSON Trace
lake exe sts2sim --audit-card-programs
mkdir -p .agent_works
lake exe sts2sim --export-sample-trace .agent_works/sample_trace.json
lake exe sts2sim --inspect .agent_works/sample_trace.json --verify --viewer 2 --seek 2

# 6. 原生存档只读审计回归 & Roslyn 版本行为审计（可选，依赖本地 reference/sts2/）
uv run python scripts/test_run_history_audit.py
uv run python scripts/test_act_map_audit.py
dotnet build tools/Sts2VersionAudit/Sts2VersionAudit.csproj --nologo
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --diff docs/model_behavior_inventory.json docs/model_behavior_inventory.json
```
