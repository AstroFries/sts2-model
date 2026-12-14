# `sts2_ideal` 架构与扩展指南（v0.2.0）

本文档说明经过五阶段架构重构后的纯 Lean 4.36.0（零 `Mathlib`、零 `sorry`/`axiom`/`native_decide`）核心代码组织、单向分层边界、`EffectM` / `InternalData` / `CardDef` 核心抽象以及新增游戏内容的标准流程。

---

## 1. 四库分离与严格单向分层

`Content.Encounters.SeededRun` 按席位保存玩家、个人遗物袋和 `PlayerRngSet`。`act_selection` 独立决定首幕；`UpFront` 依次处理一次共享袋、每席个人袋、共享古神、三幕队列和 A10 末幕第二首领。恐惧与标准 A10 在入幕前共享这套顺序。`SeededRun.toExpedition` 暂只接收单人 A0 与外部地图，不把多人压缩成单人；通用 `Run` 层不依赖原版目录。

[lakefile.toml](../lakefile.toml) 将仓库划分为四个职责隔离的 Lake 构建目标：

| Lake 目标 | 类型 | 职责与依赖边界 |
|---|---|---|
| `Sts2Model` | `lean_lib` | 核心规则引擎 + 局外状态机 + 原版静态/行为内容库（零 `Sts2Proofs` / `Sts2Tests` / `Sts2Sim` / `contrib/` 导入） |
| `Sts2Proofs` | `lean_lib` | 10 个独立形式化证明模块（单向依赖 `Sts2Model`，不参与运行时体积） |
| `Sts2Tests` / `sts2test` | `lean_lib` / `testDriver` | `lake test` 一键执行 780 项 Lean 单元/见证测试 + 5 域 2,461 条黄金回归向量（`Sts2Tests/Data/*.tsv`） |
| `Sts2Sim` / `sts2sim` | `lean_lib` / `lean_exe` | 极简 CLI：卡牌程序覆盖审计、样例 Trace 导出与 `--inspect --verify`、只读原生 `.run`/`.save` 审计 |

严格无环依赖顺序如下：

```mermaid
flowchart TD
    Core["Core (Dec / Enums / Ids / Rng / SortedList)"]
    Model["Model (Cost / Card / Power / Creature / Orb / Player / State / History / InternalData)"]
    Hook["Hook (Registry · Behavior · RunBehavior · Pipeline · ModHelper)"]
    Command["Command (Attack / Creature / Card / Power / Orb / Player / Osty / Arrow / HookEffects)"]
    Mechanics["Mechanics (Orbs / Necrobinder / Regent / Fool / Melody / Dread)"]
    Multiplayer["Multiplayer (ActionQueueSet · PlayerChoiceSynchronizer)"]
    Combat["Combat (EffectM · CardExec · GameAction · MonsterAI · TurnLoop)"]
    Replay["Replay (Timeline · TraceCodec/{Wire,Encode,Decode,Verify})"]
    Run["Run (Map · Odds · Rewards · Merchant · Acquisition · Rooms · CrystalSphere · Expedition)"]
    Content["Content (Cards/* · Powers/* · Relics/* · Potions/* · Monsters/* · Characters/* · Events/* · Encounters/* · CombatPools · Registry)"]
    Proofs["Sts2Proofs (10 个独立证明模块)"]
    Tests["Sts2Tests (5 域 780 单元/见证 + 2,461 黄金向量)"]
    CLI["Sts2Sim (sts2sim 极简 CLI)"]

    Core --> Model --> Hook --> Command --> Mechanics --> Combat
    Command --> Multiplayer --> Combat
    Combat --> Replay
    Combat --> Run
    Model --> Content
    Hook --> Content
    Command --> Content
    Combat --> Content
    Run --> Content
    Content --> Proofs
    Content --> Tests
    Content --> CLI
    Replay --> CLI
    Run --> CLI
```

关键隔离红线：
- **Engine 与 Content 彻底分离**：`Core`、`Model`、`Hook`、`Command`、`Mechanics`、`Multiplayer`、`Combat`、`Replay`、`Run` 一律不得 `import Sts2Model.Content.*`；新增或修改单张卡/遗物/能力/角色仅重编 `Content/` 对应小文件与 `Registry.lean`。
- **`Run` 与具体角色/幕解耦**：`Sts2Model/Run/` 仅含 7 个通用模块（[Map.lean](../Sts2Model/Run/Map.lean)、[Odds.lean](../Sts2Model/Run/Odds.lean)、[Rewards.lean](../Sts2Model/Run/Rewards.lean)、[Merchant.lean](../Sts2Model/Run/Merchant.lean)、[Acquisition.lean](../Sts2Model/Run/Acquisition.lean)、[Rooms.lean](../Sts2Model/Run/Rooms.lean) 含 `GrabBag` / `ActRosterSpec` / `ActRoomSet` / `generateActRooms` / `prepareSpawnEntries`、[Expedition.lean](../Sts2Model/Run/Expedition.lean)），不含猎手、Overgrowth、Pael 或 Nonupeipe 等特定内容。
- **`Replay` 与 `Run` 解耦**：`Sts2Model/Replay/` 不依赖 `Sts2Model/Run/`。

---

## 2. 四大核心抽象设计

1. **统一键有序私有状态 `InternalData`**（[Sts2Model/Model/InternalData.lean](../Sts2Model/Model/InternalData.lean)）
   - `PowerInstance`、`RelicInstance`、`CardInstance` 仅保留原版通用基类字段，各具体实体的私有状态（如 `ImpaledArrows`、计数器、触发标志、局内状态）统一由按键字典序去重维护的 `InternalData` 存取。
   - 新增带私有状态的原版或 Mod 实体无需改动 `Model/` 或 `TraceCodec/`，并保持 `DecidableEq`、JSON 往返与 64 位 FNV-1a 校验和规范唯一。

2. **一等续体单子 `EffectM`**（[Sts2Model/Combat/EffectM.lean](../Sts2Model/Combat/EffectM.lean)）
   - 用正交底层原语 `CombatStep`（伤害、格挡、能力、抽弃消耗、资源、充能球、Osty、Fool 箭矢、`autoPlayTop`、`awaitChoice`）与续体单子 `EffectM` 表达全部卡牌、药水与怪物招式。
   - 选牌暂停点统一为 `awaitChoice`，纯数据 `ChoiceMeta` 与运行态续体分层，`seek` / `forkTimeline` 通过重演保持严格确定性与关键帧等价。

3. **五合一 `CardDef` 与 717 全量造牌**（[Sts2Model/Content/Types.lean](../Sts2Model/Content/Types.lean)、[Sts2Model/Content/Cards/](../Sts2Model/Content/Cards/Verify.lean)）
   - 每张卡聚合为单一 `CardDef`（静态属性、默认实例化、`upgradeOps`、`onPlay : Option (Bool → CardPlaySpec)`、及关联钩子），按原版卡池拆分 9 个文件（`Ironclad` / `Silent` / `Defect` / `Necrobinder` / `Regent` / `Fool` / `Colorless` / `Tokens` / `Special`）。
   - `instantiateCard` 唯一覆盖全部 **717 张卡牌**，且 **`717/717`（100%）** 均具备基础与升级双变体可执行 `onPlay`（经 `allCardDefs_allModeled` 纯内核核证）。`Guilty` / `Byrdonis Egg` 等继承空 `OnPlay` 显式标记，与未知卡牌 ID 严格区分。

4. **`HashMap` O(1) `Registry` 与字符/遭遇模板**（[Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean)、[Sts2Model/Content/Characters/SharedPools.lean](../Sts2Model/Content/Characters/SharedPools.lean)）
   - `vanillaBehaviorRegistry` 与 `vanillaEffectEnv` 通过编译期证明 `Nodup`、运行期 `Std.HashMap` 实现 O(1) 查表。
   - 池外遗物的领取与初始计数器在 `eventAncientRunEntries`，战斗逻辑见 [EventAncient.lean](../Sts2Model/Content/Relics/EventAncient.lean) 与共享钩子。`eventAncientPickups_modeled` 核证每件至少有领取、永久牌入堆、营火、奖励、胜利或战斗效果。跨战斗的剩余次数存于持有者的遗物实例；Velvet Choker 只查询本回合已开始的出牌历史。
   - [Acquisition](../Sts2Model/Run/Acquisition.lean) 的 `selectDeckInstances` 校验永久牌实例，`stableUpgradeTargets` 只排序候选牌，不重排牌组。`Expedition` 在胜利后、奖励生成前应用 `upgradeDeckOnVictory`，再回写玩家的 `NonCombatGeneration`。局外拾取伤害通过非战斗状态调用 `damageSingleTarget`，保留遗物减伤与药水防死。
   - 固定赠牌、镜像、商店和战后选牌共享 `DeckAcquisition`：从移除前的牌组确定永久 ID 下界，逐张执行入堆前修正和入堆后监听。监听产生的副本先完成自身结算再返回外层；副本禁止再次复制，其余监听读取最新计数器。
   - `RunRewardSpec` 按声明顺序消耗 `Rewards`，生成后再按原版显示顺序排列。战斗和营火的遭遇牌会读写稀有度偏移，其他来源用基础概率。直接赠药走 `NonCombatGeneration`；批量取样在本批内排除已抽 ID，逐瓶补满则每次重用完整池。
   - [第三幕怪物](../Sts2Model/Content/Monsters/Act3.lean) 区分死亡替换与原位复活：Axebot 重新分配实例和生命值，Test Subject 则保留实例、打断原意图并在敌方行动时复活。`allGloryMonsters_modeled` 以统一目录核对第三幕名单，跨幕构装体不重复注册。
   - [第三幕遭遇](../Sts2Model/Content/Encounters/Glory.lean) 用 `gloryActSpec` 驱动 `generateActRooms`。`gloryEncounterRoster_exact` 核对所有可能成员（含召唤物），并不要求它们全部开场。幕抽签用 UpFront，卷轴开场用遭遇独立流，逐只生命值用 Niche，三个流互不替代。
   - [SharedPools.lean](../Sts2Model/Content/Characters/SharedPools.lean) 与 [Verify.lean](../Sts2Model/Content/Characters/Verify.lean) 提供通用 `CharacterTemplate` / `CharacterPoolData` 范式，已全量覆盖 6 名角色（Ironclad / Silent / Defect / Necrobinder / Regent / Fool）；[Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean)、[Acts.lean](../Sts2Model/Content/Encounters/Acts.lean) 与 [Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) 分别承载 `AncientSpec`、幕遭遇构造与 Act 1 Overgrowth 全量 22/22 遭遇及 `overgrowthActSpec` 抽签。
   - `generateActRooms` 用 `UpFront` 选定 `ActRoomSet.ancient`。`Expedition.enterNativeAncient` 用独立的 `ActRoomSet.eventRng` 抽出三个显示槽，随后与回放入口 `enterResolvedAncient` 共用当前幕校验、治疗和领取流程。Darv 跨二、三幕，Dusty Tome 展示时另消耗玩家 `Rewards`。`nextItem_mem` 与 `takeRandom_distinct_eligible` 核证候选归属与洗牌截取不重复，`ancient_reset_missing_hp` 和 `ancient_entry_hp_bounds` 核证治疗边界。
   - 遗物拾取可暂停在 `.relicCardChoice`（单张可跳过）、`.relicBundleChoice`（整包必选）或 `.relicCardGrid`（按选择顺序逐张加入），选完恢复原阶段。三者使用玩家 `Rewards` 流，但不是 `CardReward`。`EffectEnv` 提供解锁角色及局外卡池，不沿用战斗生成排除表。随机变换另用 `Transformations`，定牌变换不消耗随机数。
   - `execEnemyTurnResumable` 将下一玩家回合的选牌请求交回 `Expedition` 和 `Timeline`。续体保留未执行的监听者和阶段，回答后不重复抽牌、耗能或生成候选。

---

## 3. 扩展新内容与版本追赶流程

- **补齐/新增卡牌行为**：原版卡牌已达 **`717 / 717`（100%）** 全覆盖（含全部 6 角色池、Colorless、Tokens 与 Special，详见 [交接与续做路线图](./handoff.md)）。编辑对应卡池文件中 `CardDef` 的 `onPlay`；如需自定义卡牌钩子，同步挂入 [Content/Cards/Hooks.lean](../Sts2Model/Content/Cards/Hooks.lean)。
- **新增遗物 / 能力 / 药水 / 怪物**：在 `Sts2Model/Content/{Relics,Powers,Potions,Monsters}/` 对应文件中添加实现，并在 [Content/Registry.lean](../Sts2Model/Content/Registry.lean)（或对应 `Verify.lean`）完成注册；全量 `Nodup` 由内核分块 `isStrictlySorted` + `decide` 自动验证。
- **新增可玩角色 / 古神 / 遭遇**：6 名原版可玩角色已全量建模；新增扩展角色可仿照 [Content/Characters/SharedPools.lean](../Sts2Model/Content/Characters/SharedPools.lean) 定义 `CharacterPoolData` 并经 `toTemplate` 派生，古神/事件仿照 [Content/Encounters/Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean) 编写 `AncientSpec`。
- **原版游戏版本更新雷达**：使用 [scripts/decompile_reference.py](../scripts/decompile_reference.py) 反编译新版 `sts2.dll` 后，运行：
  ```bash
  dotnet build tools/Sts2VersionAudit/Sts2VersionAudit.csproj --nologo
  dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --inventory . .agent_works/new_inventory.json
  dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --diff docs/model_behavior_inventory.json .agent_works/new_inventory.json
  ```
  精准定位新增/删改的类签名与覆盖成员，再逐一更新对应 `.lean` 文件。

### Wave 9B 种子地图

`Content/Encounters/SeededRun.lean` 的 `SeededRun.generateMap` 从已抽取的三幕中选择一幕。`StandardMaps` 绑定幕参数，`Run/MapGeneration` 消耗幕局部流并构建原始图，`Run/MapFinalization` 分配点型、剪枝修复并完成布局。`Run/Acquisition` 依序应用地图钩子，提供 `RunNavigationState.travelable` 与 `previewStep`。预览只更新路线和必要的飞行次数，原始开局快照可供其他幕独立使用。

### Wave 9C 队伍房间

`Run/Party.lean` 的 `PartyRun` 持有共享导航、当前幕队列、待进入的幕、投票流与实例编号。`PartySeat` 持有个人赔率和 `ExpeditionProgress`。队伍按原始席位调用已有的个人房间效果，写回时校验归属。事件按是否共享决定随机种子偏移和投票方式。

### Wave 9C 队伍战斗

`Content/Encounters/PartyCombat.lean` 解析当前幕的遭遇，校验领域并连接行为注册表。`Run/PartyCombat.lean` 将席位按原序装入同一份 `CombatState`。战斗期间以 `PartyBattle.combat` 为准，`PartyBattle.run` 保存进房状态与各席位的奖励和事件上下文。由战斗持有的随机流和实例编号须在结算时写回一次。

单人保留原有战斗初始化。多人逐席执行至暂停或完成，再分派一次全队回合钩子。各席位独立保留选牌续体。恢复动作使用新的全局动作号，选择号由各玩家独立预留。最后一位存活玩家准备完毕且无待选项时，执行敌方回合。`Sts2Proofs/PartyCombat.lean` 证明格挡和能力的缩放边界、等待条件及恢复动作编号的单调性。
