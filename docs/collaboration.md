# 多 Agent Git 协作与任务卡约束指南（Codex / GPT 适用）

本文档面向通过 Git 与本项目协作的人类贡献者及外部 AI Agent（尤其是 Codex / GPT 系列）。重点解决多 Agent 并行开发时的三类高频问题：**分支/热点文件合并冲突**、**过度防御性编程（Defensive Bloat / Silent Fallbacks）**与**过度测试/刷低价值证明（Test & Proof Bloat）**。

请先阅读仓库根目录 [AGENTS.md](../AGENTS.md) 中的不可违背红线与构建命令，再认领任务卡开发。

---

## Wave 9

**当前仅按本表派单。** 先读 [交接范围与远期 TODO](./handoff.md#当前接力wave-9)，检查 [Open / Draft PR](https://github.com/EricTianC/sts2-model/pulls)。每卡一分支、一 PR；依赖未合入时从依赖分支派生，注明基线 SHA、目标分支和合入次序。已有负责人时先接力，不平行重写。

| 验收组（全解锁、全发现、无自定义修饰符） | 单人 | 多人 |
|---|---|---|
| Standard A10 | 六角色可选，累积 A1–10，不挂恐惧模型 | 2、3、4 人；区分共享状态、玩家槽位与各自选择 |
| Dread A10 | 同等进阶，另有恐惧模型、领域及跨幕诅咒 | 同样覆盖 2、3、4 人，核对每人效果与团队共享领域 |

`NDreadScreen.cs:584,632` 单人和多人均传 10；`RunState.cs:351–356` 只在 Dread 增加 `DreadRunModel`。`NMultiplayerHostSubmenu.cs:287–324` 原版房间上限 4。每卡只断言该阶段可观察的差异；四组都要覆盖，复用参数化见证，不要求六角色全排列。9A 的 A0 样本继续回归，不扩展成其他难度的兼容框架。

| 卡号 / 依赖 | 负责人独占范围（路径相对 `Sts2Model/`） | 本卡完成条件与原版入口 |
|---|---|---|
| **9B-1 开局** ← [9A](https://github.com/EricTianC/sts2-model/pull/33) | `Content/Encounters/SeededRun.lean`、角色开局袋、开局 CLI | `RunManager.cs:576–595,808–831`、`AscensionManager.cs:57–92`：有序席位、共享袋一次、个人袋逐人、槽位 RNG、药槽与初始诅咒、多人房间数、仅末幕不同双首领。交付生成房间后、进入首幕前的状态。 |
| **9B-2 原始地图** ← 9A，可与 9B-1 并行 | `Run/Map.lean`、通用地图生成模块、`Sts2Proofs/MapTopology.lean` | `StandardActMap.cs:91–105,115–239`：以 `act_{幕序号}_map`（起始为 1）独立抽样，先消耗幕点型配额所需随机数，再生路径；核对起终点、分叉、交叉约束、多人长度和第二首领边。中间图不冒充最终地图。 |
| **9B-3 定型与修图** ← 9B-2 | 地图生成模块、幕点型配额数据 | `StandardActMap.cs:105–112,252–495`、`MapPathPruning.cs`、`MapPostProcessing.cs`：按原序分配点型、剪枝修复、居中、拉开与拉直；按四个幕池比对最终坐标、类型、边和 RNG。 |
| **9B-4 导航** ← 9B-1、9B-3 | `Content/Encounters/SeededRun.lean`、`Run/Acquisition.lean`、地图 CLI | `RunManager.cs:864–901`：接入原版地图钩子，列举合法下一步、拒绝非法边；进图不重抽房间或遗物袋。验证两种首幕、跨幕索引与末幕双首领可达。 |
| **9C-1 入幕与进房** ← 9B-4 | `Run/Expedition.lean`、`Mechanics/Dread.lean`、`Content/Encounters/Ancients.lean` | 对照 `DreadRunModel.cs:17–81`、`RunManager.cs` 与古神源码，接通领域选择/移除、跨幕加咒、古神、未知点和事件；按玩家记录选项、房间游标与随机流。 |
| **9C-2 队伍战斗** ← 9C-1 | `Combat/`、`Multiplayer/` 与遭遇接入处 | `MultiplayerScalingModel.cs`、`ActionQueueSet.cs`、`PlayerChoiceSynchronizer.cs`：核对人数缩放、行动顺序、选牌等待/恢复、目标与倒地；单人不走多人替身。 |
| **9C-3 结算与终局** ← 9C-2 | `Run/Expedition.lean`、`Run/Rewards.lean`、`Run/Merchant.lean` 与 CLI | 逐人结算战斗奖励、共享资源、商店与休息，衔接下一幕和连续双首领；四组均以固定种子和显式选择重放至胜/败，比较账目、队伍状态和最终 RNG。 |

**9B-1 验收入口**：`lake exe sts2sim --seeded-start 05MF1ERX5VEU --a10 FOOL SILENT REGENT DEFECT`；同样的席位换 `--dread`。此处为入幕前状态，不要求出现领域。9B-2 原始路径已接入 `StandardMap.generateRaw`，9B-3 已接入 `StandardMap.finish`，9B-4 已接入 `SeededRun.generateMap` 和 `--seeded-map`，9C-1 已接入 `SeededRun.begin`、`travelParty` 和 `PartyRun.choose`，9C-2 已接入 `startPartyCombat` 和 `PartyBattle.act`，下一张卡为 9C-3。

**接力约定**：上表是所有权范围，不是整目录改写授权。核心变更遵守 §1，先列依据；各卡独占对应测试，汇聚文件由集成者追加。9B-1 和 9B-2 只交换幕 ID、幕索引、人数、种子及第二首领信息，不共享可变随机流。若一张卡需拆分，先更新依赖和负责人。

**PR 或中断交接必填**：卡号、分支/提交、已完成和未接通的阶段、下一步入口、实际运行的检查及失败项。附可复现的规范化种子、按槽位排列的角色、模式、阶段与关键 RNG 计数；区分 C# 算例、实机快照和 Lean 自检，未核验的组合明确标记。原始录制、反编译树和临时日志不提交。

---

## 1. Git 协作流程与热点文件防冲突规约

1. **一任务卡 = 一独立分支 = 一小粒度 PR**：
   - 默认基于最新 `main` 切分专题分支（如 `feat/seeded-party-wave9b1`）；依赖未合入的例外见上表。中断前推送分支并在 Draft PR 留下交接信息。
   - **单次 PR 严格限定单个 Wave**（建议每次新增 8–12 个怪物、或单个幕遭遇/抽签装配、或 10–20 件事件/古神遗物），禁止跨多幕、跨引擎大杂烩式超大 PR。
2. **核心引擎与内容分离提交**：
   - `Sts2Model/{Core,Model,Hook,Command,Mechanics,Multiplayer,Combat,Replay,Run}/` **默认禁止在内容 PR 中改动**。
   - 若某原版机制现有 `EffectM` / `HookBehavior` / `RunRelicBehavior` / `InternalData` 确实无法表达，须：
     1. 先在 PR 描述中给出 `reference/sts2/.../*.cs:Line` 依据，说明为何现有原语无法覆盖；
     2. 保持改动为**最小正交增量**（独立提交前置或置于该 Wave 首 commit），严禁顺手重构无关引擎模块；
     3. 同步在 [Sts2Proofs/](../Sts2Proofs.lean) 为新增引擎原语补充简练、有实质内容的定理。
3. **热点汇聚文件仅“尾部追加（Append-Only）”**：
   - 以下汇总文件极易发生多分支并发冲突，**严禁重排、重新格式化或批量修改已有行**，只允许在对应段落尾部追加新条目：
     - [Sts2Model.lean](../Sts2Model.lean)
     - [Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean)
     - [Sts2Model/Content/Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean)
     - [Sts2Tests.lean](../Sts2Tests.lean)
     - [Sts2Tests/Combat.lean](../Sts2Tests/Combat.lean) / [Sts2Tests/Run.lean](../Sts2Tests/Run.lean)
4. **文档全局计数延迟汇总原则**：
   - 协作分支 PR 只更新与本 Wave 直接相关的明细行（例如在 [docs/traceability.md](./traceability.md) 追加条目、或更新自身新增模块表格行）。
   - [AGENTS.md](../AGENTS.md)、[README.md](../README.md)、[docs/architecture.md](./architecture.md)、[docs/handoff.md](./handoff.md) 与 [docs/card_extraction_status.md](./card_extraction_status.md) 中的**全仓总计数字**（如单元总数 `340`、全局完成里程碑编号）由合入 `main` 的集成者统一刷新，避免多条并行分支在同一数字行反复冲突。
5. **严禁提交本地目录**：
   - 提交前务必确认 `git status` 不含 `reference/`、`sts2.zip`、`.lake/`、`.agent_works/` 或 `.NET` `bin/`/`obj/`。

---

## 2. 反过度防御化红线（Anti-Over-Defensiveness）

针对 Codex / GPT Agent 常见的“加满兜底分支、参数检验和兼容层”倾向，强制执行以下规则：

1. **严禁静默兜底与伪成功（Strict Fail-Fast Only）**：
   - 未知怪物/卡牌/遗物/遭遇 ID、缺失 `onPlay`、缺失命名 RNG 流、非法房间/幕上下文必须直接返回 `.error`。
   - **严禁**使用 `.getD default` 吞错、空分支静默成功（no-op）、回退使用错误 RNG 流，或把未建模卡牌伪标为 `inheritsEmptyOnPlay := true`。
2. **严禁臆想防御代码（Strict YAGNI against C# Truth）**：
   - 一切分支与数值边界必须逐行对应 `reference/sts2/`（STS2 `v0.113.1`）。
   - **禁止**添加 `reference/sts2/` 中不存在的“以防万一”边界检查（如多余非空判定、重复校验上层已保证的不变量、额外配置开关、旧版本兼容垫片 wrapper，或为了未来想象扩展而引入的新型 wrapper 结构体/typeclass）。
   - 如果 C# 在某场景下直接消费 RNG（例如单元素列表仍调用 `Rng.NextItem`），Lean 必须精确复刻该消耗而不能“优化跳过”。
3. **优先复用已有抽象，禁止造新框架**：
   - 新增普通遗物/能力/怪物/遭遇优先复用既有 `HookBehavior`、`RunRelicBehavior`、`EffectM`、`ActRosterSpec` 与 `generateActRooms`。
   - **禁止**为单个内容 wave 发明一套新的平行调度器。
4. **严禁暴露“仅测试用”公开 API**：
   - 不得为了测试方便向 `Sts2Model/` 添加 bypass helper、debug constructor 或宽松版执行入口；所有测试专享构造函数与场景夹具必须留在 `Sts2Tests/` 内部并标记 `private`。

---

## 3. 反过度测试与形式化证明预算（Anti-Over-Testing & Proof Budget）

外部 Agent 常为看似复杂的任务生成大量低信息量的“getter 单元测试”“穷举排列测试”与无意义 `rfl` 定理，显著拖慢 Lean 编译与评审成本。本仓库强制执行以下定量预算：

### 3.1 单元测试预算（Hard Cap）
- **单 Wave PR 新增行为测试严格限定为 `8–18` 项**（超过 20 项默认视为过度拆分，需在 PR 中说明理由或合并用例）。
- **高信号合并原则**：
  - 每只复杂怪物或一组共享机制编写 **1 个端到端行为测试**，把它的正常行动循环、进阶阈值（A8 HP / A9 伤害等）、特殊状态与关键拒收分支合并在同一个测试函数内断言，参考 [OvergrowthWave2CTests.lean](../Sts2Tests/OvergrowthWave2CTests.lean)（全 22 个遭遇仅用 16 项高信号测试完整覆盖）。
  - **禁止**按字段拆单测（如单独测 ID、单独测 HP、单独测 tag、每个 enum tag 单独写一个 test）。
- **静态目录核证取代运行时遍历测试**：
  - 列表长度、无重复（`Nodup`）、良构性（`wellFormed`）、“全部某幕遭遇怪物均已建模”等纯静态事实，一律在对应 `Verify.lean` / 模块末尾用纯内核 `theorem ... := by decide` 证明（零 `native_decide`），**不要再为此编写运行时单元测试**。
- **禁止重复测试引擎基线**：
  - 基础伤害管线、护甲吸收、`Unblockable`、`Artifact`、费用早返回、`SplitMix64`/`Xoshiro256**`、`UnsafeShuffle` 排列保持等核心不变量，已由 [Sts2Tests/Data/](../Sts2Tests/Data/core.tsv) 的 2,460 条黄金向量与 `Sts2Proofs/` 全覆盖。新内容 PR **严禁**再写测试去复测核心伤防/费用基础设施，只测本次新增内容特有的状态转移、触发时机、RNG 推进与关键失败分支。
- **黄金语料只读**：`Sts2Tests/Data/*.tsv` 一律只读不改。若现有回归失败，必须对照 `reference/sts2/` 修复真实语义偏差。

### 3.2 形式化证明预算（Proof Budget）
- **纯内容 Wave**（仅向 `Sts2Model/Content/` 添加怪物/遭遇/遗物/能力，未改核心引擎）：只需目录级纯内核 `decide` 定理（`length`、`*_sorted`、`*_nodup`、`all*_modeled`），**不在 `Sts2Proofs/` 堆砌凑数定理**。
- **涉及引擎微增量的 Wave**：仅在 `Sts2Proofs/` 新增 **2–5 条实质性不变量定理**（如长度/单调性/安全边界/确定性），严禁为简单常量折叠写大量 `rfl` 证明。
- **内核洁癖**：全仓代码主体零 `sorry`、零 `axiom`、零 `native_decide`；新增核心定理须通过 `#print axioms` 检查（仅 `[propext, Classical.choice, Quot.sound]`）。

### 3.3 构建与警告零容忍
- `lake build`、`lake build sts2test`、`lake test` 必须 **0 errors / 0 warnings**（特别注意清除 `unusedSimpArgs`、弃用定理名如 `dif_pos`/`if_neg` 警告与递归深度警告），且全部新增 `decide` / 单元测试总耗时保持秒级，不拖慢 `lake test`。

---

## 4. 历史内容波次的文件所有权矩阵

各团队/Agent 可按以下文件所有权边界安全并行推进：

| 并行轨道 | 独占文件（可自由新增/编辑） | 汇聚文件（仅尾部追加，禁重排已有代码） | 严禁修改区域 |
|---|---|---|---|
| **Track U: Act 1B (`Underdocks`)** | `Sts2Model/Content/Monsters/Underdocks.lean`（建议分文件存放剩余 Underdocks 怪物，保留 [Act1.lean](../Sts2Model/Content/Monsters/Act1.lean) 中已有 `CALCIFIED_CULTIST` / `DAMP_CULTIST` / `FAT_GREMLIN` / `SEAPUNK` 不搬迁）、`Sts2Model/Content/Encounters/Underdocks.lean`、`Sts2Tests/UnderdocksWave*Tests.lean` | [Sts2Model.lean](../Sts2Model.lean)、[Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean)、[Content/Registry.lean](../Sts2Model/Content/Registry.lean)、[Sts2Tests.lean](../Sts2Tests.lean)、[Combat.lean](../Sts2Tests/Combat.lean) / [Run.lean](../Sts2Tests/Run.lean) | Overgrowth 相关怪物与 [Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean)；默认禁止改 `Core..Run` |
| **Track H: Act 2 (`Hive`) + `KnowledgeDemon` 卡牌** | [Act2.lean](../Sts2Model/Content/Monsters/Act2.lean)（已有 `BOWLBUG_EGG` / `BOWLBUG_NECTAR` / `THE_INSATIABLE` / `TUNNELER`）、`Sts2Model/Content/Encounters/Hive.lean`、`Sts2Tests/HiveWave*Tests.lean`；（Hive 遭遇波内按需补 [Tokens.lean](../Sts2Model/Content/Cards/Tokens.lean) 中 `AMNESIA`/`DISINTEGRATION`/`MIND_ROT`/`SLOTH`/`WASTE_AWAY` 5 张状态牌） | 同上汇聚文件 +（若新增能力）[Content/Powers/](../Sts2Model/Content/Powers/Combat.lean) 尾部追加 | [Act1.lean](../Sts2Model/Content/Monsters/Act1.lean)、[Act3.lean](../Sts2Model/Content/Monsters/Act3.lean)、[Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) |
| **Track G: Act 3 (`Glory`)** | [Act3.lean](../Sts2Model/Content/Monsters/Act3.lean)（已有 `AEONGLASS` / `DEVOTED_SCULPTOR` / `TURRET_OPERATOR`）、`Sts2Model/Content/Encounters/Glory.lean`、`Sts2Tests/GloryWave*Tests.lean` | 同上汇聚文件 | [Act1.lean](../Sts2Model/Content/Monsters/Act1.lean)、[Act2.lean](../Sts2Model/Content/Monsters/Act2.lean)、[Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) |
| **Track R: 剩余古神与事件/古神遗物** | [Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean)（已有 `paelAncient` / `nonupeipeAncient`）、`Sts2Model/Content/Relics/EventAncient.lean`（池外遗物战斗钩子）、`Sts2Tests/EventRelicWave*Tests.lean` | [Run.lean](../Sts2Model/Content/Relics/Run.lean)（仅尾部追加 `runRelicEntries`）、[Content/Registry.lean](../Sts2Model/Content/Registry.lean)、[Sts2Model.lean](../Sts2Model.lean)、[Sts2Tests.lean](../Sts2Tests.lean) | 已有 `6/6` 角色与 `118/118` 共享遗物定义 |
| **Track E: 通用事件系统 + 最后 3 张 Quest 牌** | 通用 `EventSpec` / `EventEffect` / `ExpeditionAction.{enterEvent,chooseEventOption}` 接口已在 Wave 5A 锁定，且 4 张 Quest 牌已全部收官（`717/717` = 100%）；后续普通/共享事件按幕在 `Sts2Model/Content/Events/*.lean` 并行填充 | 汇入 `Registry.lean`、`Sts2Model.lean`、`Sts2Tests.lean` | 无 C# 原版依据时勿私自扩展 `Expedition.lean` 主状态机 |

> **关键编译提示（`Nodup` 排序要求）**：[Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean) 使用 `isStrictlySorted` + `nodup_flatten_of_sortedDisjoint` 在纯 Lean 内核证明全部怪物 ID 互异。**每个怪物文件列表内部（如 `act2MonsterDefs`、`act3MonsterDefs`、`underdocksMonsterDefs`）必须按 `id` 严格字典序（`A < B < ...`）排列**，否则 `by decide` 会直接报错！能力与遗物列表同理（[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 分块后调用 `nodup_of_sortStr` 避免 `maxRecDepth`）。

---

## 5. 历史任务卡（Wave 3–7，勿重复认领）

本表保留原任务边界与验收依据。当前任务见 [Wave 9](#wave-9)。

| 任务卡编号 | 所属轨道 | 交付范围与目标 | 前置依赖 | 测试上限 | C# 参考依据（`reference/sts2/`） |
|---|---|---|---|---:|---|
| **Wave 3A-1** | Track U | Underdocks 前半怪物（约 10–12 只，建 `Monsters/Underdocks.lean`）+ 所需怪物能力 | 无 | `8–14` | `Acts/Underdocks.cs`, `Monsters/*.cs` |
| **Wave 3A-2** | Track U | Underdocks 剩余怪物收官（100% 怪物覆盖 + `allUnderdocksMonsters_modeled` 内核证明） | Wave 3A-1 | `8–14` | 同上 |
| **Wave 3A-3** | Track U | Underdocks 全 `20` 遭遇 + `underdocksActSpec` + `Expedition.startUnderdocksEncounter` | Wave 3A-2 | `12–16` | `Acts/Underdocks.cs`, `Encounters/*.cs`（参照 [Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean)） |
| **Wave 3B-1** | Track H | Hive 前半怪物（扩展 `Monsters/Act2.lean` 约 10–12 只）+ 所需怪物能力 | 无 | `8–14` | `Acts/Hive.cs`, `Monsters/*.cs` |
| **Wave 3B-2** | Track H | Hive 剩余怪物收官 + `allHiveMonsters_modeled` 内核证明 | Wave 3B-1 | `8–14` | 同上 |
| **Wave 3B-3** | Track H | Hive 全 `20` 遭遇 + `hiveActSpec` + `KnowledgeDemon` 5 张状态牌（[Tokens.lean](../Sts2Model/Content/Cards/Tokens.lean)，推至 `712/717`） | Wave 3B-2 | `12–18` | `Acts/Hive.cs`, `Encounters/KnowledgeDemonBoss.cs`, `Cards/{Amnesia,Disintegration,MindRot,Sloth,WasteAway}.cs` |
| **Wave 3C-1** | Track G | Glory 前半怪物（扩展 `Monsters/Act3.lean` 约 10–12 只）+ 所需怪物能力 | 无 | `8–14` | `Acts/Glory.cs`, `Monsters/*.cs` |
| **Wave 3C-2** | Track G | 已完成：Glory 27/27 怪物与 `allGloryMonsters_modeled` 内核证明 | Wave 3C-1 | `8–14` | 同上 |
| **Wave 3C-3** | Track G | 已完成：[18 个遭遇](../Sts2Model/Content/Encounters/Glory.lean)、`gloryActSpec`、`Expedition.startGloryEncounter` 与名单核证 | Wave 3C-2 | `12–16` | `Acts/Glory.cs`, `Encounters/*.cs` |
| **Wave 4A** | Track R | 已完成：剩余 6 位古神的 [AncientSpec](../Sts2Model/Content/Encounters/Ancients.lean)、`enterResolvedAncient` 与 13 件可领取遗物；未覆盖效果留在 4B | 标准单人、已解析选项 | `10–16` | `Models.Events/{Neow,Darv,Orobas,Tezcatara,Tanx,Vakuu}.cs`, `Relics/*.cs` |
| **Wave 4B-1** | Track R | 已完成：[20 件事件/古神遗物](../Sts2Tests/EventRelicWave4B1Tests.lean)，其中 18 个新 ID，复用 Snecko Eye 与 Throwing Axe | Wave 4A | `10–18` | `Models.Relics/*.cs`, `RunRelicBehavior` |
| **Wave 4B-2** | Track R | 已完成：[18 件事件/古神遗物](../Sts2Tests/EventRelicWave4B2Tests.lean)，永久牌选取、精英胜利升级、拾取伤害与营火结算 | Wave 4B-1 | `10–18` | `CardSelectCmd.cs`, `ListExtensions.cs`, `Models.Relics/*.cs` |
| **Wave 4B-3** | Track R | 已完成：[16 件事件/古神遗物](../Sts2Tests/EventRelicWave4B3Tests.lean)，固定加牌、诅咒、复制与永久 ID | Wave 4B-2 | `10–18` | `CardPileCmd.cs`, `CreatureCmd.cs`, `Models.Relics/*.cs` |
| **Wave 4B-4** | Track R | 已完成：[药水与混合奖励](../Sts2Tests/EventRelicWave4B4Tests.lean)、[回合与伤害钩子](../Sts2Tests/EventRelicWave4B4CombatTests.lean)，共 15 件 | Wave 4B-3 | `10–18` | `PotionFactory.cs`, `RewardsSet.cs`, `Models.Relics/*.cs` |
| **Wave 4B-5** | Track R | 已完成[遗物选牌、永久变牌、战斗钩子和可叠加拾取](../Sts2Tests/EventRelicWave4B5Tests.lean)，共 15 件 | Wave 4B-4 | `10–18` | `CardFactory.cs`, `CardCmd.cs`, `CardPileCmd.cs`, `Models.Relics/*.cs` |
| **Wave 4B-6** | Track R | 已完成 18 件古神/事件遗物（含 `Imbued`/`TezcatarasEmber`/`Clone` 附魔、定牌变换、营火选项、自由飞行、召唤增伤与回合计数），[局外 12 项](../Sts2Tests/EventRelicWave4B6Tests.lean) + [战斗 6 项](../Sts2Tests/EventRelicWave4B6CombatTests.lean) | Wave 4B-5 | `10–18` | `Enchantments/{Imbued,TezcatarasEmber,Clone}.cs`, `Entities.RestSite/{Cook,Clone,Kindle}*.cs`, `Models.Relics/*.cs` |
| **Wave 4B-7** | Track R | 已接入 10 件古神遗物、跨职业卡池、回合开始选牌与 Guilty 的第五战移除，见 [交接](handoff.md) | Wave 4B-6 | `13` | `Models.Relics/*.cs`, `Cards/Guilty.cs` |
| **Wave 4B-8** | Track R | 已完成 6 件古神遗物、Dowsing、奖励重抽、蜡制遗物与战后返牌，见 [交接](handoff.md) | Wave 4B-7 | `13` | `CardReward.cs`, `Models.Relics/*.cs`, `Cards/Dowsing.cs` |
| **Wave 4B-9** | Track R | 已完成黄金路径、战斗标记和多人选牌 | Wave 4B-8 | `8` | `GoldenCompass.cs`, `FurCoat.cs`, `MassiveScroll.cs` |
| **Wave 4B-10** | Track R | 已完成领主阳伞与商店池 | Wave 4B-9 | `8` | `LordsParasol.cs`, `Entities.Merchant/*.cs` |
| **Wave 4B-11** | Track R | 已完成：收官最后 7 件回合自动出牌与宠物遗物（全量 **`316/316` = 100%** 经 `allCatalogRelics_modeled` 纯内核核证，单人古神 `101/101`），见 [10 项回归](../Sts2Tests/EventRelicWave4B11Tests.lean) | Wave 4B-10 | `10` | `Models.Relics/{HistoryCourse,PaelsEye,WhisperingEarring,Byrdpip,Byrdine,Wuppy,PaelsLegion}.cs`, `VakuuCardSelector.cs`, `Powers/{WuppysLoyalty,GodByrd}Power.cs` |
| **Wave 5A** | Track E | 已完成：锁定通用 `EventSpec` 引擎与 `ActRoomSet.pullNextEvent` / 宝箱 `openTreasureChest` / 营火 `.hatch`；补齐最后 3 张 Quest 牌（[Special.lean](../Sts2Model/Content/Cards/Special.lean) 推至 **`717/717` = 100%**，`allCardDefs_allModeled` 纯内核核证）、`MYSTERIOUS_KNIGHT`（怪物 `110`）与 4 个任务事件（[Events/Quests.lean](../Sts2Model/Content/Events/Quests.lean)），见 [12 项回归](../Sts2Tests/EventQuestWave5ATests.lean) | Wave 4B-11 | `12` | `EventModel.cs`, `RoomSet.cs`, `OneOffSynchronizer.cs`, `HatchRestSiteOption.cs`, `Cards/{ByrdonisEgg,LanternKey,SpoilsMap}.cs`, `Monsters/MysteriousKnight.cs`, `Events/{ByrdonisNest,TheLanternKey,WarHistorianRepy,TheLegendsWereTrue}.cs` |
| **Wave 5B** | Track E | 已完成：Act 1 Overgrowth 全部剩余 12 个事件（[Events/Overgrowth.lean](../Sts2Model/Content/Events/Overgrowth.lean)，Overgrowth 事件 **`13/13` = 100%** 经 `allOvergrowthEvents_modeled` 纯内核核证，总计 `16` 事件）+ `SLITHER` 抽牌改费附魔 + `calculateVars` / 事件 `Rng` 推进 / `EventEffect` 扩展，见 [14 项回归](../Sts2Tests/EventOvergrowthWave5BTests.lean) | Wave 5A | `14` | `Acts/Overgrowth.cs`, `Events/{AromaOfChaos,DenseVegetation,JungleMazeAdventure,LuminousChoir,MorphicGrove,SapphireSeed,SunkenStatue,TabletOfTruth,UnrestSite,Wellspring,WhisperingHollow,WoodCarvings}.cs`, `Encounters/DenseVegetationEventEncounter.cs`, `Enchantments/{Sown,Slither}.cs` |
| **Wave 5C** | Track E | 已完成：Act 1B Underdocks 全部剩余 11 个事件（[Events/Underdocks.lean](../Sts2Model/Content/Events/Underdocks.lean)，Underdocks 事件 **`12/12` = 100%** 经 `allUnderdocksEvents_modeled` 纯内核核证，累计 `27` 事件）+ `Spiral`/`Steady` 附魔 + `postVars` / `extraRunRewards` / `startingHpReduction`，见 [12 项回归](../Sts2Tests/EventUnderdocksWave5CTests.lean) | Wave 5B | `12` | `Acts/Underdocks.cs`, `Events/{AbyssalBaths,DoorsOfLightAndDark,DrowningBeacon,EndlessConveyor,PunchOff,SpiralingWhirlpool,SunkenTreasury,TrashHeap,WaterfallOfObviousSecrets,WaterloggedScriptorium,WuppyInTrouble}.cs`, `Encounters/PunchOffEventEncounter.cs`, `Enchantments/{Spiral,Steady}.cs` |
| **Wave 5D** | Track E | 已完成：一次性补齐 Wave 5 剩余正交引擎原语（`PerfectFit`/`SoulsPower`/`Vigorous`/`Corrupted`、`CrystalSphereMinigame`、`escapeCreature`、事件战恢复、4 条 `RoomInvariants` 证明）+ Act 2 Hive 全部剩余 9 个事件（[Events/Hive.lean](../Sts2Model/Content/Events/Hive.lean)，Hive 事件 **`10/10` = 100%** 经 `allHiveEvents_modeled` 纯内核核证，累计 `36` 事件），见 [10 项回归](../Sts2Tests/EventHiveWave5DTests.lean) | Wave 5C | `10` | `Acts/Hive.cs`, `Events/{Amalgamator,Bugslayer,ColorfulPhilosophers,ColossalFlower,FieldOfManSizedHoles,InfestedAutomaton,LostWisp,SpiritGrafter,ZenWeaver}.cs`, `Enchantments/{PerfectFit,SoulsPower,Vigorous,Corrupted}.cs`, `CrystalSphereMinigame.cs` |
| **Wave 5E** | Track E | 已完成：Act 3 Glory 全部 9 个事件（[Events/Glory.lean](../Sts2Model/Content/Events/Glory.lean)，Glory 事件 **`9/9` = 100%** 经 `allGloryEvents_modeled` 纯内核核证，四幕专属事件全部 100%，累计 `45` 事件）+ `BATTLE_FRIEND_V1/V2/V3`（总怪物 `113`）+ `BATTLEWORN_DUMMY_TIME_LIMIT_POWER`，见 [11 项回归](../Sts2Tests/EventGloryWave5ETests.lean) | Wave 5D | `11` | `Acts/Glory.cs`, `Events/{BattlewornDummy,GraveOfTheForgotten,HungryForMushrooms,Reflections,RoundTeaParty,ShrineOfTheWarlord,ThermaeNonupeipe,TinkerTime,Trial}.cs`, `Monsters/BattleFriendV{1,2,3}.cs`, `Powers/BattlewornDummyTimeLimitPower.cs` |
| **Wave 5F** | Track E | 已完成：共享池 Part 1 全部 9 个事件（[Events/SharedA.lean](../Sts2Model/Content/Events/SharedA.lean)，累计 `54` 事件经 `vanillaEventEntries_nodup` 纯内核核证）+ `offerSpecificPotion` 同屏计数泛化，见 [10 项回归](../Sts2Tests/EventSharedWave5FTests.lean) | Wave 5E | `10` | `Events/{BrainLeech,DollRoom,MuseumOfTorture,PotionCourier,RoomFullOfCheese,SelfHelpBook,Symbiote,TeaMaster,ThisOrThat}.cs` |
| **Wave 5G** | Track E | 已完成：共享池 Part 2 最终 8 个事件（[Events/SharedB.lean](../Sts2Model/Content/Events/SharedB.lean)，`allSharedEvents_modeled` 纯内核核证 `19/19` Shared = 100%，`vanillaEventEntries_length = 62` 收官全部 **62/62 = 100%** 原版普通与共享事件）+ `FAKE_MERCHANT_MONSTER`（`allMonsterDefs_length = 114`），见 [11 项回归](../Sts2Tests/EventSharedWave5GTests.lean) | Wave 5F | `11` | `Events/{CrystalSphere,FakeMerchant,RanwidTheElder,RelicTrader,SlipperyBridge,StoneOfAllTime,TheFutureOfPotions,WelcomeToWongos}.cs`, `Monsters/FakeMerchantMonster.cs`, `Encounters/FakeMerchantEventEncounter.cs` |
| **Wave 6A** | Track B | 已完成：一次性补齐 Wave 6 正交核心引擎原语与 5 项 `Sts2Proofs` 定理 + [Powers/Wave6Core.lean](../Sts2Model/Content/Powers/Wave6Core.lean) 38 项核心/属性/领域能力（含 `CRUELTY`/`DEBILITATE` 易伤虚弱缩放，累计 `244/304`），见 [14 项回归](../Sts2Tests/PowerWave6ATests.lean) | Wave 5G | `14` | `Powers/{AeonglassDominion,Alchemize,Colossus,Constrict,Cruelty,Debilitate,Focus,...}Power.cs` |
| **Wave 6B** | Track B | 已完成：[Powers/Wave6Combat.lean](../Sts2Model/Content/Powers/Wave6Combat.lean) 23 项战斗反应、多人承伤/协作与战后奖励能力（含 `ROYALTIES`/`FORBIDDEN_GRIMOIRE` 接入 `Expedition`，累计 `267/304`），见 [14 项回归](../Sts2Tests/PowerWave6BTests.lean) | Wave 6A | `14` | `Powers/{BeaconOfHope,Compost,Covered,FlameBarrier,ForbiddenGrimoire,Guarded,Hailstorm,Intercept,Juggernaut,Knockdown,Lethality,MonarchsGaze,ReaperForm,Reflect,Royalties,Rupture,Shroud,SleightOfFlesh,Tank,TheGambit,Underworld,Unmovable,Vicious}Power.cs` |
| **Wave 6C** | Track B | 已完成：[Powers/Wave6CardFlow.lean](../Sts2Model/Content/Powers/Wave6CardFlow.lean) 24 项牌流、改费与抽牌触发能力并移除 `TANGLED_POWER` 旧守卫（累计 `291/304`），见 [14 项回归](../Sts2Tests/PowerWave6CTests.lean) | Wave 6B | `14` | `Powers/{DanseMacabre,Encore,Ensemble,Feral,FreeAttack,FreePower,Gravity,Hellraiser,Iteration,Juggling,Motif,Nostalgia,Oblivion,Orbit,Pagestorm,PaleBlueDot,Rage,SongPath,SpiritOfAsh,Storm,Subroutine,Tangled,TheSealedThrone,Veilpiercer}Power.cs` |
| **Wave 6D** | Track B | 已完成：[Powers/Wave6Pools.lean](../Sts2Model/Content/Powers/Wave6Pools.lean) 最终 13 项池生成/变形/交互选牌能力并移除 `SOULBOUND_POWER` 旧守卫；[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 以 O(N log N) 纯内核归并排序证明 `powerEntries_length = 282`、`allCatalogPowers_perm`、`powerEntries_nodup` 与 `allCatalogPowers_modeled`（全量 **`304/304` = 100%** 原版能力收官），见 [13 项回归](../Sts2Tests/PowerWave6DTests.lean) | Wave 6C | `13` | `Powers/{Aggression,Calamity,CallOfTheVoid,CreativeAi,Ecstasy,Entropy,ForegoneConclusion,HelloWorld,Soulbound,SpectrumShift,Stratagem,TrashToTreasure,Tyranny}Power.cs` |
| **Wave 7** | Track C | 已完成：[Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean) 八位古神标准单人原生选项抽签，与已解析访问共用领取流程；[11 项回归](../Sts2Tests/AncientWave7Tests.lean) | Wave 4B-11、5A | `11` | `EventModel.cs:241`、`AncientEventModel.cs:281–315`、八位古神的 `GenerateInitialOptions` |

---

## 6. Codex / GPT 任务卡派发模板与 PR 验收清单

### 6.1 可直接复制给 Codex / GPT 的任务卡模板

将下面模板填入具体波次内容后发送给协作者的 Agent：

```markdown
你正在向 `sts2_ideal`（纯 Lean 4.36.0，零 Mathlib）提交一个聚焦的单波次 PR。开始写代码前必须先阅读 `AGENTS.md` 和 `docs/collaboration.md`。

## 任务目标（Single Wave Only）
- 波次编号与分支：`Wave <XX>` / `feat/<branch-name>`
- 具体交付：<复制 Wave 9 对应卡的完成条件，注明依赖 PR 和基线 SHA>
- 验收输入：<种子、模式、有序角色列表、阶段、预期证据来源>

## 真相来源（C# Reference Only）
- 仅依据本地 `reference/sts2/` 下对应 C# 文件实现语义：
  - `<列出具体 *.cs 文件路径>`

## 允许修改的文件边界（Strict Allowlist）
- 独占编辑/新建：`<列出具体新文件或唯一拥有文件>`
- 仅尾部追加（禁止重排/改动已有代码）：`Sts2Model.lean`, `Sts2Model/Content/Monsters/Verify.lean`, `Sts2Model/Content/Registry.lean`, `Sts2Tests.lean`, `Sts2Tests/Combat.lean` 或 `Run.lean`, `docs/traceability.md`（仅追加本波次行）
- **禁止修改**：`Sts2Model/{Core,Model,Hook,Command,Mechanics,Multiplayer,Combat,Replay,Run}/`（除非任务明确授权最小原语增量）、`Sts2Tests/Data/*.tsv`、其他幕/无关内容文件、全局总计文档数字。

## 硬性纪律（反过度防御 & 反过度测试）
1. **Fail-Fast & YAGNI**：严格照 `reference/sts2/` 建模；未知 ID / 未建模路径 / 缺失 RNG 流必须返回 `.error`。禁止添加 C# 不存在的防御分支、冗余包装、`getD default` 静默吞错或“以防万一”的抽象。禁止新增仅测试用公开 API。
2. **测试硬预算**：本次新增行为/单元测试严格控制在 **8–16 项**以内；每只怪物/机制只写 1 个高信号端到端测试；计数/唯一性/良构性/完备性一律用纯内核 `theorem ... := by decide`，**禁止**按 getter/字段/枚举拆碎测试，**禁止**复测基础伤防/费用/洗牌等已由 2,460 条黄金向量覆盖的基线逻辑。
3. **证明预算**：仅在本卡修改了核心引擎原语时，在 `Sts2Proofs/` 补 2–5 条实质定理；纯内容波次仅保留 `Verify.lean` / 模块内纯内核核证定理，禁止刷无意义 `rfl` 定理。
4. **TCB 底线**：零 `sorry`、零自定义 `axiom`、零 `native_decide`、零编译器/linter 警告（包含 `unusedSimpArgs`）。列表按 ID 严格字典序排列以满足 `isStrictlySorted`。

## 交付前必须亲自运行并通过的命令
1. `lake build && lake build sts2test && lake test`（须 0 errors / 0 warnings，全部单元与 2,460 条黄金向量 0 failures）
2. `rg -n '(\baxiom\b|\bnative_decide\b|by\s+sorry|:=\s*sorry)' Sts2Model Sts2Proofs Sts2Tests Sts2Sim`（仅允许注释说明匹配）
3. `rg -n 'import Sts2Model\.Content' Sts2Model/Core Sts2Model/Model Sts2Model/Hook Sts2Model/Command Sts2Model/Mechanics Sts2Model/Multiplayer Sts2Model/Combat Sts2Model/Replay Sts2Model/Run`（须 0 命中）
4. 若新增定理，贴出 `lake env lean --stdin` 的 `#print axioms` 输出，证明仅依赖 `[propext, Classical.choice, Quot.sound]`。
5. `git status --short` 确认工作区干净、无 `reference/` / `.lake/` / `.agent_works/` 误入暂存区。

只报告你在本轮实际运行观察到的文件与命令输出。
```

### 6.2 维护者 30 秒 PR Review 自检清单

合入外部 Agent 提交的 PR 前，建议逐项快速核对：
1. **Diff 范围是否越界**：是否只改了任务卡白名单文件和汇聚文件尾部？是否私自改了 `Sts2Model/Run/` 或无关重构？
2. **是否出现静默兜底**：检索 diff 中的 `getD`、`catch`、`pure ()`、`_ =>` 默认分支——非 C# 原版存在的静默兜底直接打回要求 fail-fast `.error`。
3. **测试数量与含金量**：新增测试是否 ≤18 个？是否有凑数单测（单独测 ID 字符串、单独测静态属性列表）或重复测伤害管线？
4. **定理洁癖**：是否存在 `sorry`/`axiom`/`native_decide` 或刷屏 `rfl` 定理？`#print axioms` 是否纯净？
5. **全量警告与排序**：`lake build` 是否 0 warnings？新增怪物/能力/遗物清单是否按 ID 严格字典序（`isStrictlySorted`）？
6. **回归未放松**：`git diff Sts2Tests/Data/` 必须为空；已有测试断言没有被放宽。
