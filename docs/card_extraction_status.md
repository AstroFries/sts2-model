# 卡牌与模型行为覆盖现状快照

规则来源为 STS2 `v0.113.1`（`d09d48e5`）的本地反编译 C# 参考树（`reference/sts2/`）。静态目录、基础实例构造与完整可执行行为分属不同层次：

| 模型类别 | 全量静态目录 / 实例化覆盖 | 当前已建模可执行数 | 审计命令 / 位置 |
|---|---:|---:|---|
| **Cards (`CardDef`)** | **717 / 717** | **707 / 717**（基础与升级均覆盖；6 大角色卡池与 Colorless 100% 全量；Wave 1 +32；Wave 2A +24；Wave 2B +21；Wave 3 +15；Wave 4 +19；10 缺项：5 Quest + 5 KnowledgeDemon） | `lake exe sts2sim --audit-card-programs` / [Cards/Verify.lean](../Sts2Model/Content/Cards/Verify.lean) |
| **Relics** | **316**（不含辅助选择器 `VakuuCardSelector`） | **185** 战斗钩子、**183** 局外 `RunRelicBehavior`，去重 **289** 个 ID。`6/6` 初始、`48/48` 职业和 `118/118` 共享遗物均已注册；古神已支持领取 **79** 件。注册不等于全行为覆盖。 | [Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean) · [Content/Registry.lean](../Sts2Model/Content/Registry.lean) · [Content/Relics/Run.lean](../Sts2Model/Content/Relics/Run.lean) |
| **Powers** | **304**（不含 4 个 `Temporary*Power` 抽象基类，另含 22 临时属性） | **161 / 304**（`139` 显式注册于 `Content/Powers/*` 含 `EXTRA_TURN_POWER`、`CONDUCTORS_BATON_POWER` 及 Overgrowth 6 项怪物能力 + `22` 临时属性能力 `Temporary.lean`） | [Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean) · [Content/Registry.lean](../Sts2Model/Content/Registry.lean) |
| **Potions** | **68**（参考源码总数） | **68 / 68 (100%)** `PotionDef`（50 通用 + 18 角色，`allPotionDefs_length = 68`）+ `1` 药水钩子（`FAIRY_IN_A_BOTTLE`） | [Potions/Verify.lean](../Sts2Model/Content/Potions/Verify.lean) · [Potions/Hooks.lean](../Sts2Model/Content/Potions/Hooks.lean) |
| **Monsters** | 122（参考源码总数） | **47** 个 `MonsterDef`（Act 1 Overgrowth **29 / 29 = 100%**，经 `allOvergrowthMonsters_modeled` 内核核证） | [Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean) |
| **Encounters (Act 1 Overgrowth)** | **22**（`4` Weak + `12` Regular + `3` Elite + `3` Boss） | **22 / 22 (100%)**（全量 `overgrowthActSpec` 幕抽签、XXH64 遭遇 RNG、Dread 缩放与 `Expedition.startOvergrowthEncounter`，经 `overgrowthEncounters_nodup` 与 `allOvergrowthEncounterMonsters_modeled` 内核核证） | [Encounters/Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) |
| **Hooks** | **154** 公开静态钩子 | 全量快照/存活管线（另含 `46` 卡牌钩子、`6` 钩子附魔、`1` 怪物钩子、`1` 药水钩子） | [Hook/Registry.lean](../Sts2Model/Hook/Registry.lean) · [Content/Registry.lean](../Sts2Model/Content/Registry.lean) |
| **Characters & Pools** | 6 角色 | **6 / 6 (100%)** 局外 `CharacterTemplate` / `CharacterPoolData`；**6 / 6** 战斗生成池 | [Characters/Verify.lean](../Sts2Model/Content/Characters/Verify.lean) · [CombatPools.lean](../Sts2Model/Content/CombatPools.lean) |

- **后续接力拆解**：怪物（75）、遗物/能力、更多古神/事件与 10 张严格边界卡的详细认领路线与避坑说明，见 [交接与续做路线图](./handoff.md)。

- **717 全量造牌入口**：`Sts2Model/Content/Registry.lean` 通过 `instantiateCard` 与 `lookupCardUpgrade` 统一覆盖全部 717 张卡牌；`inheritsEmptyOnPlay` 卡（`Spore Mind` 等）具备显式空程序并走完整费用与归堆逻辑，未建模卡牌（`onPlay := none`）在严格回放与 `Expedition` 中显式拒绝，绝不静默跳过。
- **版本源码行为清单与版本比对**：[model_behavior_inventory.json](model_behavior_inventory.json) 记录全部 **1,527** 个具体模型（717 卡、316 遗物、304 能力、68 药水、122 怪物）的源码文件、基类、覆盖成员与行号，由轻量化 Roslyn 工具 [tools/Sts2VersionAudit/](../tools/Sts2VersionAudit/Sts2VersionAudit.csproj) 生成与比对，仅作源码索引，不计为可执行覆盖：

```bash
dotnet build tools/Sts2VersionAudit/Sts2VersionAudit.csproj --nologo
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --inventory
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --diff old.json new.json
```
