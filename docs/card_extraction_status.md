# 卡牌与模型行为覆盖现状快照

规则来源为 STS2 `v0.113.1`（`d09d48e5`）的本地反编译 C# 参考树（`reference/sts2/`）。静态目录、基础实例构造与完整可执行行为分属不同层次：

| 模型类别 | 全量静态目录 / 实例化覆盖 | 当前已建模可执行数 | 审计命令 / 位置 |
|---|---:|---:|---|
| **Cards (`CardDef`)** | **717 / 717** | **717 / 717 (100%)**（基础与升级均覆盖；6 大角色卡池、Colorless、Tokens、Special 全量建模，经 `allCardDefs_allModeled` 纯内核核证） | `lake exe sts2sim --audit-card-programs` / [Cards/Verify.lean](../Sts2Model/Content/Cards/Verify.lean) |
| **Relics** | **316**（不含辅助选择器 `VakuuCardSelector`） | **316 / 316 (100%)**（`197` 战斗钩子 + `316` 局外 `RunRelicBehavior`；`6/6` 初始、`48/48` 职业、`118/118` 共享与 `101/101` 单人古神遗物全覆盖，经 `allCatalogRelics_perm` 与 `allCatalogRelics_modeled` 纯内核核证） | [Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean) · [Content/Registry.lean](../Sts2Model/Content/Registry.lean) · [Content/Relics/Run.lean](../Sts2Model/Content/Relics/Run.lean) |
| **Powers** | **304**（不含 4 个 `Temporary*Power` 抽象基类，含 22 项临时属性） | **304 / 304 (100%)**（`282` 项显式注册于 `powerEntries` + `22` 项 [Temporary.lean](../Sts2Model/Content/Powers/Temporary.lean)，经 `powerEntries_length`、`allCatalogPowers_perm`、`powerEntries_nodup` 与 `allCatalogPowers_modeled` 纯内核核证） | [Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean) · [Content/Registry.lean](../Sts2Model/Content/Registry.lean) |
| **Potions** | **68**（参考源码总数） | **68 / 68 (100%)** `PotionDef`（50 通用 + 18 角色，`allPotionDefs_length = 68`）+ `1` 药水钩子（`FAIRY_IN_A_BOTTLE`） | [Potions/Verify.lean](../Sts2Model/Content/Potions/Verify.lean) · [Potions/Hooks.lean](../Sts2Model/Content/Potions/Hooks.lean) |
| **Monsters** | 122（参考源码总数，含未启用/测试桩） | **114** 个 `MonsterDef`（四幕 `Overgrowth 29` / `Underdocks 22` / `Hive 26` / `Glory 27` 全部 100% + 事件与召唤怪物，`allMonsterDefs_length = 114`） | [Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean) |
| **Encounters & Ancients** | 四幕共 **80** 遭遇 + **8** 古神 | **80 / 80 (100%)**（`Overgrowth 22`、`Underdocks 20`、`Hive 20`、`Glory 18` 幕抽签与启动）+ **8 / 8** 古神标准单人原生抽签与已解析访问 | [Encounters/Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) · [Underdocks.lean](../Sts2Model/Content/Encounters/Underdocks.lean) · [Hive.lean](../Sts2Model/Content/Encounters/Hive.lean) · [Glory.lean](../Sts2Model/Content/Encounters/Glory.lean) · [Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean) |
| **Events** | **62**（原版普通与共享事件总数） | **62 / 62 (100%)**（`Overgrowth 13/13`、`Underdocks 12/12`、`Hive 10/10`、`Glory 9/9`、`Shared 19/19`，经 `vanillaEventEntries_length = 62` 与 `vanillaEventEntries_nodup` 纯内核核证） | [Content/Registry.lean](../Sts2Model/Content/Registry.lean) · `Content/Events/*` |
| **Hooks** | **154** 公开静态钩子 | 全量快照/存活管线（另含卡牌钩子、钩子附魔、怪物钩子、药水钩子） | [Hook/Registry.lean](../Sts2Model/Hook/Registry.lean) · [Content/Registry.lean](../Sts2Model/Content/Registry.lean) |
| **Characters & Pools** | 6 角色 | **6 / 6 (100%)** 局外 `CharacterTemplate` / `CharacterPoolData`；**6 / 6** 战斗生成池 | [Characters/Verify.lean](../Sts2Model/Content/Characters/Verify.lean) · [CombatPools.lean](../Sts2Model/Content/CombatPools.lean) |

- **里程碑与后续维护**：核心静态目录与行为建模（卡牌 `717/717`、遗物 `316/316`、能力 `304/304`、药水 `68/68`、事件 `62/62`、四幕遭遇 `80/80`、角色 `6/6`）已全部达成 100% 覆盖；完整波次历程与后续版本追赶指南见 [交接与续做路线图](./handoff.md)。

- **717 全量造牌入口**：`Sts2Model/Content/Registry.lean` 通过 `instantiateCard` 与 `lookupCardUpgrade` 统一覆盖全部 717 张卡牌且 **717/717** 均已具备可执行 `onPlay`（`inheritsEmptyOnPlay` 卡如 `Spore Mind` / `Guilty` / `Byrdonis Egg` 显式保留空程序并走完整费用与归堆逻辑，未知卡牌 ID 严格报错）。
- **版本源码行为清单与版本比对**：[model_behavior_inventory.json](model_behavior_inventory.json) 记录全部 **1,527** 个具体模型（717 卡、316 遗物、304 能力、68 药水、122 怪物）的源码文件、基类、覆盖成员与行号，由轻量化 Roslyn 工具 [tools/Sts2VersionAudit/](../tools/Sts2VersionAudit/Sts2VersionAudit.csproj) 生成与比对，仅作源码索引，不计为可执行覆盖：

```bash
dotnet build tools/Sts2VersionAudit/Sts2VersionAudit.csproj --nologo
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --inventory
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --diff old.json new.json
```
