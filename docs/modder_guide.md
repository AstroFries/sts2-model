# Slay the Spire 2 Mod 开发者 Lean 4 逻辑验证指南

本指南面向《杀戮尖塔 2》（STS2）Mod 开发者，介绍如何利用 `sts2_ideal` 中的纯 Lean 4 形式化引擎与独立不变量证明集，在动手写 C# Harmony/ModHelper 补丁或实装前，于数学层面预先验证自定义能力、遗物、卡牌与钩子的安全性与原版一致性。更多整体架构细节参见 [架构与扩展指南](./architecture.md)。

定位原版实现时，先从同版本安装的 `sts2.dll` [重建本地 C# 参考树](../README.md#从本机安装重建-c-参考源码)。反编译表达式有歧义时，在 ILSpy 中对照同一 DLL 的 IL；原版程序集和反编译产物均不入库。

---

## 1. 工程结构与设计原则

`Sts2Model.Content.prepareSeededRun "FJCF0ZF4J1M1" .dreadA10 ["SILENT", "FOOL", "IRONCLAD"]` 返回 `Except String SeededRun`。`.standardA10` 与 `.dreadA10` 均支持 1–4 个席位，`run.party` 顺序决定各自的命名随机流；输入假定全解锁、全部幕和首领已发现。只有 `.soloA0 ["FOOL"]` 这一类单人 A0 开局可继续用 `let s ← run.toExpedition map` 接入 `s.enterNativeAncient run.first.rooms`。不要再次初始化遗物袋。

```text
sts2_ideal/
├── Sts2Model/
│   ├── Core/         # Dec 定点十进制、Enums、ModelId、Bit-exact RNG (SplitMix64 + Xoshiro256**)、SortedList
│   ├── Model/        # Cost、Card、Power、Creature、Orb、Player、CombatState/RunState、18+9 History、InternalData
│   ├── Hook/         # Registry (154 hooks)、分组 HookBehavior、RunBehavior (`RunRelicBehavior`)、ModHelper 注册表、Pipeline
│   ├── Command/      # AttackCommand、CreatureCmd、CardCmd、PowerCmd、OrbCmd、PlayerCmd、OstyCmd、ArrowCmd
│   ├── Mechanics/    # Orbs、Necrobinder (Osty/Doom)、Regent (Stars/Forge)、Fool (Arrow)、Melody、Dread
│   ├── Multiplayer/  # 多玩家并发 ActionQueueSet 与 PlayerChoiceSynchronizer
│   ├── Combat/       # EffectM 续体单子、CardExec、GameAction 队列、MonsterAI 状态机、TurnLoop
│   ├── Replay/       # Timeline（seek / forkTimeline / switchViewer / 64 位 FNV-1a）、TraceCodec/
│   ├── Run/          # 7 个通用局外引擎模块：Map、Odds、Rewards、Merchant、Acquisition、Rooms、Expedition
│   ├── Catalog/      # 静态目录 Relics (316) / Powers (304) / TemporaryPowers (22) 与 Verify.lean
│   └── Content/      # Cards/ (717 CardDef)、Powers/、Relics/、Potions/、Monsters/、Characters/、Encounters/、Registry
├── Sts2Proofs/       # 10 个独立形式化证明模块（全项目零 sorry / zero axiom / zero native_decide）
├── Sts2Tests/        # 独立测试套 (`lake test`)：780 项单元/见证测试 + 2,461 条黄金回归向量 (`Data/*.tsv`)
├── Sts2Sim/          # 极简可执行 CLI (`lake exe sts2sim`)
├── scripts/          # `decompile_reference.py` 与原生存档只读审计测试 (`test_*_audit.py`)
├── tools/            # `Sts2VersionAudit/` (Roslyn 版本行为索引/diff) 与 `Sts2StateRecorderMod/`
├── contrib/          # 归档外围工具与 Mod 示例 (`contrib/examples/ModTemplates.lean` 等，不参与默认核心构建)
└── docs/             # architecture.md、card_extraction_status.md、handoff.md、modder_guide.md、traceability.md
```

核心工程约束：
1. **四库分离与核心纯洁性**：核心 `Sts2Model/` 仅建模 STS2 原版规则与通用无 UI 时间线原语，绝不包含业务启发式分析器或特定搜索算法（且绝不导入 `Sts2Proofs` / `Sts2Tests` / `Sts2Sim` / `contrib/`）；下游参考示例如 [ReplayAnalyzerExample.lean](../contrib/examples/ReplayAnalyzerExample.lean) 归档于 `contrib/`，严格建构在公共 API 之上。
2. **纯粹 Lean 4.36.0（零 `Mathlib`）**：编译快速轻量，仅使用标准库与核心 Tactics（`omega`、`simp`、`decide`）。
3. **双精度与浮点严格分离**：所有遵循 C# `System.Decimal` 的金额/伤害/格挡/费用使用精确有理定点数 [Dec](../Sts2Model/Core/Dec.lean) 建模；而原版显式使用 32 位浮点的 `CardRarityOdds` 与 RNG 序列同时提供 [IEEE-754 `Float32` / `UInt64` 位精确模型](../Sts2Model/Run/Odds.lean) 以对齐 C# 行为。
4. **无禁用公理**：`Sts2Model/`、`Sts2Proofs/`、`Sts2Tests/` 与 `Sts2Sim/` 内严格禁用 `sorry`、`axiom` 与 `native_decide`，一切性质均经 Lean 内核直接检验。

---

## 2. 快速上手与常用命令

```bash
# 1. 编译全量 Lean 模型、证明、测试驱动与 CLI
lake build
lake build sts2test

# 2. 一键运行全量 780 项单元/见证测试 + 2,461 条黄金回归向量
lake test

# 3. 审计全量 717 卡牌行为覆盖及导出/验证 Trace
lake exe sts2sim --audit-card-programs
mkdir -p .agent_works
lake exe sts2sim --export-sample-trace .agent_works/sample_trace.json
lake exe sts2sim --inspect .agent_works/sample_trace.json --verify --viewer 2 --seek 2

# 4. 可选：使用 Roslyn 版本审计器生成并对比 C# 行为清单
dotnet build tools/Sts2VersionAudit/Sts2VersionAudit.csproj --nologo
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --inventory
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --diff docs/model_behavior_inventory.json docs/model_behavior_inventory.json
```

---

## 3. 在 Lean 4 中建模并验证自己的 Mod（四大模板实战）

[contrib/examples/ModTemplates.lean](../contrib/examples/ModTemplates.lean) 收录了四个归档的可仿写 Mod 建模示例模板，展示 Power、Relic、Card 以及多 Mod 协同注册与契约证明写法（如重新启用请对照 [architecture.md](./architecture.md) 调整至最新模块导入）。

### 3.1 模板一：自定义 Power（遵守 `ValueProp` 动力隔离）

假设你要实现一个 Mod 能力 `BloodthirstPower`：“当拥有者当前生命值不超过最大生命一半时，其打出的动力攻击伤害 × 1.5（`Dec.ofScaled 15 1`）。”

在 Lean 中通过覆盖 `HookBehavior.neutral` 来描述其行为：

```lean
def modBloodthirstPowerId : ModelId := ⟨"MOD_EXAMPLE", "BLOODTHIRST_POWER"⟩

def modBloodthirstBehavior : HookBehavior :=
  { HookBehavior.neutral with
    modifyDamageMultiplicative := fun ctx _ _ props dealer _ =>
      match dealer, ctx.ownerId with
      | some d, some oid =>
          if d.id == oid && props.isPoweredAttack && d.currentHp * 2 ≤ d.maxHp then
            Dec.ofScaled 15 1
          else Dec.one
      | _, _ => Dec.one }
```

紧接着可以立即在 Lean 中证明两个安全契约：
- `modBloodthirst_unpowered_safe`：若 `!props.isPoweredAttack`，倍率为 `Dec.one`（不会误伤中毒、反伤、生命流失等无动力伤害）。
- `modBloodthirst_factor_nonneg`：无论当前属性状态如何，倍率输出恒非负（绝不导致负伤害翻转成回血）。

### 3.2 模板二：自定义 Relic（护甲外生命流失封顶）

假设你想设计遗物 `AegisWard`：“每次装备者受到生命流失（`ModifyHpLostAfterOsty` 阶段）时，最多损失 5 点 HP。”

```lean
def modAegisWardRelicId : ModelId := ⟨"MOD_EXAMPLE", "AEGIS_WARD_RELIC"⟩

def modAegisWardBehavior : HookBehavior :=
  { HookBehavior.neutral with
    modifyHpLostAfterOsty := fun ctx target amt _ _ _ =>
      match ctx.ownerId with
      | some oid => if target.id == oid then Dec.min amt (Dec.ofNat 5) else amt
      | none => amt }
```

可证明的遗物契约：
- `modAegisWard_caps_at_five`：对宿主产生的输出恒 `≤ Dec.ofNat 5`。
- `modAegisWard_monotone_le`：输出永远 `≤` 原始输入量（绝不会把本来小于 5 的伤害放大成 5）。

### 3.3 模板三：自定义 Card（手牌资源校验与牌堆守恒）

Regent 风格的费星双资源攻击牌 `modStarStrikeCardId`（由 `mkModStarStrike` 构造 2 能量 + 1 星辰卡牌）：
1. 构造 `CardInstance` 后可将其代入 `CombatState`；
2. 利用通用的 `CardPiles` 定理与 `modStarStrike_pile_and_resource_safe`，证明打出此牌检查 `canPlay` 通过后，`spendResources` 的能量与星辰消耗量必然各自不超过玩家现有资源（零下溢），且从手牌移入弃牌堆的 `moveCard` 操作严格保留玩家战斗总牌数不变。

### 3.4 模板四：多 Mod 共存与 `ModHelper` 注册校验

真实环境中玩家往往同时开启数十个 Mod。使用 [ModHookRegistry](../Sts2Model/Hook/ModHelper.lean) 与 [ModPoolRegistry](../Sts2Model/Hook/ModHelper.lean)：
- `ModHookRegistry.subscribeCombatHooks` 使用 `insertSubscriberSorted`（按 Ordinal 字符串严格比较、去重插入）保证多 Mod 无论先加载哪一个，触发顺序完全一致；
- `ModPoolRegistry.concatModelsFromMods` 一旦执行拼池即冻结对应 `poolKey`（`isFrozen = true`），后续调用 `addModelToPool` 均为空操作（`modHelper_pool_freeze_monotonic`）；
- `modComposition_safe` 示例展示了上述三条静态保证的联合证明写法。

修改每回合的起手抽牌量时，在 `HookBehavior` 中优先使用 `modifyHandDraw`；所有普通修正先于 `modifyHandDrawLate`。只有让向零截断值发生变化的监听者才会收到 `afterModifyingHandDraw`，最后由抽牌命令对正数向上取整。`RingOfTheSnake` 与 `BagOfPreparation` 只影响各自持有者的首回合，可叠加；卡牌或药水的普通抽牌不经过这条修正管线。

### 3.5 脱机无 UI 多人时间线底座与独立下游扩展示例

如果你在编写**多人复盘时间线 Mod**、**对局分析工具**或需要在脱离 Godot UI/动画的无头环境中做反事实推演，核心库已经为你准备好通用基础设施，无需自己重造协议轮子（回归用法见 [TimelineTests.lean](../Sts2Tests/TimelineTests.lean)）：
1. **关键帧归档、随机跳转与通用分叉原语**：使用 [Timeline.lean](../Sts2Model/Replay/Timeline.lean) 中的 `buildArchive vanillaEffectEnv initSt events keyframeStride viewer` 归档任意局内/局外事件，用 `seek` 跳回任意事件号、用 `forkTimeline` 在任意节点分叉重放替代事件后缀、用 `switchViewer` 切换检视玩家视角（`keyframe_seek_exact_equivalence`、`forkTimeline_exact_equivalence` 与 `viewer_switch_preserves_seek_and_checksum` 保证状态及 64 位 FNV-1a 校验和严格一致），同时每条 `TimedCombatHistoryEntry`（[History.lean](../Sts2Model/Model/History.lean)）均自带精确 `stepIdx` 供下游任意查询；
2. **自定义/长尾机制平滑接入**：在 [EffectM.lean](../Sts2Model/Combat/EffectM.lean) 中用一等续体单子与正交 `CombatStep` 描述常规卡牌/药水/怪物 AI，对尚未手写建模的 Mod 事件或复杂特殊效果，直接插入 `TimelineEventKind.opaqueStep`（携带 `OpaqueStateDelta`）实现混合无头重放；
3. **版本化外部 JSON Trace 线协议（实机 Mod ↔ Lean 无缝对接）**：通过 [TraceCodec.lean](../Sts2Model/Replay/TraceCodec.lean)（`schemaVersion = 1`），游戏内 `.NET 9` C# 录制 Mod 可把 `WireTraceBundle` 导出为 JSON（所有 64 位无符号整数 `runSeed`、`rng.s0..s3`、`checksum` 均以十进制字符串编码避免双精度浮点 `2^53` 截断，并由 [ReplayTimeline.lean](../Sts2Proofs/ReplayTimeline.lean) 证明事件层双向无损与关键帧审计完备性），随后在命令行直接执行：
   ```bash
   lake exe sts2sim --inspect .agent_works/match_trace.json --verify --viewer 2 --seek 3
   ```
   即可在脱离 Godot/游戏本体的纯命令行中校验全部关键帧 FNV-1a 校验和、切换检视视角并跳转检查任意一步完整状态；
4. **如何作为独立下游项目构建特定分析器（归档参考）**：具体业务层的分析与求解（例如局后迟打易伤扫描 `analyzeMissedVulnerable`、针对敌我总血量的 `branchCounterfactual`、有限步联机斩杀搜索 `findLethalActionOrder` 及专属案例见证定理 `late_vulnerable_counterfactual_witness`）并未硬编码进核心库，而是作为**独立的下游参考示例**归档放置在 [ReplayAnalyzerExample.lean](../contrib/examples/ReplayAnalyzerExample.lean) 中。你在开发自己的 Mod 分析工具时，直接参照该思路在独立项目/命名空间内调用核心公共 API 即可。

`vanillaEffectEnv` 是唯一默认原版卡牌环境；`EffectEnv.cardEffect` 返回 `none` 表示没有程序，`some []` 才表示已确认的空行为。增加牌面时选择生成或手写，不为同一 ID 注册两份 `OnPlay`。缺行为的出牌不会扣费，回放停在首个出错事件。只做近似探索时，可显式传入 `exploratoryVanillaEffectEnv` 或使用 `--inspect FILE --approximate`；该选项不能和 `--verify` 同用。外部 Trace 仍是 `schemaVersion = 1`。

从第三幕战斗中途恢复时，战斗快照的 `isDread` 控制 Queen 开场与 Test Subject 连击，和 `ascensionLevel` 独立。Test Subject 在第二形态用 `monsterEscalation` 表示已复活次数、`monsterMovesPerformed` 表示已用过的 Multi Claw 次数；前两形态还需写入 `monsterShouldDisappearFromDoom: false`。普通模式和默认会因 Doom 消失的怪物可分别省略 `isDread` 和 `monsterShouldDisappearFromDoom`。

逃跑怪物的动作使用 `.escapeActor`，由共享 `escapeCreature` 在清除能力与移出战斗前回收箭；没有出牌来源，也不派发死亡反应。v1 可选字段 `combat.escapedCreatures` 用普通实体记录保存已离场的活体；`findCreature`、战斗目标和钩子不包含它们。`--observe-combat` 可查看各步的逃跑名单，旧版 FNV 校验和不单独覆盖该字段。

显式耗尽一张带 Ethereal 的牌不等于因 Ethereal 耗尽：Dark Embrace 只将后者留到手牌清理后抽取。v1 可选字段 `darkEmbraceEtherealCount` 是该能力实例尚未消费的事件数，不是要抽的牌数；缺省为零。

同一次耗尽中，遗物按持有顺序结算。Burning Sticks 每场首次耗尽自己的技能牌时生成副本，手满则入弃牌堆；Joss Paper 每累计五次从牌堆抽一张，Ethereal 触发留到清手后计算。v1 用遗物 `counter` 保留 Joss Paper 余数（跨战斗）及 Burning Sticks 的本场使用标记，`jossPaperEtherealCount` 保存 Joss Paper 尚未结算的次数，缺省为零。Forgotten Soul 对当时可击中的一个随机敌人造成 1 点可格挡、无动力伤害。

抽牌堆空且弃牌堆非空时，普通抽牌和批次自动出牌经同一个重洗入口。The Abacus、Whittling Knife、Biiig Hug 在牌进入抽牌堆后依持有顺序触发，分别获格挡、施加 Aim、随机插入一张 Soot；开局洗牌不触发这三个回调。自动出牌从抽牌堆移牌不算抽牌。Speedster 仅响应自己一侧的非起手抽牌；Corrosive Wave 响应自己实际抽到的每张牌，包含起手抽牌，并在持有者所在参与侧回合结束时移除。

Poison 在持有者参与的一侧开始时结算：存活对手的每层 Accelerant 增加一次触发，总次数不超过当时的 Poison 层数。每次独立扣血，绕过格挡，受 Buffer 等实际损血修饰；持有者存活才执行减层。Snecko Skull 只增加其持有者亲自施加的 Poison；Envenom 和 Concoct 使用动力攻击的实际受伤者，完全格挡不触发，替挡的 Osty 会接收 Poison。

Automation 每次实际抽牌只推进该牌所有者的计数；Cacophony 也计入队友的实际抽牌。两种能力每次施加都独立，不合并层数或计数。v1 能力的 `drawsUntilTrigger` 省略时分别从 10 和 33 开始。Pocketwatch 的 `counter` 是本回合已完成的出牌次数，`pocketwatchPlayedLastTurn` 是上回合的次数；自动出牌实际完成时也计数，禁止出牌分支不计数。

Panache 在自己的施加牌完成时启用，每个实例独立计五次己方完成出牌，参与侧回合末重置。v1 用 `playsUntilTrigger` 保存已启用实例的剩余次数；省略或为 `null` 表示尚未启用。Shuriken、Kunai 和 Ornamental Fan 每累计三张自己的攻击牌触发一次，Nunchaku 则每十张尝试获能，计数跨战斗保留。一次多段攻击和一次无箭射击各算一次已完成的攻击牌；自动出牌完成也计数。

Kusarigama 每三张自己的已完成攻击牌对一名当前可击中的随机敌人造成 6 伤害；Letter Opener 每三张自己的已完成技能牌对当时可击中的所有敌人造成 5 伤害。两者均可被格挡，不算攻击命令，也不推进 Impaled。计数按玩家在 v1 遗物 `counter` 中保存。

Permafrost 在每场战斗首次完成自己的能力牌时给 7 格挡；Tuning Fork 每完成十张自己的技能牌给 7 格挡，余数跨战斗保留。两者沿用遗物 `counter`。Ripple Basin 在持有者未完成攻击牌的参与侧回合末给 4 格挡；即使没射出箭，已完成的攻击牌仍挡住触发。部分回放没有该回合已完成攻击的证据时，严格模式拒绝推断。三者均为无动力格挡。

Bone Flute 在自己的 Osty 完成整个攻击命令后给予 2 无动力格挡。多段只给一次，完全格挡仍触发；主人亲自攻击、队友的 Osty 攻击、原本没有可攻击的 Osty 或战斗已经结束均不会获得格挡。

Suck 按一次伤害命令一组回执计数，不按受伤者人数计数。同组有 Osty 的回执时，它移除该宠物主人的回执，再按仍有未格挡伤害的组数获得力量。Painful Stabs 读取轮到自己的回执，每次有未格挡伤害的玩家回执生成相应层数的 Wound 到该玩家弃牌堆。因此监听顺序可决定 Osty 溢伤是否产牌，但不会改变已造成的伤害。

Razor Tooth 在自己的攻击牌或技能牌每段完成后升级该战斗实例，包含实际完成的自动出牌。当前段仍用旧数值；下一段或重抽后的出牌使用新数值。已选好的归堆位置不变；战斗正在结束则跳过升级，缺失的升级程序会报错。

Burst、Duplicator、One Two Punch、Ki Verse、Signal Boost、Tag Team、Echo Form 和 Throwing Axe 增加同一次支付的结算次数。每段有独立的开始/完成记录和选牌；只最后归堆一次。Echo Form 查持有者本回合第一段的开始记录，缺少前史时严格拒绝。

Transfigure 给选中的战斗实例增加 Replay，并把非 X、非负基础费用的能量费在本场战斗内加 1；Soldier’s Stew 给指定玩家所有带 Strike 标签的战斗牌加 Replay。v1 牌可携带 `baseReplayCount`、`extraReplayThisTurn` 与 `replayEnchantment`（`modelEntry` 为 `GLAM` 或 `SPIRAL`，`disabled` 缺省为 `false`）。回合结束只清 `extraReplayThisTurn`；Glam 首次完成后失效，不影响已确定的后续段。旧版校验和不单独覆盖这些字段。

Sword Sage 的层数变化改写拥有者五个战斗牌堆中已有王剑的 Replay；新锻造的王剑入战时获得当前层数，克隆沿用原实例的 Replay，不重复叠加。移除能力时只扣除它自己的层数。

Hammer Time 在本人的锻造结算完成后，为每名仍存活的队友锻造同样数值；即使队友也有 Hammer Time，转发的锻造也不会再次转发。Furnace 和 Fencing Manual 在己方侧回合开始时（起手抽牌之后）走同一命令，Fencing Manual 仅限首回合。

Hidden Gem 与基础 True Grit 只在有可选牌时使用独立的 `combatCardSelectionRng`，单选候选也消耗一次。v1 快照缺这条随机流且必须采样时严格拒绝。True Grit+ 由玩家选牌，不消耗随机数。

Bookmark 在常规清手之后、回合费用修饰失效之前，从持有者保留的非 X、局部费用为正的牌中用同一随机流抽一张。减 1 持续到该实例打出。Well-Laid Plans 阻止持有者清手，不为队友保留牌，也不会在回合末减层。

Slumbering Essence 在 Ethereal 和手牌末效果结算后、清手前，对仍在持有者手牌中的附魔实例减 1 费，持续到打出。不要求这张牌有 Retain；同一实例跨回合可累加，且 Bookmark 读取的是减费后的费用。v1 用 `enchantment: {"modelEntry":"SLUMBERING_ESSENCE"}` 表示；`GLAM` 和 `SPIRAL` 仍兼容 `replayEnchantment`，同一张牌不可同时给出两个字段。

Adroit 在每段牌面结算后、记录出牌完成前获得 `amount` 点动力格挡；即使 `amount` 是 0，仍可触发 Stretch。Nimble 给该来源牌的格挡加 `amount`；Sharp 给动力伤害加 `amount`；Instinct 将动力伤害基础值乘二。后三者在战斗能力和遗物修饰前结算；只走上限修饰的溅射不会重复吃伤害附魔。四者使用 v1 的 `enchantment` 字段，`amount` 为整数、缺省为 0。

Corrupted 将动力伤害基础值乘 1.5，每段牌面后令持有者自己受到 2 点无动力、穿甲伤害。即使该段击杀最后一个敌人仍结算自伤；若持有者死于自伤，不记录该段完成。Momentum 在每段牌面后把 `amount` 加入该战斗实例的 `momentumDamage`，后续段读取累积值；Vigorous 则只在该实例尚未禁用时加 `amount`，首次完成该实例即禁用，不会改变已确定的重播段数。

Swift 在牌面之后抽 `amount` 张，Sown 则获得 `amount` 点能量。两者使用常规命令，受阻时也会在该实例完成出牌后禁用，所以同一次 Replay 不会再次触发。v1 在 `enchantment` 中保留 `amount` 与 `disabled`；不会改变其他附魔实例。

Goopy 每段出牌按当前 `amount - 1` 增加牌的格挡，在该实例完成后再加一层；从永久牌入战的副本也使对应永久牌加一。Burning Sticks 等普通克隆复制层数，不能回写永久牌。v1 的 Goopy 卡必须显式携带 `deckVersionId`：数值指向 `players[].deck` 内的永久牌实例，`null` 表示确认没有链接；缺字段或无效链接直接拒绝。`keywords` 仍表示实时关键词；例如从原版已施加的 Goopy 读取输入时需保留其 Exhaust。以上字段不改变 v1 校验和。

`ExpeditionAction.obtainRelic` 接收已经确定的非战斗房遗物获得结果；不替场景生成古神选项、扣除商店价格或读取 v1 战斗快照。Pael’s Claw 为合格的 Defend 永久牌全量施加 Goopy。Tri-Boomerang、Punch Dagger 与 Gnarled Hammer 的手动选择使用永久牌实例 ID；自动选择时省略参数，Gnarled Hammer 手动确认零张时传入 `some []`。未知获得效果或不合法的选择会拒绝整步。

卡牌奖励候选进入晚期修饰后，选中的牌仍会单独经过入组修饰；从快照恢复的已生成奖励不会走前一阶段。Fresnel Lens 只给直接获得格挡且尚无附魔的牌附加 Nimble 2；Molten、Toxic、Frozen Egg 分别处理攻击、技能、能力。奖励的 `noHookUpgrades` 可以跳过预览升级，不能取消领取时的合法升级。已创建的商店候选可用 `modifyRunCards … .merchant` 运行同一层，不生成价格或货架。

在 `RunNavigationState.playerRngs` 中以玩家 ID 显式提供 `nonCombatGeneration` 与 `rewards` 的当前状态。Beautiful Bracelet 从前者取一次子种子（空牌组也推进），在所有合格永久牌完整洗牌后取前四张。Wing Charm 从后者为每批非空合格奖励抽一张；Glitter 不消耗随机数。缺少实际要用的流会拒绝操作，不会重置或替用其他流。此接口不负责从原版局外存档恢复 RNG。

Silken Tress 获得时移除单人当前金币，对首批卡牌奖励附加 Glam；Silver Crucible 升级前三批卡牌奖励并关闭首个宝箱的正常生成。奖励生成后提交次数，领取、跳过或恢复已生成选项均不会再消耗。v1 的 `counter` 对这两件遗物表示已用次数，`treasureRoomsEntered` 单独保存 Silver Crucible 的宝箱到访数。局外金币目前只建模单人。

Lava Lamp 在战斗房间的奖励生成阶段升级全部可升级候选，只排除持有者实际受到过可格挡 HP 损失的战斗。v1 为该遗物保存 `counter: 0`（未受合格伤害）或 `counter: 1`（已受）。字段缺省时，不把回放前缀默认为无伤；若奖励有可能被升级，模型明确拒绝。全格挡、Osty 完全代承和 `Unblockable` 不改变该标记。

Demon Tongue 首次在持有者一侧实际受伤后按本次 HP 损失治疗，穿甲自伤也算，致死回执不触发。Beating Remnant 在 Osty 分摊后用已结算的 HP 损失计算 20 HP 的剩余额度。两件遗物只随各自持有者开始回合复位。v1 `counter` 分别存本回合是否已触发（0/1）和已损失的 HP；从战斗中段恢复时需要提供此值，不凭空当作未触发。

Emotion Chip 在抽牌后检查持有者**上一玩家回合编号**下的伤害回执，不按敌方/我方或轮数过滤，也不要求掉血量为正。满足条件时按槽位触发各球被动，受 Gold-Plated Cables 等次数钩子影响。回放从中段开始时，已观察到的合格回执足以触发；若仍缺此前证据且该窗口未完整观测，开回合会明确报错。v1 快照仍不保存既有球队列或额外球槽；带球场景从空球队列开始回放，以角色原版基础容量初始化（Defect 为 3，其他原版角色为 0）。

Pen Nib 在第十次攻击牌开始时绑定该牌实例，只翻倍由持有者或其 Osty 发出的、以该牌为来源的动力伤害。未绑定且计数为九时，尚未进入 Play 的牌在预览中可以显示双倍伤害。v1 `counter` 是十进制余数，`attackToDoubleCardId` 是可选的绑定；这不表示 v1 初始快照可以恢复任意进行中的出牌。

Intimidating Helmet 在持有者的每段出牌开始时，若结算能量值至少为 2，给予 4 无动力格挡。Ivory Tile 在每段完成后，若该值至少为 3，通过能量命令获得 1 能量。自动出牌可以未支付却有能量值；Replay 每段读取同一份凭据，不重新支付或重新取 X。

Confused 只在拥有者实际抽到牌时随机修改该牌的本场费用。Snecko Oil 先令目标抽七张，再随机修改其当前非 X、非负基础费用的手牌；药水修饰只保留到回合结束或该牌打出。含 Confused 或 Snecko Oil 的 v1 战斗快照必须提供独立的 `combatEnergyCostsRng`；不可用目标 RNG 或初始局种子替代已推进的费用流。

---

### 3.6 从一场遭遇推进到下一间房

用 [`Expedition.step`](../Sts2Model/Run/Expedition.lean) 提交地图坐标、遭遇、战斗输入或奖励操作。`Except.error` 不返回任何后继；保留原状态即可重试。战斗从永久牌组成独立实例，结束后只提交永久状态。多选手牌的动作可暂停；用 `answerCardChoice` 回传本次预订的玩家、同步 ID、实例 ID，不能用手牌位置替代。示例见 [`ExpeditionTests`](../Sts2Tests/ExpeditionTests.lean)。它不生成地图、房型、遭遇或奖励 RNG，也不把 v1 Trace 当作局存档。

药水奖励传入 `.potion modelId`，通过 `.claimPotion rewardIndex` 填首个空槽。满槽时奖励保留待处理；用战斗外的 `.discardPotion slot` 腾出原槽，或用 `.skipReward` 跳过。领取和丢弃不抽随机数；下一场用 `.combatInput (.usePotion slot target)`。这不生成掉落、扩充药水栏或支持战斗外使用。

普通 A0 遭遇也可用 `Expedition.standardRewardPools`：传入保持原顺序、已经按解锁和资格筛选的**完整**卡牌与药水候选池，交给胜利转移滚出金币、药水和三张牌。不要同时传已填充奖励，也不要只传已建模的候选。末幕首领不会抽取默认奖励；精英、逃跑后的金币比例、奖励替换、教学以及改变池或奖励的未建模遗物不在范围内。

全部 6 名原版角色均可使用通用的 [`CharacterPoolData`](../Sts2Model/Content/Characters/SharedPools.lean) 与 `Expedition.initializeCharacterNativePools` / 各角色专属入口（如 [`silentRewardPools`](../Sts2Model/Content/Characters/Silent.lean)、`Expedition.initializeIroncladNativePools` 等，见 [Characters/Verify.lean](../Sts2Model/Content/Characters/Verify.lean)）从已揭示的 Epoch 档案构建候选池。卡牌按原版顺序应用 Epoch 与多人资格，药水先职业池、后共享池。可选的精确卡牌模板只用于领取：缺构造或效果的牌仍占有原版抽选位置，报价保留原 ID 和升级结果；选中时才拒绝，不重抽。

单人 A0 角色可在进第一间房前用 `Expedition.initializeCharacterNativePools`（或对应 `initializeSilentNativePools` 等）初始化普通奖励和个人、共享遗物袋（底层通用入口为 `Expedition.initializeNativeRunPools`）。提供已揭示 Epoch 后，调用 `Expedition.step .stockCharacterMerchant` 生成报价；地图、古神选项仍可由调用者提供。其他单人 A0 场景可用 `.stockNativeMerchant pools` 传入有序候选与遗物资格。报价只推进玩家 Shops 流；购买按已报价的槽扣费。变价遗物和补货不在此范围。

用 [`Expedition.startVantomBoss`](../Sts2Model/Content/Encounters/Acts.lean) 启动已进入的一幕 A0 首领房。对于 Act 1 Overgrowth 的全部 22 个遭遇（含弱/普通/精英/Boss 与 Dread 变体），现可直接通过通用 [`generateActRooms`](../Sts2Model/Run/Rooms.lean) + [`overgrowthActSpec`](../Sts2Model/Content/Encounters/Overgrowth.lean) 生成整幕 `ActRoomSet`（按原版 `GrabBag` 标签去重、首局教学序、Boss 发现序、Epoch 门控与 A10 Double Boss），再用 [`Expedition.startOvergrowthEncounter`](../Sts2Model/Content/Encounters/Overgrowth.lean) 按 `Rng.forEncounter`（bit-exact XXH64 种子）与 `prepareSpawnEntries` 一键进入战斗（行为回归见 [OvergrowthWave2CTests.lean](../Sts2Tests/OvergrowthWave2CTests.lean)）。

一幕 Overgrowth 的 `Expedition.startFuzzyWurmCrawlerWeak` 同样接受已进入的普通房和已解析奖励。按 Niche 流抽取单只敌人的生命（A8 改区间）；先 Acid Goop、后 Inhale 加 7 力量、再两次 Acid Goop，之后重复。酸液基础伤害独立按 A9 缩放。

`Expedition.startNibbits` 的 `.weak` 生成单只 Nibbit，首招 Butt；`.normal` 以前、后槽顺序生成两只，分别以 Slice、Hiss 起手。它们使用同一行动循环，不因同伴死亡而改首招。重放保留已解析的当前招式；缺失该状态时不按单只版本猜测。

`Expedition.startShrinkerBeetleWeak` 消耗 Niche 流抽取甲虫生命。甲虫首招施加无限 Shrink，再交替 Chomp 和 Stomp；Beetle Juice 对敌人施加 4 层。Shrink 只影响持有者的动力攻击，有限层数在持有者一侧回合结束时减少；真实死亡的非玩家施加者会移除其 Shrink。回放需要有效的层数和施加者 ID，不猜来源。

标准单人局在幕起点调用 `s.enterNativeAncient rooms`，其中 `rooms` 是 `generateActRooms` 返回的 `ActRoomSet`。八位古神均直接使用表中已选的 `ancient`，按本局种子抽出三个显示槽，不再消耗 `UpFront`。Sea Glass 的角色自动抽取；Dusty Tome 展示时仍须提供玩家 `Rewards` 流。缺少古神、幕不匹配、重复进入、Blitz、修改器或多人都会报错。

若已知显示结果，调用 `s.enterResolvedAncient id offers`，不重新抽签。`offers` 依显示顺序传三个 `ModelId.mkRelic`；只有 Orobas 在没有可升级的初始遗物和初始卡时，第三槽传 `orobasLockedOption`。Neow 前两槽为正面选项，最后一槽为诅咒选项，治疗从零生命起算。Darv 仅二幕可提供 Ectoplasm 和 Sozu，Dusty Tome 只能在最后一槽。

用 `s.step vanillaEffectEnv (.chooseAncientRelic slot)` 领取，槽位从 0 开始。`AncientSpec.supportedPickups` 列出可领取项，拒绝未实现效果。Tanx 的 Tri-Boomerang 若有超过三张可附魔攻击牌，必须提交三张不同的永久牌实例，例如 `.chooseAncientRelic 2 (some [8, 1, 4])`；恰好三张时省略选择。成功后 `.leaveRoom`。

若领取后进入 `.relicCardChoice`，用 `.chooseRelicCard (some 0)` 选第一张，或 `.chooseRelicCard none` 跳过。Scroll Boxes 进入 `.relicBundleChoice`，必须用 `.chooseRelicBundle 0` 或 `.chooseRelicBundle 1` 选一整包；Dingy Rug 不会加入无色牌。Calling Bell 进入 `.rewards`，用 `.leaveRewards` 返回。等到 `.ancient .settled` 后再离房。

Orobas 展示 Sea Glass 时用 `s.enterResolvedAncient "OROBAS" offers (some silentCharacterId)` 传入事件已抽出的角色。须为已解锁的其他角色；只有自己可用时传自己。领取后 `.chooseRelicCards [14, 0]` 按顺序选最后和第一张，`[]` 跳过；不能重复。Darv 展示 Dusty Tome 时就要有 `Rewards` 流，即使不选。Kaleidoscope 还需 `NonCombatGeneration`，两组奖励分别选或跳过。

Pael’s Wing 用 `.sacrificeCardReward i` 代替 `.chooseCard`，关联奖励另传选项下标。每两次献祭立即从遗物袋领取一次。Neow’s Sacrifice 即使没有空药水槽也会加入 Guilty；第五场战斗结束移除。Toasty Mittens 和 Choices Paradox 可让回合开始暂停，检查 `pendingCard` 并通过 `.answerCardChoice` 回答，再继续出牌。

二幕起点可调用 [`Expedition.enterPael`](../Sts2Model/Content/Encounters/Ancients.lean)（经由通用 `Expedition.enterAncient paelAncient offers`），其中三件已解析的遗物按原版池顺序给出。Pael’s Growth 可给永久牌附加 Clone，之后在营火使用 `.restClone` 复制所有带该附魔的牌。持有 Meat Cleaver 时用 `.restCook [4, 1]` 移除两张不同的可移除牌并增加 5 点最大生命；持有 Pumpkin Candle 时用 `.restKindle` 增加 5 场充能。

三幕同样走 [`Expedition.enterNonupeipe`](../Sts2Model/Content/Encounters/Ancients.lean)（经由通用 `Expedition.enterAncient nonupeipeAncient offers`）、`.chooseAncientRelic slot` 和 `.leaveRoom`。三个已解析选项来自一个池，可按任意原版显示顺序提交，但不能重复；Beautiful Bracelet 要求至少四张能附 Swift 的永久牌。已支持领取 Diadem、Antler、Bracelet、Glitter、Signet Ring、Jewelry Box、Looming Fruit 与 Delicate Frond。Darv 还可领取 Snecko Eye、Velvet Choker、Black Star 和仅限二幕的 Sozu，Tanx 还可领取 Crossbow、Iron Club、Throwing Axe 和 Tanx’s Whistle。

普通事件奖励已确定后，用 `.obtainRelic (ModelId.mkRelic "EMBER_TEA")` 领取，不要手造无计数器的遗物实例。Ember Tea 生效五场，Bone Tea 仅升级下一场的首手；Fake Venerable Tea Set 在进入营火后蓄能，下次能量重置时消耗。此入口不替事件结算选项或代价。

固定选牌的古神选项传**永久牌实例 ID**。例如第二槽为 Empty Cage 且可移除牌超过两张时，用 `.chooseAncientRelic 1 (some [4, 1])`；不能重复或选择 Eternal。若可选数量不超过要求，原版自动全选，此时只传 `.chooseAncientRelic 1`。同一规则用于 Pomander、Yummy Cookie、Precise Scissors、Precarious Shears 和 Biiig Hug。

Sand Castle、Fragrant Mushroom 领取时以及 War Hammer 精英战胜利时，必须提供 `PlayerRunRngs.nonCombatGeneration`，即使没有可升级牌也消耗一次父流。`.upgradeRandomDeckCards` 的类型过滤器为 `Option CardType`（不限类型用 `none`，限技能用 `some .skill`）。带伤害的领取优先走 `Expedition.step`，直接调用 `obtainRunRelicWithState` 时需传 `behaviors := some env.behaviorReg`，以结算减伤与防死。

固定赠牌用 `.grantDeckCards "RELAX" 2`，逐张创建永久实例。直接调用 `obtainRunRelicWithState` 时要传 `cardFactory := env.cardFactory`，缺失卡牌会报错。Preserved Fog 先按上面的规则移除三张再加 Folly；Sere Talon 先减 9 点生命上限再加三张 Wish。Bing Bong 会复制 Dolly’s Mirror 加入的牌，但不会复制自己的副本；Darkstone Periapt 对每张新入堆的诅咒分别生效。

Alchemical Coffer、Phial Holster 和 Delicate Frond 需要 `standardRewardPools.potions`（职业池在前、共享池在后）与玩家 `nonCombatGeneration`。前者只填四个新槽，第二件给一个新槽并向最早的空槽放两瓶，第三件在战斗开始时逐瓶补满。Sozu 拒绝获得新药，不会清空已有药水。

通过 `Expedition.step` 领取 Lost Coffer 时提供玩家 `rewards` 流与卡牌、药水池。先抽三张候选牌再抽药水，显示时药水是第 0 项、选牌是第 1 项。逐项领取或跳过后 `.leaveRewards` 回到 `.ancient .settled`，再 `.leaveRoom`。Small Capsule 的遗物在展示时就从袋中移除，跳过不放回。Dream Catcher 在营火治疗后提供遭遇牌，结算后返回原营火。

用 `Expedition.startTunnelerWeak` 启动已进入的二幕普通房。潜地格挡跨回合保留；打破时替换下一次行动为一轮眩晕，之后回到 Bite。未破盾则一直使用 From Below。奖励仍由调用方给出。

`Expedition.startInsatiableBoss` 接受已进入的二幕首领房和已解析奖励。第一招先为各玩家挂独立沙坑，再把三张 Frantic Escape 随机放入抽牌堆、三张放入弃牌堆。沙坑在敌方回合晚阶段先倒数，到零强制击杀其目标和该玩家的 Osty；打出 Frantic Escape 为自己的实例加一，并使该牌本场费用增加一。

第三幕用 `generateActRooms gloryActSpec unlock upfront` 抽取房间，A10 传入 `(isDoubleBoss := true)`。`unlock.sharedAncientSubset` 是本幕分到的共享古神，不是完整共享池。首领按 Queen → Test Subject → Aeonglass 优先发现，第二首领从排除第一位后的候选中抽取。进入相应类型的单人房间后，用 `s.startGloryEncounter vanillaEffectEnv entry` 开战；`entry` 是遭遇 ID（如 `SCROLLS_OF_BITING_NORMAL`），不是怪物 ID。只需解析阵型时调用 `generateGloryEncounterMembers entry encounterRng asc`，不要传入 UpFront 或 Niche。

`Expedition.startAeonglassBoss` 用于标准无额外奖励的 Aeonglass 战。Withering Presence 每六次本人出牌向手牌生成一张 Wither；Increasing Intensity 提高现有及后续 Wither 的伤害，不增加普通升级等级。普通模式把新牌放入弃牌堆，Dread 多一张并放入抽牌堆。末幕首领不生成默认奖励；双首领时第一战离开奖励页后回地图，最后一战才可进入 Architect。标准 Aeonglass 在空奖励页用 `.leaveRewards`，再 `.enterFinalEvent` 和 `.confirmVictory`。通用 `.startEncounter` 将默认首领奖励和已解析的特殊附加奖励分开，末幕只允许后者。

[SilentVictoryFixture.lean](../Sts2Tests/Fixtures/SilentVictoryFixture.lean)（作为 `lake test` 中的 `replay_silent_victory_3_acts`）从原版 A0 猎手起始牌组开始，跨七战检查生命、金币、永久牌与战斗牌的关联、药水和命名随机流，最终由 Architect 确认整局胜利。固定路线给出已解析房间、库存和奖励，不生成原版地图，也不加载存档。

原生审核请分别运行 `--audit-run-history FILE`（schema 9，逐点有符号账目）和 `--audit-act-map FILE`（schema 16，当前幕地图与已走边）。退出码 `1` 是账目差异或路线错误，`2` 是不支持或输入错误。两项审核都不重演战斗。

## 4. 利用静态目录与统一内容库查找原版模型细节

编写兼容性 Mod 时经常需要检索原版卡牌构造、升级与能力/遗物元数据。[Sts2Model/Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean) 与 [Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean) 提供了经内核证明覆盖全量 **717 张卡牌 / 316 个遗物 / 304 个能力** 的 O(1) 查询入口：
- `lookupCardDef "SOVEREIGN_BLADE"` / `instantiateCard` / `lookupCardUpgrade`
- `lookupRelic "PAPER_PHROG"` → `Option RelicCatalogEntry`
- `lookupPower "DOOM_POWER"` → `Option PowerCatalogEntry`（含 `powerType`、`stackType`、`instanceType`、`allowNegative`）

若参考游戏版本更新导致 `reference/sts2/` 内容变动，只需先生成并对比版本行为差异：

```bash
dotnet build tools/Sts2VersionAudit/Sts2VersionAudit.csproj --nologo
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --inventory . .agent_works/new_inventory.json
dotnet run --no-build --project tools/Sts2VersionAudit/Sts2VersionAudit.csproj -- --diff docs/model_behavior_inventory.json .agent_works/new_inventory.json
```

再依据差异列表定点更新 `Sts2Model/Content/` 下对应卡池/能力/遗物文件并运行 `lake build && lake test`。

[行为清单](model_behavior_inventory.json) 记录 717 卡、316 遗物、304 能力、68 药水与 122 怪物共 1,527 个具体模型的 C# 定义、基类与覆盖成员；详见 [card_extraction_status.md](./card_extraction_status.md)。

静态目录与构造表覆盖全部 717 张卡牌，其中 **713/717** 已实现基础与升级双变体 `OnPlay`（4 张缺项）。`lake exe sts2sim --audit-card-programs` 逐张查询 [Content/Registry.lean](../Sts2Model/Content/Registry.lean) 并列出缺项；`inheritsEmptyOnPlay` 标记已核实继承原版空实现的卡，仍由共用规则处理 `Unplayable`、`Ethereal`、支付及归堆。

运行时升级查 `CardDef.upgradeOps` / `lookupCardUpgrade`：只升级现有战斗实例，保留身份、所有者和未被原版升级规则改写的费用修饰。自动出牌批次在任何牌开打前升级本批实例；需要的升级规则未建模时停止，和 `OnPlay` 是否已登记是两个不同的判断。

`Apotheosis` 升级自己的五个战斗牌堆并排除当前实例；`Armaments` 先获得格挡，基础版选择一张可升级手牌，升级版升级所有合格手牌。它们不改变关联的永久牌，也不把升级当成移堆或生成事件。

`Charge`、`Seance` 从抽牌堆选择，不取消原玩家的排队出牌；`Begone`、`Guards` 从手牌选择，取消原玩家排队出牌。替换留在原牌堆原位置，但使用新牌 ID 和新牌的构造数据。不要把替换当作抽取、弃置、耗尽，也不要把原牌的附魔、费用修饰或永久牌链接复制到新牌。

实现增加格挡的卡时，保留原版 `GainsBlock` 标记与当前 `CardPlay`。`Stretch` 在实际出牌开始时绑定，同一次出牌可得到多次增益；普通出牌后钩子只减去开始时的层数。纯预览不消耗层数；没有出牌上下文的真实格挡命令也不能冒充一次卡牌出牌。v1 Trace 应从未暂停的初始快照重放，而不是从已暂停的出牌中途重新初始化。

`initialState.combat.historyStartsAtCombatStart: true` 表示调用者确认快照位于战斗开始、未遗漏战斗历史；仅允许第 1 轮玩家侧，缺省为假。即使处于第 1 轮，已打过牌或遗漏起手抽牌记录的快照也不能标记为真。`THE_SHOT` 的牌快照以 `florescenceExhausted` 保存该实例的耗尽张数，严格执行区分缺值和 `0`。

主动弃牌可能触发 Sly 自动出牌；手牌清理和出牌归堆不会。v1 牌快照以 `singleTurnSly: true` 表示本回合临时 Sly，以 `keywords: ["sly"]`（可与其他关键词并列）表示持久的 Sly。Lean 回放中，自动出牌若发起选择，答复归选择者，恢复事件使用外层队列当前的行动编号，不新建一次付费出牌。

`Lost Lute` 在持有者出牌完成后，按本回合已经**开始**的出牌判定 Wah、Cho、Ki 是否首次出现。它与 `Cascade`、`Havoc` 都先把整批牌移到 Play，再自动出牌：不会触发抽牌监听，且首张的抽牌不能拿走同批保留的牌。`Havoc` 强制耗尽。触发 Lost Lute 的牌缺少历史前缀时严格回放拒绝；其嵌套选择沿用外层行动，下一普通监听者须等嵌套出牌结束。

`Violent Chord` 比较本回合第一条 Wah 开始记录的出牌身份，嵌套 Wah 不会抢走外层的首次触发。`Lullaby` 使用已完成的三类标签；v1 快照中的 `lullabyTriggered: true` 表示本回合已触发或首次施加时已集齐，缺省为 `false`。缺历史时，持有者需要查询标签的出牌会被拒绝；已锁存的 Lullaby 不查询，队友出牌也不查询该能力持有者的历史。

`Tune` 在玩家侧结束清手后只看持有者本回合是否完成过 Ki。`FREE_CARD_POWER` 的层数沿用普通能力快照；它只将持有者手牌或 Play 中的普通能量费归零。每次实际出牌在 `BeforeCardPlayed` 耗一层，包含原本零费、能量 X 和自动出牌，星费照付。

Fool 的 v1 快照以 `arrows` 保存每位玩家的槽状态。`IMPALED_POWER` 必须给出 `applierId`（生物 ID）、`amount: 1` 和 `impaled: {"slots": [1, 0], "hitCounter": 2}`（示例）；`slots` 是该施加者按附着先后排列的零基槽号，必须唯一且处于 `away`。缺少数据、重复绑定或通过 `opaqueStep` 直接改该能力均不能严格重放。`yahTriggered: true` 和 `skittishTriggered: true` 分别表示对应能力已经触发；省略视为 `false`。v1 校验和不含这些字段，机制验收另查伤害与格挡结果及实际回放帧。

`Rain Shot` 和 `Omnislice` 的主击与溅射是不同的直接伤害命令，但共用一个攻击上下文。雨箭在实际占槽后才开始该上下文，在附着结算后完成。两者都以第一条实际回执的格挡、扣血和过杀之和作为溅射基值，只重新应用伤害封顶；已经计入主击的 Vigor、巨化、力量或易伤不会重复计算。`Echoing Slash` 也只开一个上下文，每次击杀为该分组追加一轮。分组不生成 `CreatureAttacked` 历史，也不应用普通攻击的命中次数修饰。

`Recall`、`Uproot`、`Wrest` 只拔指定目标上属于出牌者的箭；目标只有其他玩家的箭时不启动后续效果。`Recall` 多候选时等待本次预订的 `playerChoice`，再用原动作编号执行 `resumeAction`；零或一个候选仍需恢复动作，但不发送选牌答复。

`Hobbling Shot` 在整个射击结算后才尝试施加 Weak 和 Vulnerable；射出的箭随后被毁仍算成功，无槽尝试则不施加。`Trick Shot` 在射击前查看可用槽，只把自己的默认弃牌改为回手；归堆修饰器随后才执行。因此射出最后一支箭后仍可回手，Rebound 仍留给下次走弃牌结果的位置计算。

`Voltaic`、`Anguish`、`Supermassive`、`Death March`、`Murder`、`Gold Axe` 读取统一战斗历史，不从当前牌堆或球槽猜测。抽牌事件记录是否为起手抽牌和所有玩家当时的回合号；同一全局轮次的额外回合会使旧事件不再属于当前回合。v1 JSON 初始战斗快照没有历史，缺失时这些牌在支付前拒绝。

`Finisher` 和 `Lunar Blast` 只数持有者本回合完成的相应类别；`FTL` 在攻击后读取本回合已完成的个人出牌数，不计自身或队友；`Rhythm Strike` 和 `Harmonic Shield` 数不同旋律。`Pull from Below` 与 `Tear Asunder` 读取整场战斗的虚无出牌和穿过格挡的实际受伤；`Helix Drill` 排除自身本次实际支付，`Radiate` 只累加本回合获得的星星，不扣已花掉的星星。v1 快照缺历史时也拒绝这些牌。

`Gang Up` 和 `Beat Into Shape` 按实际伤害接收者、攻击者、动力属性和回合戳找命中；完全格挡仍计数。`Beat Into Shape` 按原版从账面扣除本次命令的结果数。`Rend` 数非临时减益实例，不数其层数；`Dominate` 施加易伤后才读取目标实有层数，因此 Artifact 可以拦下新增量但不抹掉旧层。

v1 初始战斗中的 Osty 必须声明 `petOwnerId`（玩家 ID，不是生物 ID）；Sic ’Em 能力必须声明 `applierId`（施加者的生物 ID）。导入时不会猜测归属。`Rattle` 和 `Fetch` 仅在持有者有活着的 Osty 时读取历史；快照缺历史时该分支拒绝，无活着的宠物仍可打牌并正常跳过效果。

`Anger`、`Adaptive Strike`、`Undeath` 和 `Dual Wield` 克隆现有战斗牌，不从目录重建。副本保留升级和已有临时费用、清除一次性消耗标记，并通过统一生成命令入堆。`Adaptive Strike` 只给副本设定战斗内的绝对 0 费。

星费 X 是独立于能量 X 的支付记录：`Stardust` 在支付实际星费后应用 `ModifyXValue`；Chemical X 增加段数，不重复派发支付事件。v1 JSON 可选的 `starCostX`、遗物 `counter` / `isMelted`、卡牌 `keywords` / `tags` 和玩家 `arrows` 传递实例状态；旧快照字段缺失时不猜测这些状态。

v1 牌张快照用可选的 `canonicalCost`、`energyCostModifiers`（应用顺序）和 `temporaryStarCosts`（最新优先）保留费用。修饰记录使用 `endOfTurn` / `whenPlayed` 控制清理，省略时为 `false`；已过期的覆盖不会抹去仍生效的较早覆盖。旧 v1 缺字段仍可导入；原有校验和投影不变。

`Sovereign Blade` 的伤害来自该实例的实时锻造数值。只剩消耗堆里的王剑时，新王剑从 10 点基础伤害开始，但本次锻造也会强化旧王剑。`Seeking Edge` 的群攻目标由出牌解释器和整局入口共用。

临时属性能力先按原版继承关联基础属性，撤除时仅撤回对应层数。属性减益可以被 Artifact 抵消；临时 Thorns 在对方侧回合结束撤回，而非持有者的回合末。致死后 `PowerCmd.Apply` 与 `CardPileCmd.Add` 拒绝继续施加能力或移入战斗牌堆；卡仍可以从 Play 移除，也仍清理打出即失效的费用。

战斗药水从同一张原版生成表取得 `PotionProgram`，保留 `TargetType`、`Usage` 与能力施加者；选牌/选牌堆类药水走 `execUsePotionResumable` 与 `awaitChoice` 统一暂停恢复协议。选择队友时，抽牌、能量和能力给队友；Reptile Trinket 只为使用者叠加临时力量。目标无效或标注 `.automatic`（`FAIRY_IN_A_BOTTLE`）时动作取消且不消耗库存；缺 `OnUse` 程序时严格回放停止，不以空程序代替。`FAIRY_IN_A_BOTTLE` 通过 `afterPreventingDeath` 按槽位防死并回调 `AfterPotionUsed`，`ENTROPIC_BREW` 使用局外生成池与每玩家 `nonCombatGenerationRng`。

`Huddle Up`、`Energy Surge`、`Rally`、`Plot`、`Self Deprecate` 和 `Glimpse Beyond` 走同一套同侧存活玩家遍历，不把 Osty 算成玩家。团队生成牌保留实际接收者，生成事件仍归于施放者；满手的 Joy 进弃牌堆，Soul 按原版随机插入各自抽牌堆。

`Buffer` 在格挡及 Osty 重定向后介入。若此前的普通修饰器（如 Tungsten Rod）已把整数 HP 损失压为 0，Buffer 不消耗；否则在真正扣血前消耗一层。Osty 溢伤另对原目标执行同一管线。

`Fruit Juice` 提高接收者的生命上限，并按实际增加值治疗；`Blood Potion` 用接收者当前上限计算治疗。`Brightest Flame` 先给能量、抽牌，再按原版削减自身上限；溢出当前生命的部分走有牌来源、不可格挡的扣血，不消耗 Buffer。

`Metronome` 只统计持有者成功入槽的球；恰好第七次结算一次无动力、可格挡群伤。进入战斗房间和战斗胜利时重置计数。

`Flechettes` 只数出牌时手里的技能；`Fiend Fire` 与 `Flak Cannon` 先快照并逐张消耗，再用快照长度攻击。Flak Cannon 排除已在消耗堆的状态牌；若消耗钩子先使战斗结束，攻击和随机选敌都不启动。

提取器保留 `DamageCmd.Attack` 与 `CreatureCmd.Damage` 的区别。`Thumbscrew` 在攻击命令开始时只给持有者的多段攻击牌增加一段。反伤致死只停止后续段数，不取消已经开始的这段群攻的其余目标。

---

## 5. 添加 Lean 可执行测试与黄金回归向量

### 5.1 增加单元或见证测试
1. 按领域在 [Sts2Tests/VanillaTests.lean](../Sts2Tests/VanillaTests.lean)、[TimelineTests.lean](../Sts2Tests/TimelineTests.lean)、[ExpeditionTests.lean](../Sts2Tests/ExpeditionTests.lean) 或 [WitnessTests.lean](../Sts2Tests/WitnessTests.lean) 中新增 `(testName, Bool)` 测试项（并通过 [Core.lean](../Sts2Tests/Core.lean) / [Combat.lean](../Sts2Tests/Combat.lean) / [Cards.lean](../Sts2Tests/Cards.lean) / [Replay.lean](../Sts2Tests/Replay.lean) / [Run.lean](../Sts2Tests/Run.lean) 接入）；
2. 运行 `lake build sts2test && lake test`，确认输出 `Unit/Witness summary: N/N passed (failed=0)`。

### 5.2 增加向量回归用例
1. 在 [Sts2Tests/VectorEval.lean](../Sts2Tests/VectorEval.lean) 添加或扩展向量指令解析；
2. 将经原版源码或固定期望确认的 `<expected>\t<vector>` 行追加至对应的 [Sts2Tests/Data/*.tsv](../Sts2Tests/Data/core.tsv)，并同步更新 [Corpus.lean](../Sts2Tests/Corpus.lean) 中的预期计数；
3. 运行 `lake test`，要求 `Corpus summary` 全域通过且 `failed=0`。

---

## 6. STS2 Mod 开发高频避坑指南（基于形式化证明总结）

1. **误对非动力效果施加力量/敏捷/易伤/虚弱**
   - *依据定理*：`unpowered_ignores_powered_damage_modifiers`、`unpowered_ignores_powered_block_modifiers`（[DamagePipeline.lean](../Sts2Proofs/DamagePipeline.lean)）。
   - *实践建议*：自定义增伤/加甲钩子时务必检查 `props.isPoweredAttack` 或 `props.isPoweredCardOrMonsterBlock`，否则会让毒、反伤、`Unpowered` 生命损失等技能意外吃到倍率。

2. **假设多 Mod 的“加伤”和“乘伤”钩子位置可互换**
   - *依据定理*：`mod_additive_hooks_commute`、`mod_multiplicative_hooks_commute` 与反例定理 `mod_mixed_add_mul_noncommutative`（[HookSafety.lean](../Sts2Proofs/HookSafety.lean)）。
   - *实践建议*：不要在同一个 `ModifyDamageMultiplicative` 阶段里靠侧效应做加法，严格按阶段拆入 `modifyDamageAdditive` / `modifyDamageMultiplicative` / `modifyDamageMultiplicativeLate`；否则极易受 Mod 安装顺序影响而失衡（虽有 `ModHelper` Ordinal 排序兜底确定性）。

3. **在 `After*` 钩子里动态召唤随从或贴新 Power，却期望同轮钩子立刻回调它**
   - *依据定理*：`snapshot_ignores_newly_added_listeners`、`snapshot_skips_removed_listeners`（[HookSafety.lean](../Sts2Proofs/HookSafety.lean)）。
   - *实践建议*：`Hook.cs` 通过 `snapshotCombatListeners` 拍摄当拍监听器快照，并在分发每个监听器前检查 `isListenerAlive`。触发途中新增的单位/能力在本轮剩余钩子阶段中**不会被调用**，已被移除的则会被立即跳过。

4. **牌费局部减成负数后的全局 Hook 早返回机制**
   - *依据事实*：`Hook.cs:1626`（`if (originalCost < 0m) return originalCost;`）及 `CARD_COST` 向量回归。
   - *实践建议*：只要局部修正把牌费降到 `< 0`，战斗内全局费用修改钩子（`ModifyEnergyCostInCombat` / `Late`）将完全跳过不执行，随后外层再取 `max 0`。设计“本回合费用 +2”的负面状态/怪物能力时要注意它无法抬高已经被减到负数的牌费。

5. **`DieForYou` 与 `Osty` 溢伤传导 + `Unblockable` 分界**
   - *依据定理*：`dieForYou_ignores_unpowered`、`dieForYou_ignores_dead_osty`（[Mechanics.lean](../Sts2Proofs/Mechanics.lean)）及 `osty_redirection_conservation`（[DamagePipeline.lean](../Sts2Proofs/DamagePipeline.lean)）。
   - *实践建议*：`Unblockable` 跳过格挡（`unblockable_bypasses_block`），而对 Necrobinder 本体打出的动力攻击若由活 Osty 代挡，Osty 阵亡后的过量伤害 `overkillDamage` 仍会回流并扣减主人本体 HP（注意自身带有护甲封顶或 `Intangible` 时 `ModifyHpLost` 四阶段 `BeforeOsty` vs `AfterOsty` 的触发差异）。

6. **AllowNegative Counter Power 在负值时的 Artifact 判定**
   - *依据源码*：`PowerInstance.getTypeForAmount` 与 `PowerCmd.lean`、`artifact_blocks_visible_debuff`（[PowerSystem.lean](../Sts2Proofs/PowerSystem.lean)）。
   - *实践建议*：对于允许负数的计数能力（如可扣成负数的力量/敏捷），向对方施加负值时其瞬时类型会被判作 `Debuff`，因此能触发对方持有的 `Artifact` 并消耗 1 层人工制品将其格挡；但若是一个**不允许负数**且本身标为 Debuff 的能力收到负delta（如减少毒层数），类型反而会被视为 `Buff` 而绕过 Artifact。

7. **千万不要在 `Should*` 或 RNG 流里混用非确定性迭代顺序**
   - *依据定理*：`actionQueue_multiplayer_deterministic`（[Determinism.lean](../Sts2Proofs/Determinism.lean)）与 `unstableShuffle_deterministic`。
   - *实践建议*：STS2 支持多人联机确定性同步，凡遍历状态字典或从卡池/奖励池抽取条目，务必经 `DeterministicModelComparer` / 固定 ID 排序后再消费 `Rng` 子流；不要直接依赖无序集合遍历顺序。

### 按种子检查地图

调用 `prepareSeededRun` 一次后，把从零开始的幕索引传给 `run.generateMap`。在返回的 `nav` 上用 `travelable vanillaRunRelicRegistry` 列出下一步，再用 `previewStep vanillaRunRelicRegistry coord` 逐步验证路线。起点也算一步。CLI 的 `--seeded-map` 使用从 1 开始的幕序号。地图预览不会加载此前幕的奖励或执行恐惧领域选择。

### 从开局进入房间

用 `SeededRun.begin` 进入 Neow，读取每个 `PartySeat.progress.phase` 中的待选项。用 `PartyRun.choose` 提交个人动作。所有玩家返回地图后，把按席位排列的坐标列表传给 `travelParty`。共享事件使用 `PartyRun.sharedEvent`，每个元素包含该玩家的选项票及其个人选牌结果。

### 操作队伍战斗

从 `travelParty` 或 `PartyRun.sharedEvent` 返回的战斗房间调用 `startPartyCombat run`。向 `battle.act vanillaEffectEnv slot input` 传入从零开始的席位。出牌使用手牌实例编号，目标使用当前战斗的生物编号。

```lean
let battle ← startPartyCombat run
let waiting ← battle.act vanillaEffectEnv 0 .endTurn
let resumed ← waiting.act vanillaEffectEnv 0 .undoEndTurn
```

这个例子要求至少还有一位队友未结束回合。若 `battle.pending` 中有 `(actionId, choice)`，用选择者所在席位提交 `.answerCardChoice choice.chooser choice.choiceId result`。动作号只用于调度。其他玩家可在自己的出牌阶段继续操作。观察 `battle.outcome` 区分进行中、胜利和战败。当前入口停在战斗结果，尚未写回奖励。
