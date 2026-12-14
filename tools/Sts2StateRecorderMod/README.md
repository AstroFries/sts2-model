# `Sts2StateRecorderMod` — STS2 全局完整状态与动作录制 Mod（轨道 A）

本工具为 `sts2_ideal` 提供零侵入、无本地硬编码路径依赖的《杀戮尖塔 2》（Slay the Spire 2）全局状态与行为录制 Mod。

- **Mod ID**：`Sts2StateRecorder`（产出 `Sts2StateRecorder.dll` + `mod_manifest.json`）
- **`affects_gameplay`**：`false`（纯只读观测，不修改任何 RNG、状态或卡牌/遗物逻辑）
- **零本机路径强依赖**：默认使用仓内轻量级 `sts2` / `0Harmony` 元数据桩（`Version=0.0.0.0`）完成独立编译，运行时由游戏原生 `ModManager` 与 .NET 9 `AssemblyLoadContext` 自动绑定到实机程序集；亦支持通过环境变量 `STS2_DATA_DIR` 或 `-p:Sts2DataDir=...` 指定实机 DLL 目录编译。

---

## 1. 编译与安装

### 1.1 独立编译（无需指定游戏安装路径）

```bash
dotnet build tools/Sts2StateRecorderMod/Sts2StateRecorderMod.csproj -c Release --nologo
```

从 `tools/Sts2StateRecorderMod/bin/Release/net9.0/` 只需部署两个文件：
- `Sts2StateRecorder.dll`
- `mod_manifest.json`

### 1.2 部署到游戏目录

将上述两个文件复制到《杀戮尖塔 2》安装目录下的 `mods/Sts2StateRecorder/` 文件夹中：

```text
<Slay the Spire 2 游戏根目录>/
├── mods/
│   └── Sts2StateRecorder/
│       ├── Sts2StateRecorder.dll
│       ├── mod_manifest.json
│       └── recorder_config.json   # (可选) 自定义输出目录
└── state_recordings/              # 默认录制文件输出目录
    └── run_<yyyyMMdd_HHmmss>_<seed>.delta.ndjson.gz
```

### 1.3 自定义录制输出路径（可选）

按以下优先级决定录制文件的保存目录（默认不写在 `mods/` 内，避免游戏启动递归扫描 `.json` 清单）：
1. 环境变量 `STS2_RECORDER_OUTPUT_DIR`；
2. `Sts2StateRecorder.dll` 同级目录下的 `recorder_config.json`（格式：`{"output_dir": "/path/to/recordings"}`）；
3. 默认值：`<游戏根目录>/state_recordings/`。

---

### 1.4 默认无损压缩与还原

从 1.2 开始，每次新开局或读档只生成一个 `.delta.ndjson.gz`。首帧、每隔 128 步和 `combat_setup` 存完整 JSON；其他步从上一行复制相同字节并存入变化部分，差分不划算时仍存完整行。每步独立 Gzip 压缩、写完刷新。启动游戏前设置 `STS2_RECORDER_COMPRESSION=none` 可改存旧格式 `.full.ndjson`，默认值为 `delta`。

[时间线检视器](../../contrib/timeline_viewer/) 直接读取两种格式。要逐字节恢复完整 NDJSON，在仓库根目录运行：

```bash
uv run python contrib/timeline_viewer/recording.py "<录制目录>/run_example.delta.ndjson.gz"
```

命令不覆盖已有文件。仅当最后一帧因中断而截断时，可加 `--recover` 保留此前校验通过的事件。仅用 Gzip 解包得到的是帧流，不是完整事件流。

### 1.5 版本对照

第一条事件的 `version_metadata` 包含：

- `recorder_version`：构建时的 `mod_manifest.json` 版本。
- `model`：`version` 来自 `lakefile.toml`，`git_commit` 是构建仓库的提交（不包含未提交改动），`game_version`、`game_commit`、`assembly_mvid`、`assembly_sha256` 来自 `scripts/decompile_reference.py` 的参考基线。
- `runtime`：游戏 `release_info.json` 中的版本、提交和 `main_assembly_hash`，以及运行时加载的 `sts2.dll` 的 MVID 和文件 SHA-256。不是构建时引用的桩或本地 DLL 版本。
- `version_match` 对比游戏版本与提交，`assembly_match` 对比 MVID 与 SHA-256。缺失信息为 `null`，不匹配不阻止录制。版本只用于筛选和诊断，恢复不依赖模型推演。

### 1.6 可选的 RNG 消费审计（1.3 起）

启动游戏前设置环境变量 `STS2_RECORDER_RNG_AUDIT=1`，并确保游戏进程继承了该变量。默认不安装 RNG 补丁；开启后会显著增加事件数和 I/O，建议仅用于排查差分。首条事件的 `version_metadata.rng_audit` 为 `off`、`enabled` 或 `partial`（部分钩子安装失败，查看游戏日志）。旧录像没有此字段，不能根据缺少事件推断零消费。

- 每次成功推进游戏 `Rng` 的计数器，写一条不含 `state_snapshot` 的 `rng_consumed`。沿用事件头的 `seq`、`combat_index`、`combat_step_idx`、`active_action_id`、`active_action_class`；没有执行中动作时，动作字段为空。
- `payload` 保存 `scope`、`stream`、`stream_id`、计数器 `before` / `after`、`operation`、具名 `parameters` 和 `result`。64 位无符号值仍是十进制字符串，单精度结果另有 `result_f32_bits`。例如，洗牌时一次 `NextInt` 的参数可能是 `{"maxExclusive":10}`。
- `run` / `player` 流名对应快照里的 RNG 枚举名（如 `Shuffle`、`MonsterAi`、`Rewards`）。模型专属流、具名临时流和全局 `Chaotic` 分开标记；能确定归属时附 `player_net_id` 或 `combat_id`。`local` / `Unbound` 表示未绑定的临时流。用同一录像中的 `stream_id` 区分同名实例，不能跨局比较该编号。
- 观察的是推进计数器的基础操作，不是上层包装或底层随机数生成器的内部迭代。选取随机元素记录实际抽取下标的 `NextInt`；高斯采样记录各次 `NextDouble`，不会重复计入包装调用。只覆盖录制文件打开期间的调用。随机结果是观测证据，不能当作玩家输入传给模型。

## 2. 轨道 A 录制覆盖范围

初始化、`run_started` 到 `run_cleanup` 共用 `session_id` 和连续 `seq`，同秒同种子重开追加文件名后缀，不覆盖旧文件。还原后每行是一个完整 UTF-8 JSON 对象。

**主线对照方式**：保留 `sts2_ideal.full_recorder.v1` 逐事件完整快照。它是实机观测数据，不是 `TraceCodec` 的 `WireTraceBundle`，不能直接传给 `sts2sim --inspect`。`fnv1a_checksum_hex` 是录制器的局部摘要（战斗中取回合、阵营、生物血量/格挡/能力及玩家能量/星，局外仅幕与楼层），不是完整快照或 Lean Timeline 校验和。新字段不能从旧记录中推断，尤其不要把缺失的 RNG 状态当成零。

### 2.1 录制的事件种类 (`event_kind`)

| 类别 | `event_kind` | 触发时机与携带信息 |
|---|---|---|
| **全局/局生命周期** | `run_initialized_new`<br>`run_initialized_from_save`<br>`run_started`<br>`run_ended`<br>`run_cleanup` | 新开局、读档、开局时的解锁输入、胜负和清理前状态。官方存档可用时附 `run_state.canonical_serializable_run`，其中 `acts[].rooms` 是各幕抽签顺序，当前幕 `saved_map` 是原生地图。`map_changed` 参数为 `clear_drawings`，不代表重新抽图。 |
| **层数/地图/房间切换** | `act_entered`<br>`room_entered`<br>`room_exited`<br>`map_changed`<br>`map_vote_changed` | 进幕、进出房间、地图重生成、地图坐标投票变化；附带房间栈 (`room_stack`) 与完整存档快照 |
| **战斗与回合阶段** | `combat_setup`<br>`combat_began`<br>`turn_started`<br>`player_ended_turn`<br>`player_unended_turn`<br>`about_to_switch_to_enemy_turn`<br>`turn_ended`<br>`combat_creatures_changed`<br>`combat_won`<br>`combat_ended` | 战斗初始化、开始、回合开始/结束、玩家点击/取消结束回合、切入敌方回合、生物增减（召唤/死亡/逃跑）、战斗胜利与结束 |
| **`GameAction` 全生命周期** | `action_enqueued`<br>`action_before_execute`<br>`action_paused_for_player_choice`<br>`action_ready_to_resume_after_choice`<br>`action_resumed_in_queue`<br>`action_resumed_after_choice`<br>`action_just_before_finished`<br>`action_after_execute`<br>`action_cancelled` | 每个玩家/钩子动作（出牌、喝药、弃药、结束回合、地图移动、选遗物、`GenericHookGameAction`）从入队、执行前、因选牌暂停、唤醒恢复、完成前、完成后到取消的全过程及前后完整状态快照 |
| **微观战斗历史流 (18 类)** | `combat_history_entry` | 实时捕获 `CombatManager.Instance.History` 新增的每一条微观事件（`CardPlayStarted`、`CardPlayFinished`、`CardDrawn`、`CardDiscarded`、`CardExhausted`、`CardGenerated`、`CardAfflicted`、`CreatureAttacked`、`DamageReceived`、`BlockGained`、`EnergySpent`、`MonsterPerformedMove`、`OrbChanneled`、`ArrowShot`、`PotionUsed`、`PowerReceived`、`StarsModified`、`Summoned`），**每条微观事件均附带当步完整 `state_snapshot`** |
| **玩家交互与选牌** | `player_choice_reserved`、`player_choice_received`、`card_select_cmd_choice` | 用 `(player_net_id, choice_id)` 对齐预留与收到的结果，允许远端结果先到、预留后无选择。暂停记录 `cancel_play_card_actions`，恢复请求记录旧、新动作 ID。 |
| **局外房间交互** | `event_began`、`event_vote_changed`、`event_option_chosen`、`merchant_entered`、`merchant_entry_purchased`、`merchant_purchase_failed`、`merchant_exited`、`rest_site_began`、`rest_site_option_before`、`rest_site_option_after` | 事件选项的玩家、原文键及遗物；每位玩家的货架、基础价和折后价、交易前后库存（含补货）、火堆可用选项和结果。 |
| **奖励与宝箱** | `rewards_set_began`、`reward_selected`、`reward_resolved`、`card_reward_rerolled`、`rewards_set_skipped`、`rewards_skipped_during_room_exit`、`treasure_votes_changed`、`treasure_relics_awarded` | `rewards_set_began.rewards`（在 `payload` 内）是入栈前的初始候选，`reward_states` 是当时已有的栈。按玩家、`set_id` 和 `reward_instance_id` 对齐嵌套奖励；`reward_selected` 表示尝试，`reward_resolved.success` 才是结果。宝箱区分预测投票与实际分配。 |
| **联机校验和与同步快照** | `checksum_generated`<br>`state_diverged` | 捕获原版 `ChecksumTracker` 在每个 Action 后及 5 个回合阶段生成的 32 位引擎校验和、上下文、原版 `NetFullCombatState` 以及 64 位 FNV-1a 校验和 |

### 2.2 战斗外部输入

从 `action_before_execute.payload.action` 读取实际开始执行的动作，不重复消费排队、恢复、完成记录。`input_kind` 在 1.3 起标记输入种类，旧版仍可按 `action_class` 识别；不要解析 `summary`。`owner_id` 是玩家网络 ID，`target_id` 是可空的战斗生物 ID。

| `input_kind` | 结构化输入 |
|---|---|
| `play_card` | `combat_card_index`、`card_model_id`、`target_id`。编号不是手牌位置。 |
| `use_potion` / `discard_potion` | `potion_index`、`was_enqueued_in_combat`；使用时还有 `target_id`、`target_player_id`。 |
| `end_turn` / `undo_end_turn` | `turn_number`。 |
| `choice` | 单独读取 `player_choice_received.payload` 的 `player_net_id`、`choice_id`、`choice_type`，按类型读取 `indexes`、`combat_cards[].combat_card_index`、`deck_cards[].DeckIndex`、`canonical_cards`、`mutable_cards` 和 `mutable_card_owner` 或 `target_player_id`。 |

### 2.3 每步 `state_snapshot` 冗余状态深度

- **实例与引用**：`instance_id` 由录制器按对象身份在本次会话内分配，不能跨读档比较，也不等于 `combat_card_index`、牌堆下标或 Lean 分配的 ID。`deck_version_id` 指向永久牌，`clone_of_id` 指向克隆源。打出记录用 `play_id` 配对开始和结束，用 `card_instance_id` 关联同名牌、伤害来源和选牌结果。能力、遗物的私有字段中的卡牌引用、附魔计数及箭槽引用可据此对照 `InternalData`，字段名仍来自游戏。
- **局外与遭遇**：`run_started.payload.players` 给出各玩家解锁输入；`run_state.room_cursors` 是当前幕各房间队列的访问次数，个人和共享遗物袋的 `mp_fallback` 保留多人备用队列顺序。`combat_setup.payload` 独立记录遭遇 RNG、标签与按创建顺序的 `spawns`（槽位、原始血量、多人缩放后血量和初始 AI 状态），不能用后续含召唤物的生物列表代替。初始状态可能是分支，实际首招看 `next_move`。
- **多人及额外回合**：对照 `combat_state.players` 中的 `turn_number`、`ready_to_end`、`can_back_out`、`ready_for_enemy_turn`，以及 `players_taking_extra_turn`、`pending_loss_room_id`、`synchronizer_ids.pending_choices`。动作改号后仍可用动作的 `instance_id` 关联。
- **精度零损失**：所有 64 位无符号整数（`seed_u64`、RNG `s0..s3`、`net_id`、`fnv1a_checksum_u64`）均以十进制字符串编码；所有 32 位浮点概率（`card_rarity_odds`、`potion_reward_odds`、`UnknownMapPoint` 五类房间权重）同时导出浮点值、`f32_bits`（`uint32`）与 `f32_hex`（完美对齐 `Sts2Model/Run/Odds.lean` 的 `Float32.toBits`）。
- **怪物 AI 状态机 (`monster.move_state_machine`)**：导出私有 `_currentState`、`_initialState`、`_performedFirstMove`、`StateLog` 招式历史、`NextMove` 及其全部 `Intents`、怪物专属 `Rng` (`counter`, `s0..s3`) 以及怪物子类自定义私有字段。
- **能力内部状态 (`powers[*].internal_data` & `custom_fields`)**：完整递归导出 `PowerModel._internalData` 私有数据对象、`AmountOnTurnStart`、`SkipNextDurationTick`、`TypeForCurrentAmount`、`Applier`/`Target` `CombatId`、`DynamicVars` 及能力子类私有字段。
- **5 大战斗牌堆 (`Hand`/`Draw`/`Discard`/`Exhaust`/`Play`) 与主牌组 (`master_deck`)**：每张卡包含 `CombatCardIndex`、`EnergyCost`（含 `Canonical`、`Base`、`CostsX`、`CapturedXValue`、`AmountToSpend` 及私有 `_localModifiers` 列表）、`StarCost`（含私有 `_temporaryStarCosts` 列表）、`Keywords`、`Tags`、`BaseReplayCount`、`ExtraReplayThisTurn`、`ExhaustOnNextPlay`、`ShouldRetainThisTurn` (`_hasSingleTurnRetain`)、`IsSlyThisTurn` (`_hasSingleTurnSly`)、`Affliction`、`Enchantment`、`SavedProperties`、`DynamicVars` 及卡牌子类私有字段。
- **多玩家并发队列 (`action_queues`)**：导出 `NextActionId`、`ActionExecutor` 暂停/运行状态、当前执行 Action、各玩家 `ActionQueue` 内部队列与 3 个取消标志位（`isCancellingPlayCardActions`、`isCancellingPlayerDrivenCombatActions`、`isCancellingCombatActions`）以及 `_actionsWaitingForResumption` (`oldId -> newId`)。
