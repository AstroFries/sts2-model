# `contrib/` — 归档外围工具与下游示例

本目录收录非核心主库的实验工具、离线查看器与下游参考示例，**不参与默认核心 Lake 构建与测试**（`Sts2Model`、`Sts2Proofs`、`Sts2Tests`、`sts2sim`）。

> [!NOTE]
> 以下外围示例及实验环境基于 v0.2.0 架构重构前的早期接口归档；若后续决定重新启用，请先将其引用的旧模块（如 `Sts2Model.Sim.*`、`Sts2Model.Proofs.*`、`Sts2Model.Run.Silent*`）迁移对接至当前的 `Sts2Model.Content.*`、`Sts2Model.Combat.EffectM` 与 `Sts2Proofs.*` 公共 API。

| 目录 | 来源 | 说明 |
|---|---|---|
| [`timeline_viewer/`](timeline_viewer/) | 原 `tools/Sts2TimelineViewer/` | 已接入当前主线。实录随机检视、Lean 战斗差分、见证提取与无损残差归档 |
| `silent_rl/` | 原 `SilentRL.lean`、`SilentTraining.lean`、`check_silent_rl.py`、`silent_rl.md` | 固定课程单人猎手 JSONL 下游示例环境 |
| `observed_combat/` | [单步出牌差分](observed_combat/diff_card_plays.py)与 [Lean 执行器](observed_combat/CardStep.lean)使用当前接口；旧观测查看器与 Survivor 实验仍归档 | 对比实机与 Lean 的出牌结果 |
| `examples/` | 原 `ModTemplates.lean`、`ReplayAnalyzerExample.lean` | Mod 开发者模板与局后迟打易伤/反事实求解下游参考 |

## Wave 8：单步出牌差分

用 `lake build Sts2Model` 构建当前模型库后，在仓库根目录运行：

```bash
uv run python contrib/observed_combat/diff_card_plays.py --limit 2 reference/state_recordings/run_20261120_102944_05MF1ERX5VEU.full.ndjson
uv run python contrib/observed_combat/check_card_diff.py reference/state_recordings/run_20261120_102944_05MF1ERX5VEU.full.ndjson
```

第一条命令接受一个或多个本地录制文件，按文件流式读取，`--limit` 限制每份文件的出牌数（含未能比较的动作）。第二条以首个可直接对拍的普通出牌为基准，在临时副本中改变动作后能量、移除动作前随机流、改变战斗编号，检查差异定位与缺失分类。原始录制不入库。

- 只读录制 Mod 的 `sts2_ideal.full_recorder.v1` NDJSON，不读 `lean_slim_trace.v1`、旧版观测投影或 `--inspect` 的 Trace JSON。用会话、战斗序号和动作 ID 配对 `action_before_execute` / `action_after_execute`，只把前态与动作传给 Lean。各动作独立，不能据此推断整场连续一致。
- 面向标准单人、无交互的普通出牌。按当前原版卡牌定义和升级等级重建卡牌。比较能量、星星、五个有序牌堆（战斗实例 ID、牌名、升级等级）、生物生命/上限/格挡/能力层数，以及九条战斗 RNG 的计数和四个状态字。不核对整份存档、私有字段或完整历史。生成牌的新实例编号、特殊遗物及依赖内部状态的行为可能产生投影差异，必须回查原始录制后再判定为模型错误。
- 每行动作输出 JSON，`differences` 列出 `field`、`native`、`lean`。`match` 只表示选定字段一致；`mismatch` 表示字段不同，`rejected` 表示 Lean 拒绝实机已完成的出牌。`incomplete`（边界或字段缺失）、`unsupported`（如多人、Blitz、等待选牌）不计入末行 `compared`。退出码：全部一致 `0`，出现差异或拒绝 `1`，输入错误、工具失败或仅有未完成比较而无差异 `2`。
