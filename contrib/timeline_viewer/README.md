# STS2 时间线检视器

支持 [Sts2StateRecorderMod](../../tools/Sts2StateRecorderMod/) 的 `*.delta.ndjson.gz`、旧版 `*.full.ndjson`，以及归档后的 `*.full.ndjson.xz`，不必先解压。查看器会扫描录制目录及其下一层的 XZ 归档；按事件读取 XZ 归档时会从头解压，不能按压缩字节偏移跳转。浏览、索引和普通还原只需 Python 标准库。**差分、见证与语义归档需要本仓库的 Lean 工具链和已构建的 `Sts2Model`**，在仓库根目录先运行 `lake build Sts2Model`。

```bash
uv run python contrib/timeline_viewer/server.py --dir "<游戏目录>/state_recordings" --port 8765
```

打开 `http://127.0.0.1:8765`，选择录制、战斗和玩家。顶部显示模型对应的游戏版本和实际版本，悬停查看提交与程序集标识；老记录无版本时不推断。左右方向键单步，空格播放，`R` 跳到下一个残差步。缓存位于 `.agent_works/timeline_viewer_cache/`。

## 差分重演

在页面选择一场战斗，点击「分析所选战斗」。按检查点并列查看实机与 Lean 字段，跳转到首次分歧，或下载回归见证。「查看原始事件」按 `seq` 提取未投影的原始记录。分析使用当前工作区构建的模型，不会根据录像版本自动切换仓库。

```bash
uv run python contrib/timeline_viewer/differential.py run_example.delta.ndjson.gz --combat 1 --out report.json
uv run python contrib/timeline_viewer/differential.py run_example.delta.ndjson.gz --combat 1 --witness --out case.json
uv run python contrib/timeline_viewer/differential.py case.json --verify-witness
```

- 从 `combat_setup` 已洗好的抽牌堆、实体、物品、选择编号与命名 RNG 开始。只把初始状态和执行顺序中的出牌、用药、弃药、结束/撤回回合及选牌输入交给 Lean。暂停后恢复不重复出牌。伤害、抽牌、敌方行动和随机结果不作为输入。
- 使用当前 `vanillaEffectEnv`、`beginCombatResumable`、出牌/药水续体与 `execEnemyTurnHeadless`，从开场推进至终局，不用实机状态纠偏。对照开场玩家回合、动作完成、敌方回合及下轮抽牌完成、战斗结束等原子边界。中间的微观事件仍可查看，不作为独立的 Lean 步。
- 对比回合、阵营、生物血量/格挡/能力层数、玩家资源、药水、五个牌堆的有序牌名和升级等级、九条战斗 RNG 的计数和状态字。终局时游戏已清空临时状态，只比对结果、回合、存活实体与血量、药水和 RNG。`match` 只表示完整战斗的这些投影一致，不验证私有字段、每个中间时刻或所有游戏机制。
- `diverged` 保留首个分歧及后续对照；`unsupported` 表示缺失输入、模型拒绝动作或暂不支持的状态（例如未建模遗物、已有附魔的开场牌、交错暂停的多人动作）；`incomplete` 表示已核对部分检查点但未到战斗结束。分析只在 `match` 时返回 0。版本不匹配本身不会被记作模型错误。
- 见证固定真实初态、触发动作及第一处字段差异，截掉后缀，再反复删除仍能复现同一字段和数值的前置动作。每个动作和所属选择不可分割。得到的是**单步删除极小**序列，不保证全局最短或最小初态。`--verify-witness` 不读录像，仍能复现该差异时返回 0，差异消失时返回 1。
- 1.3 录制器可设置 `STS2_RECORDER_RNG_AUDIT=1`。时间线标记实际调用（`source: call`）及快照间状态变化（`source: snapshot`），两类是不同粒度的证据，不要相加。旧记录只能定位变化区间，不能推断具体调用参数。

## 索引与随机读取

```bash
uv run python contrib/timeline_viewer/recording.py run_example.delta.ndjson.gz --index
uv run python contrib/timeline_viewer/recording.py run_example.full.ndjson.xz --seek 128 --count 3
uv run python contrib/timeline_viewer/recording.py run_example.full.ndjson.xz --out restored.full.ndjson
```

`--out` 只接受新路径。XZ 归档解压后与归档前逐字节一致，可用归档旁的 `SHA256SUMS` 核验。

首次按战斗或事件读取会扫描文件，后续从最近关键帧开始解码。索引存放在 `.agent_works/timeline_viewer_cache/`，源文件增长或索引校验失败后重建。

## 还原完整录制

```bash
uv run python contrib/timeline_viewer/recording.py run_example.delta.ndjson.gz
```

默认生成同目录的 `run_example.full.ndjson`；`--out <新文件>` 指定其他路径，不覆盖已有文件。每个事件是一个单独的 Gzip 成员，内部为关键帧或相对上一行的字节差分。普通 `gunzip` 只展开帧，**不能**替代还原命令。还原检查 Gzip CRC、连续序号、复制范围、差分结果的长度和 SHA-256，不需要游戏、模型或联网。

若异常退出截断最后一个成员，默认报错并删除未完成的输出。显式加 `--recover` 可保留此前完整的事件并报告警告，不会跳过校验失败的帧。恰好停在两个成员之间时无法判断后续是否缺失，可检查是否有 `run_cleanup`。

## 使用模型预测的无损语义归档

```bash
uv run python contrib/timeline_viewer/semantic.py pack run_example.delta.ndjson.gz --combat 1 --out run_example.sts2res
uv run python contrib/timeline_viewer/semantic.py unpack run_example.sts2res --out restored.full.ndjson
```

`--combat` 选择参与预测的战斗，归档仍保留整份录制。匹配预测的字段改存引用，不匹配、未知字段和其他战斗均保留原文残差，最后用 XZ 压缩。还原必须重新运行 Lean；归档校验、预测指纹或原始字节 SHA-256 不一致均报错，不保留残缺输出。非可信归档不应直接交给本机模型执行。日常仍建议保存默认的 Delta 录制，它不依赖特定的模型版本。

针对这些边界的测试：`uv run python -m unittest contrib.timeline_viewer.test_differential contrib.timeline_viewer.test_semantic`。
## 导出 Slim 分析数据

```bash
uv run python contrib/timeline_viewer/lean_compressor.py run_example.delta.ndjson.gz --out-dir .agent_works/slim
```

与页面下载一样，生成 `.slim.json` 和 `.slim.json.gz`，保留录制版本信息。文件大小分别统计磁盘录制、还原后的完整 NDJSON 和 Slim；Slim 压缩倍数以完整 NDJSON 为分母基准。

**Slim 不是录制备份。** `lean_compressor.py` 提取局外摘要和战斗投影，用 Python 规则预测下一步，再对照实录投影补残差。绿色表示预测命中、无需状态补丁；黄色表示需要残差。往返检查针对内存中的战斗投影，不是执行 Lean 或验证整局重演。Slim 不保留全部事件输入、私有字段和 RNG。即使版本匹配，也应保留原始录制用于差分测试。
