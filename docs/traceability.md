# STS2 Lean 4 逻辑建模溯源与验证审计矩阵

本文档记录 `sts2_ideal` 项目中每个 Lean 4 模型、独立形式化定理集、黄金回归语料及轻量化版本审计工具与反编译 C# 参考源码（`reference/sts2/`）的精确对应关系。Windows x64 的同版本参考树可按 [本地重建流程](../README.md#从本机安装重建-c-参考源码)导出；`decompilation.json` 记录输入程序集、引用和 C# 产物的指纹。

**规则与证据边界**：`v0.113.1`（`d09d48e5`）的原版无 UI 规则只从核验后的 C# 调用链建模，含基类、命令和钩子。反编译结果不清楚时看同一程序集的 IL，不以局部录制替代规则。种子、解锁进度、玩家选择和服务器时间作为输入。目录收录、行为实现、独立 C# 差分、实机观测是不同证据；未录到的分支仍按源码实现和构造定向用例。

**已实现：首回合抽牌遗物。** `RingOfTheSnake.cs:14–24` 与 `BagOfPreparation.cs:14–24` 均在 `player == Owner` 且 `TurnNumber ≤ 1` 时加 2。`Hook.cs:1746–1769` 先遍历普通修正，再遍历 Late；`Hook.cs:790–799` 仅对改变了向零截断值的监听者按快照顺序回调。`CombatManager.cs:924–945` 先完成修正与回调，再在首回合将 Imbued 按原顺序移到底部、其余 Innate 依次移到顶端（因此逆序），并用有效 Innate 数量抬高请求、用 10 张封顶。`CardPileCmd.cs:1016–1074` 对正请求向上取整，并按实际空余手牌位抽牌。普通效果抽牌不走 `ModifyHandDraw`。

**回合遗物与能力。** `RingOfTheDrake.ModifyHandDraw` 为持有者的第 1–3 回合加 2；`PaelsBlood.ModifyHandDraw` 每回合加 1。`Fiddle` 每回合起手加 2，只拦截持有者所属一侧回合的普通抽牌；敌方回合与其他玩家不受限。`IceCream.ShouldPlayerResetEnergy` 仅跳过持有者首回合以后的重置，转用 `PlayerCombatState.AddMaxEnergyToCurrent`。`RunicPyramid.ShouldFlush` 只阻止持有者常规弃手牌；`CombatManager.DoTurnEnd` 的 Ethereal 消耗先执行。`MachineLearningPower` 按当前层数增加持有者的起手；`DemesnePower` 同时增加起手与 `MaxEnergy`。两张能力牌均通过出牌后推进一回合的用例验证。

`PyrePower.ModifyMaxEnergy` 按层数增加持有者的最大能量，不增加抽牌。`SpinnerPower.AfterEnergyReset` 复用球命令按层数充入 Glass；普通与 Late 回调均先于手牌抽取。`Spinner+` 在施加能力前已充入一个 Glass。差分同时覆盖无原生球槽的角色：第一个球获得一槽，再充能会先激发前球。`Hellraiser` 已提取 `OnPlay` 的能力施加，但 `HellraiserPower` 的 Strike 自动出牌未建模。

**牌面提取增量。** 新收录 `DAGGER_SPRAY`、`FLASH_OF_STEEL`、`HELLRAISER`、`INFLAME`、`NEUTRALIZE`、`PYRE`、`SLICE`、`SPINNER`、`SUPPRESS`、`SWEEPING_BEAM`；原有 373 个生成条目及变体程序不变。静态 `IsUpgraded` 分支逐变体解析；视觉回调只有在识别为纯表现时才跳过。`ARMAMENTS` 的选择、`MYTHIC_FORM` 的能力内部状态变更继续拒收。

**卡牌执行去层级。** `vanillaCardSourcesDisjoint` 证明手写与生成 `OnPlay` 不重叠。`Survivor.OnPlay` → `CardSelectCmd.FromHandForDiscard` → `FromHand` 现在由生成表发出 `.discardFromHand`，用运行态的选择 ID；其他生成牌面未改动。手写 `Dualcast.OnPlay` 按 `OrbCmd.EvokeNext` 源码两次激发首球，仅第二次移除。旧 `Anger` 使用合成克隆 ID，旧 `SovereignBlade` 缺少多段、目标与 Parry 分支，均不再作为原版程序运行。严格拒绝表示缺少牌面程序，不保证已经收录的卡具备所有关联能力或回合钩子。

**X 费用与攻击。** `CardModel.ResolveEnergyXValue` 读取实际扣除的 `CapturedXValue`，再通过 `Hook.ModifyXValue`；`ChemicalX.ModifyXValue` 仅为持有者的卡增 2，可从零增加，不改变支付额。`Eradicate`、`Heavenly Drill`、`Malaise`、`Skewer`、`Volley`、`Whirlwind` 共用该结算。`Heavenly Drill` 的倍增门槛是修饰后的 X ≥ 4；`Malaise` 先施加负力量，再施加虚弱。`AttackCommand.Execute` 的随机攻击每段按仍存活的候选重取，单候选仍消耗一次 RNG；`Volley` 及同类生成牌复用该路径。`StrikeDummy.ModifyDamageAdditive` 只增加动力攻击的 Strike 标签伤害，且攻击者或牌的所有者须为遗物持有者。

**球与生成牌。** `Multi-Cast` 和 `Quadcast` 与 `Dualcast` 共用首球重复激发，只有末次移除；`Tempest` 用修饰后的 X（升级再加 1）逐个充入 Lightning。出牌、满槽溢出、回合被动共用 `OrbCmd` 的 Focus、Hibernate 和 Lightning 的 `CombatTargets` 抽样。若激发杀死最后一名主敌，尚未发起的激发或充能不执行；已经发起的那次充能仍尝试入队。

`Haze.SpawnVfx` 经确认只操作渲染节点，忽略后按源码先施加中毒、再施加虚弱。`Grave Warden` 在格挡之后创建带 Exhaust 的 Soul；`PreviewCardPileAdd` 内的命令调用不能当成纯渲染丢弃。`CardPileCmd.Add` 按 `Shuffle.NextInt(牌堆大小 + 1)` 随机插入，满手改入弃牌堆。生成事件触发生成者的 `Arsenal` 与 `Pillar of Creation`。`Spore Mind` 等 13 张牌从 `CardModel.OnPlay` 取得可核验的空程序；无额外接口和行为覆盖，清单及 Lean 表显式标记 `inheritsEmptyOnPlay`。这不跳过关键词、支付或归堆；未识别程序不可当作空程序。

`PreviewCardPileAdd` 的显示不能抹掉求值副作用：提取器现在保留 `Boost Away`、`Fight Through`、`Gunk Up`、`Mighty Shield`、`Mighty Weapon`、`Overclock`、`Turbo` 的逐张生成。`Void.AfterCardDrawn` 在牌移入手牌后仅对被抽到的实例扣 1 能量；`Burn.OnTurnEndInHand` 在普通 Ethereal 处理之后移入 Play 并造成 2 点可格挡的无动力自伤，然后弃置，不受 Runic Pyramid 阻止。致死时先判战败，不执行敌人动作。

`Decay`、`Infection`、`Toxic` 复用可格挡的手牌末自伤；`Beckon` 与 `Bad Luck` 绕过格挡。`Toxic` 打出时消耗，留在手中触发后弃置（`ResolveTurnEndCardEffects` 只按 Ethereal 决定是否消耗）；`Beckon` 可打出以避免该回合自伤。`Dirge` 先按修饰后的 X 逐次召唤 Osty，再创建同等数量的 Soul；升级版每次召唤加 4 HP 并升级所有新 Soul，随后按独立 Shuffle 流逐张随机入抽牌堆。

`Lantern`、`Runic Capacitor`、`Infused Core` 只在持有者参加首回合的 `AfterSideTurnStart` 处理，分别是加 1 能量、加 3 球槽（上限 10）、逐个充入 3 个 Lightning。`ModifyOrbValue` 按监听者顺序执行：Focus 先钳到非负，Infused Core 再给自己的 Lightning 加 1。有效 `NoEnergyGainPower` 拦 `PlayerCmd.GainEnergy`（包括 Plasma、Lantern 与效果指令），不拦回合复位或扣能量，在所属侧回合末移除。

`Barrage` 段数等于占用球槽数；`Chill` 按可击中敌人的快照逐个充入 Frost；`Compile Driver` 先攻击，再按球的模型 ID 去重抽牌，战斗已结束则不抽。`CreatureCmd.Damage` 在 `BeforeDamageReceived` 前已读取攻击者并计算当前伤害：Thorns 杀死攻击者不会取消已发起的单目标伤害，但不再发起后续攻击段。

`Headbutt`、`Hologram`、`Graveblast`、`Wish`、`Secret Technique`、`Secret Weapon`、`Locked In` 使用共用的 `FromCombatPile` 路径，与 `Survivor` 的 `FromHand` 共用选择 ID 和恢复协议。牌堆选择在先前伤害或格挡完成后预留 ID，零或一张合格候选不消费选择结果，多候选按原实例 ID 验证；`PlayerChoiceOptions.None` 不取消已排队的出牌。把 `Void` 从抽牌堆移入手牌不是抽牌，不扣能量。Lean 回归核验排队的 Flash of Steel 能在恢复 Headbutt 后抽到刚放回顶端的牌；C# 牌面差分显式传入选择，不声称覆盖原生多人录制。

`Cleanse` 先召唤 Osty，再从抽牌堆选择消耗。主动消耗、出牌结果堆消耗、Ethereal 均经 `CardCmd.Exhaust` 语义：进入消耗堆后才分发回调。`Feel No Pain` 只给牌主增加无动力格挡；`Charon's Ashes` 由牌主持有时对可击中敌人各造成 3 点无动力伤害。`Doubt`、`Shame` 在手牌末施加 Weak / Frail：若 Artifact 未拦截，仅新实例跳过首次衰减，已存在的叠层不刷新此标记。

`Acrobatics`、`Dagger Throw`、`Brand`、`Burning Pact`、`Scavenge` 不再用固定选择 ID 或默认选第一张。生成程序在 `FromHand` 处按实例暂停；原版 `CancelPlayCardActions` 取消同玩家已排队的出牌。`Brand` 先扣血，消耗选择恢复后才加力量。

`Energy Next Turn` 重置后给能量并移除；`Radiance` 给 1 能量并减一层；`Lightning Rod` 先充一个 Lightning 再减一层，满槽被激发的 Plasma / Frost 收益不会被本轮重置擦掉。`Gold-Plated Cables` 只给持有者的物理首槽增加一次被动；两次触发之间读取实时球值，Glass 会逐次衰减。

侧回合开始、重置能量前快照 `AmountOnTurnStart`。`Draw Cards Next Turn` 与 `Summon Next Turn` 以快照非零为门槛，读取当前层数；前者改变起手请求后移除，后者在起手抽牌后召唤并移除。`Clarity` 每次只增加一张起手牌，再于 `AfterSideTurnStart` 减一层；`Hibernate` 在抽牌后的 `AfterPlayerTurnStart` 减一层。

`Ashen Strike`、`Mind Blast`、`Bully`、`Time's Up` 由 Roslyn 识别实时仿射输入：消耗堆张数、抽牌堆张数、目标易伤层数、目标 Doom 层数。`CalculatedVar.Calculate` 先计算基础加倍率，再走攻击修正；`Bully` 的易伤层数增伤不会替代正常的易伤乘法。

`beginCombat` 在已填充角色、敌人与牌堆的状态上依次派发 `AfterRoomEntered`、`BeforeCombatStart` 和侧回合准备；不会在已处于出牌阶段的 Trace 快照上重放开场。Vajra 与 Oddly Smooth Stone 施加真正的 Strength / Dexterity；Anchor 和 Fake Anchor 在清块前给无动力格挡，Horn Cleat 和 Captain's Wheel 在第 2 / 3 回合清块后工作，Bag of Marbles 在首回合清块前施加 Vulnerable（可被 Artifact 抵消）。两种 Phylactery 在开场先召唤，后续按各自的能量重置 Late / 侧回合开始阶段增强 Osty。

`Stardust` 使用 `CardModel.LastStarsSpent` 与 `ChemicalX.ModifyXValue`；`Mini Regent` 只处理持有者的首次实际支付，`Regalite` 只处理持有者作为生成者的首次事件（不要求一定在其侧行动时发生），两者在持有者参与侧回合开始和胜利时复位。`Galactic Dust` 按原版 `float` 向下取整处理每十颗星的无动力格挡，保留余额跨战斗。`Scrawl` 和 `Crash Landing` 读取执行时的剩余手牌容量；前者经过 `ShouldDraw` 并触发抽牌回调，后者批量生成 Debris，不经过抽牌。`No Draw` 不阻止起手抽牌，持有者参与的侧回合结束时移除。

`Shiv.CreateInHand` 在战斗将结束时不分配新实例。`Blade Dance` 等逐张创建，允许每张生成触发的能力先改变状态；`The Moon` 先分配整个批次并入堆，再把该批次中的实例升级。满手溢出进入弃牌堆。`Fan of Knives` 通过持有者的实时能力改变 Shiv 目标，`Accuracy` 只修饰持有者带 `Shiv` 标签的有动力攻击。

`Quiver` 复用 `ArrowCmd.GainArrowSlot`：追加可用的新箭槽，不移动或恢复旧槽。`Momentum Strike` 攻击完成后对自身写入战斗内绝对 0 费，遮盖之前的临时修饰而不改变本次实际支付。两张牌的程序由原版语句生成，旧 391 个生成条目保持不变。

临时属性能力由四种 `Temporary*Power` 基类及 `IsPositive` 生成 22 条基础属性映射。首次施加与叠层同步对应基础属性，移除跟踪能力后按原版端点撤回；Strength、Dexterity、Focus 在持有者参与的侧回合末撤回，Thorns 在相反侧回合末撤回。`Helical Dart` 只响应持有者的 Shiv，`Hyperbeam` 先群攻再失去临时 Focus，视觉回调仅因其源码确认为表现才省略。最后一个敌人死亡后，`PowerCmd.Apply` 拒绝后续施加，`CardPileCmd.Add` 与 `CardCmd.Exhaust` 拒绝打出的牌进入结果战斗牌堆；`CardModel` 仍清理打出即失效的费用。

战斗药水不再使用手写优先表或虚构 ID。`UsePotionAction` 先根据 `PotionModel.TargetType` 验证目标，缺少单体目标时按原版尝试使用者，无效即取消；`PotionModel.OnUseWrapper` 先移走药水，执行效果，再为尚存活的使用者派发 `AfterPotionUsed`。源 AST 区分药水持有者与目标；例如 `Radiant Tincture` 给目标能量、以持有者施加 Radiance，而 `Focus Potion` 的施加者是目标自己。`Reptile Trinket` 关心持有者而非目标，最后一击的药水不在战斗将结束时施加临时力量。

六张多人牌复用 `CombatState.GetTeammatesOf` 的同侧顺序并过滤死亡、非玩家单位。`Huddle Up`、`Energy Surge`、`Rally`、`Plot` 与 `Glimpse Beyond` 都包括施放者；`Self Deprecate` 先给自己 Sadness，再给其他活玩家 Joy。每个接收者单独批量生成，`CardGenerated.Creator` 仍为施放者；`Glimpse Beyond` 按 `CardPilePosition.Random` 对每次插入走 Shuffle RNG。`Rally` 使用施放者的 Dexterity。

`CreatureCmd.Damage` 在选出实际接收者后执行普通及 Late HP 损失修饰，并按原版在扣血前派发 `AfterModifyingHpLostAfterOsty`。Buffer 对真正改变整数损失的命中减层；Tungsten Rod 的普通 -1 修饰优先，避免零伤消耗 Buffer；Osty 溢伤单独走原目标的同一管线。`dispatchAfterModifyingHpLost_preserves_players` 核验回调不改变玩家表。

`CreatureCmd.GainMaxHp` 以实际增加的生命上限为治疗量，`Blood Potion` 则以目标当前上限乘以 20% 后按原版截断。`Brightest Flame` 先给能量和抽牌，再用 `LoseMaxHp` 处理超出新上限的生命；该命中不可格挡、有施放者和牌来源，Buffer 不消耗。持有者在自身效果中死亡时不写出牌完成历史；若队友仍存活，效果退出后清理死者的战斗牌堆。

`OrbCmd.Channel` 成功入槽后先写充球历史，再派发已建模的 `AfterOrbChanneled` 监听。`Metronome` 只记持有者；第七次对可命中的敌人各造成 30 点普通可格挡无动力伤害，房间进入及胜利钩子归零，不在第八次或第十四次重复。

`Flechettes` 在 `OnPlay` 数当前手牌的技能。`Fiend Fire` 和 `Flak Cannon` 在进入逐张 `CardCmd.Exhaust` 前捕获实例与段数，并让每张牌的已建模消耗回调先结算。Flak Cannon 按手牌、抽牌、弃牌、打出中牌堆的顺序选状态牌，不检查消耗堆；`unexhaustedCardIdsOfType_exhaust_irrelevant` 证明消耗堆内容不影响这个快照。

原版 AST 的 `DamageCmd.Attack` 现在保留来源（106 个生成牌程序；直接 `CreatureCmd.Damage` 无此标记），与手写行为使用同一开始条件、段数修饰和攻击历史路径。`Thumbscrew` 只修改持有者的攻击牌，且只修改大于一段的攻击；`thumbscrew_preserves_single_hit` 核验一段不变。目标批次开始后反伤致死不取消该批其余目标，后续命中则停止。怪物群攻选活玩家而非宠物，宠物代伤仍由伤害命令决定。

原版 `CombatHistoryEntry.HappenedThisTurn` 校验轮次、阵营与记录时各玩家的个人回合号。完成出牌、耗能和星星变更复用同一个回合印记。`CardPlayFinishedEntry.WasEthereal` 在效果完成时捕获；`Pull from Below` 不限当前回合。`Tear Asunder` 按实际接收者和正的 `UnblockedDamage` 计次；`Helix Drill` 扣除本次尚未完成的同一实例支付；`Radiate` 求本回合正的星星变更之和。`ownFinishedThisTurn_ignores_other_player` 核验队友出牌不会计入，`TRACE_JSON` 固定向量要求缺历史在第一步明确拒绝。

Osty 牌保留牌来源，但攻击者和力量等战斗属性来自活着的 Osty。`Protector` 读生命上限，`Unleash` 读当前生命，`Squeeze` 数五个战斗牌堆中除本牌实例外带 `OstyAttack` 的牌。`Rattle` 数本回合该 Osty 发出的攻击命令而非命中数；`ostyAttackCount_ignores_other_attacker` 验证其他攻击者不影响它。`Bone Shards` 先造成伤害再为牌主格挡并献祭；献祭保留可原位复活的宠物实例和 `DieForYouPower`。`Fetch` 只在该实例本回合首次完成前抽牌；`Snap` 即使没有活着的 Osty，仍可按手牌选择给尚无 Retain 的实例加上关键词。

`Flatten` 在持有者的 Osty 完成攻击时把该实例设为本回合零费；新进入战斗的实例检查同一攻击历史。`Right Hand Hand` 在持有者打出实际支付至少 2 能量的牌后，从弃牌堆回手，即使 Osty 缺席。`Sic ’Em` 的标记按施加者堆叠，只在其 Osty 对实际接收标记的生物造成命中时触发（含完全阻止与致死结果），并在标记持有者所属一侧结束回合时移除。Osty 被反伤杀死后，可由已发起攻击的给伤回调原位复活。

`Sentry Mode` 通过 `BeforeHandDraw` 在普通抽牌前按层数逐张生成 `Sweeping Gaze`；拥有者和生成者相同，满手溢入弃牌。生成牌沿用源码构造值与 `Ethereal`、`Exhaust`、`OstyAttack`，不从效果名称推断。

`Blood Vial` 与 `Fake Blood Vial` 在持有者首回合的 `AfterPlayerTurnStartLate` 分别治疗 2 和 1。胜利时先按 `Player.ReviveBeforeCombatEnd` 复活倒下的队友并恢复其监听资格，再使 `Meat on the Bone` 在 `AfterCombatVictoryEarly` 按向下取整的半血门槛治疗 12，最后由 `Burning Blood` / `Black Blood` 治疗 6 / 12。不会在败局运行胜利治疗。终局 Trace 保留战斗末态供回看；胜利钩子只访问已脱离本次战斗的局级监听者，不重发战斗内钩子。

`Spur` 先按 `OstyCmd.Summon` 生成、增容或复活，再通过 `CreatureCmd.Heal` 治疗同一只 Osty；额外治疗不增加最大生命。`Legion of Bone` 在执行前固定 `CombatState.PlayerCreatures` 中存活玩家的顺序，跳过倒下的队友，不向宠物本身发起额外召唤。

`Necro Mastery` 监听实际 HP 减少，在伤害结果的 `AfterDamageGiven` 之前处理，也响应 Bone Shards 的献祭。只有自己 Osty 丢失的生命乘以当前层数，无动力且穿甲地伤害可击中的敌人；全格挡不触发，本体承受的溢伤不计入。

`The Sun` 按抽牌、回能、创建 Soot 并生成入弃牌堆的顺序执行；禁止抽牌或获得能量不会取消第三步。`Second Wind` 捕获手中非攻击牌，再逐张消耗并结算 `GainBlock`；消耗监听若使战斗结束，后续格挡和消耗被原版命令拦截。`Fisticuffs` 使用本次攻击的 `BlockedDamage + UnblockedDamage + OverkillDamage`，再走自己的格挡修饰；战斗结束不加格挡。

`Ninja Scroll` 在普通抽牌前批量加入 3 张 Shiv；`Funerary Mask` 逐张随机插入 3 张 Soul；`Blessed Antler` 在所有回合加 1 最大能量，只在首回合批量随机插入 3 张 Dazed。`Radiant Pearl` 加入 1 张 Luminesce，`Bizarre Lamp` 用一个批次按 Joy、Sadness 顺序生成。`Bath Towel` 不走抽牌阶段，首回合在 `AfterPlayerTurnStartLate` 治疗 8。固定向量核对牌堆实例顺序、洗牌 RNG 计数、满手溢出及多人持有者隔离。

`Perfected Strike` 数持有者五个战斗牌堆中的 Strike 标签；`Crescent Spear` 数原价含星费或为星费 X 的牌，包括正在出牌的实例。`Precise Cut` 数打出它后实际剩余的手牌。`Mirage` 只汇总仍存活敌人的 Poison。`FTL` 与 `Harmonic Shield` 分别读取精确回合戳的己方已完成出牌数与不重复旋律；缺历史时拒绝支付。

`All for One` 攻击后从弃牌堆取当前有效能量费用为 0 的非能量 X 攻击、技能与能力，直接入手不计为抽牌；满手的实例按原版顺序回到弃牌堆底。`Summon Forth` 先尝试从手外取回王剑（含消耗堆），再检查是否还需生成并增加伤害。`No Escape` 读取目标当前 Doom，每完整 10 层令本次施加量增加 5，仍由 Artifact 正常拦截。

`Escape Plan` 按抽牌命令实际返回的卡，且仅在该卡为技能时结算格挡；`Pillage` 攻击后逐张调用抽牌，第一张非攻击也收入手，之后停止。禁止抽牌、满手和战斗结束均不会把堆顶的卡当作已抽到。`Cosmic Indifference` 先加格挡，再走弃牌堆选择协议，把实际选中的实例移到抽牌堆顶。

`Evil Eye` 和 `Forgotten Ritual` 检查本回合实际发生的己方耗尽，而非消耗堆非空；`Death’s Door` 检查本角色施加 Doom 的 `PowerReceived`。新能力被 Artifact 完全抵消不记收取事件；在已有能力上被抵消的零增量仍按 `ModifyAmount` 记事件。同回合比较包含所有玩家的回合号；额外格挡逐次应用修饰与取整。

`Darkness` 先充入黑暗球（满槽先激发旧球），再按当前队列触发每个黑暗球的被动。`Tesla Coil` 先结算攻击，再令每个雷电球被动命中同一个指定敌人；不消耗随机目标流，也不在目标死亡后改打其他敌人。`Loop Power` 在拥有者的 `AfterPlayerTurnStart` 按层数触发当前首球；这三条显式被动路径均不应用回合常规触发的 Gold-Plated Cables 倍数。

`Expose` 先清空指定敌人的格挡，再移除 Artifact，最后施加易伤。`Hand Drill` 在持有者或其宠物破敌人格挡时先施加易伤，包括恰好耗尽格挡且未造成 HP 损失的命中；这次命中的伤害不回算。回合开始只派发首个格挡清除阻止者的回调：`Sturdy Clamp` 最多留下 10 点；由 Barricade 或 Blur 先阻止时不截断。Burrowed 破格挡后的眩晕尚未实现。

`Blight Strike` 从本次攻击收据取已格挡伤害与真实 HP 损失之和，不计过杀；`Fisticuffs` 仍包含过杀。`Sunder`、`Knockout Blow`、`Timber` 仅在该攻击的收据记载击杀时触发，复用能量、星星和后继攻击各自的战斗结束守卫。`Bouncing Flask` 每次重新从可命中的敌人抽样，再尝试施加 3 层 Poison；单一敌人及被 Artifact 拦截的尝试也消耗目标随机流。

`Soul Storm` 只数自己耗尽堆的 Soul；`Pact’s End` 数任意三张耗尽牌，未达到阈值时正常支付和归堆但不执行攻击。`Molten Fist` 在伤害及破格挡回调之后读取活目标的实时易伤层数，额外施加仍会被 Artifact 拦截。`Spite` 只看当前回合自己收到的非零未格挡伤害，宠物代伤不计，额外回合改变精确回合戳；`Tear Asunder` 仍按整场次数。v1 初始战斗快照缺前置历史时拒绝 `Spite`。

`Shatter` 先打全体，再快照球数；每轮先激发首球但不移除，再激发并移除，若首次激发已结束战斗则不再移除。`Restlessness` 在出牌后没有其他手牌时逐张抽取，最后单独加能量；禁止抽牌并不禁止能量。`Sacrifice` 先记录存活 Osty 的最大生命三倍，献祭后才结算动力格挡；Necro Mastery 若已结束战斗则不再加格挡。

`Bronze Scales` 与 `Data Disk` 在进入战斗房时由持有者施加 Thorns 与 Focus。`Red Mask`、`Twisted Funnel` 在持有者首回合的阵营启动前按遗物顺序施加减益，因此顺序决定哪个效果被 Artifact 拦截。`Diamond Diadem` 在阵营启动后先给非动力格挡、再施加 Blur；`Sai` 每次同阶段给 7 点非动力格挡。`Fake Strike Dummy` 仅给归属匹配并带 Strike 标签的动力攻击加 1 点伤害。

`Dredge` 从弃牌堆选恰好 `min(3, 剩余手牌空间)` 张；候选不足时全取。`Neow’s Fury` 先攻击，再从弃牌堆选零至上限；`Purity` 从手牌选零至三张、升级后五张，并按提交顺序耗尽。无人可选时自动完成；区间选择仍需确认，即使只有一张候选。回放拒绝越界、重复和已离开原始牌堆的候选；手牌选择取消已排队的出牌，弃牌堆选择不取消。

`Tutor` 由目标玩家从自己的抽牌堆选择原实例，满手时进其弃牌堆，不触发抽牌。恢复仍排在原出牌者的行动队列；选择编号、候选和答复则属于目标玩家。只剩一名存活玩家时不可打出；存在存活同伴时允许选自己。

`Bullet Time` 先让手中非能量 X 牌临时零能量费和零星费，再施加可被 Artifact 拦截的 No Draw；星费 X 仍付实际星星。`Enlightenment` 只把能量费用压到至多 1，基础版到出牌或轮末，升级版持续整场。`Expect a Fight` 先获得动力格挡，再让手中非能量 X 攻击减 1 费直至打出。`Kingly Kick` 只在真正抽到该实例时永久降低本场能量费，直接移入手牌不触发。

`Orichalcum` 和 `Fake Orichalcum` 在 Plating 前分别记录零格挡，在普通回合末阶段再给 6/3 点非动力格挡。`Cloak Clasp`、`Screaming Flagon`、`Obsidian Vice` 读清空前的手牌；`Lunar Pastry`、`Parrying Shield` 在清理后的 `AfterSideTurnEnd` 执行。随机伤害使用真实遗物持有者作为伤害来源，因此可以触发 Hand Drill；普通回合末阶段结束战斗后不再运行后续回合阶段。

`Gang Up` 按对所选目标造成动力伤害的同侧其他单位计次，含宠物及全格挡，排除施放者、其他接收者与旧的回合戳。`Beat Into Shape` 攻击后读取对同一接收者的自身动力命中，再扣本次 `AttackCommand.Results.Count`。`Rend` 用实例当前类型，剔除 `ITemporaryPower`；`Dominate` 先尝试施加易伤，再按目标现存易伤给施放者力量。

`Capture Spirit` 使用 `CreatureCmd.Damage` 的穿甲、无动力伤害，造 3/4 张 Soul 随机进抽牌堆；`Reave` 先发起攻击，升级版在入堆前升级生成的 Soul。`Severance` 先分配三张，再按随机入抽牌堆、弃牌堆底、手牌的顺序逐张运行生成事件。只有随机入堆消耗 Shuffle；满手入弃牌堆、战斗结束拒绝入堆。

`CardCmd.Discard` 在每张牌尝试入弃牌堆后记录精确回合的弃牌条目，再按监听者顺序分派 `AfterCardDiscarded`。`Tingsha`（随机 3 点无动力伤害）与 `Tough Bandages`（3 点无动力格挡）仅响应持有者在己侧的主动弃牌。直接归堆和回合清手不分派；致死后本批剩余牌没有入堆或新回调，本次已打开的回调仍保持监听顺序，格挡命令拒绝已结束的战斗。

`CardCmd.DiscardAndDraw:172–205` 按入堆前的原实例与手牌状态捕获 Sly，逐张尝试入堆并回调；`Calculated Gamble` 然后按原手牌张数抽牌，最后按次序自动打出已标记的实例，即使该实例已经由重洗抽回手牌。`Prepared` 先抽再选择同数量的手牌弃置；`Hidden Daggers` 等批量弃牌及 Sly 结算完成后才创建两张 Shiv，升级版只升级新批次。

`CardCmd.AutoPlay:51–130` 不支付资源；仍捕获实时能量 X 和星费，并为 `AnyEnemy` / `AnyAlly` 按 `CombatTargets` 抽样（单候选也推进 RNG）。`Memento Mori.OnPlay` 另按当前 HP 最低选敌人，同血量取列表首个。`Hand Trick` 格挡后给所选未有 Sly 的技能牌临时标记，回合清理不删除永久关键词（`isSlyAfterTurnCleanup`）。`Master Planner` 在自己技能牌完成但尚未归堆时添加永久 Sly；`Sneaky` 仅响应其他玩家完成的攻击（含自动出牌），给自身无动力格挡。`Shadow Step` 在持有者下次参与侧回合时把层数转成 `Double Damage`；只有自身或其宠物、有牌来源的动力攻击翻倍，持有者侧回合末减一层，不按命中次数消耗。

Lean 的暂停态同时保存外层剩余程序和内层选择；例如 `Survivor` 的弃牌自动打出 `Tutor` 后，由队友选择其抽牌堆的实例，恢复原玩家的同一个排队动作。C# 对拍覆盖自动选择和显式牌面用例，不验证任意多人选择续接。

### Fool 箭槽、射击与拔箭

`Fool.cs:46` 和 `PlayerCombatState.cs:138–153,181–185`：Fool 新战斗默认一槽。`Quiver` 只追加可用槽。`ArrowCmd.cs:68–75,102–207`：选择最后一个可用槽，置为 `Away` 并记 `ArrowShot`；`AfterArrowShot` 在无槽时也派发，随后只有实际射出的箭进入 `FromArrow` 攻击。`RepeatShot.cs:31–44` 在 X 为零时连射击尝试都不发起。`CoveringFirePower.cs:23–35` 响应有牌来源的无槽尝试；`WhistlingArrows.cs:32–37` 只在实际射击时把持有者弃牌堆里的该实例移回手。`AimPower.cs:34–99`、`QuietusPower.cs:33–118` 以整次 `AttackCommand` 为消耗边界；`HeavyShot.cs:52–54` 倍增 Aim。Honing 修饰射手，Dislike You 修饰目标。

`ImpaledPower.cs:27–43,63–132`：每目标、每施加者一实例，数量保持 1；队列独立保存槽号及从 3 起算的命中计数。只有该施加者命中该接收者的动力伤害计数，全格挡也算；真实致死结果走 `AfterDeath`，不重复计数。旧箭在 `AttackCommand` 内可能先被拔除，新箭只在整次攻击结束后附着。`CreatureCmd.cs:456–499,619–647` 保证致死回收在伤害回调之后、移除生物前；仍活着的施加者收回旧箭。普通死亡使目标脱离战斗，新致死箭不留下实际能力实例，但仍走 `ArrowCmd` 的临时附着和收回流程。

`ArrowCmd.cs:191–205,272–295`：实际或临时附着后派发 `AfterArrowImpaled`，`ExplosiveArrowsPower.cs:25–36` 对仍可命中的敌人造成无动力伤害，再处理毁箭或取回。普通拔箭先按快照顺序触发 `AfterArrowDislodged`，再设为 `Retrieved`。`Twine.cs:24–32` 给箭主人 4 点无动力格挡；`YahPower.cs:32–53` 每所属回合首次给能量；`EpicRetrieval.cs:42–47` 要求实际施加者和牌实例都匹配。销毁不触发这些拔箭回调。固定向量区分旧箭触发的 Twine（另一敌人尚活）和新箭收回时的 Twine（Explosion 刚结束战斗，不再给格挡）。

`RainShot.cs:35–79`：占用箭槽后，用直接伤害命令完成主击并移除射手的 Aim、Quietus。第一条 `DamageResult` 的 `TotalDamage + OverkillDamage` 是溅射基值；按该回执的接收者选同队可命中者，排除原指定目标。`CreatureCmd.cs:285–355,453–499` 和 `Hook.cs:2626–2678`：溅射只启用伤害封顶，不重复应用力量、易伤或附魔，但仍是可格挡、可触发 Impaled 的动力伤害。先溅射再附着新箭；已建模的攻后监听在附着、爆炸或取回之后派发，终场后不派发。`AttackContext.cs:30–74` 和 `AttackCommand.cs:665–666` 区分钩子分组与攻击历史；雨箭不增加 `CreatureAttacked` 记录。固定向量覆盖完全格挡、Buffer 使实际回执小于名义伤害、Intangible、过杀和终场 Twine 顺序。

`Recall.cs:26–45`、`Uproot.cs:42–57`、`Wrest.cs:38–53` 共走 `ArrowCmd.cs:82–88,253–281` 的主动拔箭：每次取队首，只清理选定目标上出牌者的队列；毁箭不派发拔箭监听，另一施加者及其他目标上的箭不动。至少拔出一支才运行后续：`Uproot` 走正常能力命令（Artifact 可抵消），`Wrest` 走正常抽牌，`Recall` 走弃牌堆选择并把原实例移到抽牌堆顶。`CardSelectCmd.cs:271–313,340–353` 在零或一个候选时自动选择，也会开始及结束选择动作。Lean CLI 验证手动选择暂停前已结算 Twine 和 Yah，拒绝队友答复，恢复时不重复拔箭；C# 回放对拍自动选择，不验证手动队列续接。

`HobblingShot.cs:42–60` 与 `ArrowCmd.cs:127–161,169–207`：成功指占用到箭槽，不取决于伤害或箭最终状态；整次附着、爆炸、毁箭或取回结束后才依次向原目标施加 Weak、Vulnerable。Artifact 优先抵消 Weak；普通死亡后原目标已脱离战斗，不留下减益。`TrickShot.cs:41–48` 与 `CardModel.cs:2043–2048`：在射击前查出牌者的可用箭，只可把默认弃牌改为手牌；Rebound 在该结果之后才判定。`DivineShot.cs:23–45` 和 `SkyShot.cs:21–49` 复用单支箭攻击；零费、保留、消耗、固有仍走通用卡牌流程。

`BlossomShot.cs:36–51`：成功射击后由 `AttackCommand` 先完成伤害与死亡回调，汇总全组 `TotalDamage + OverkillDamage`，再走普通 `PowerCmd.Apply` 给射手 Stretch，随后才附着新箭与派发爆炸。全格挡计入回执；击杀最后一名主敌时，能力命令拒绝终场施加。若射手被反伤杀死但队友仍维持战斗，原版能力命令不以施加目标的 HP 拒绝，已提交的射击继续结算。

`StretchPower.cs:35–111`、`CreatureCmd.cs:751–783`、`BlockVar.cs:43`：在 `BeforeCardPlayed` 绑定持有者本次有 `GainsBlock` 的出牌；每次匹配的动力格挡计算加当前层数。预览不绑定；不同玩家、嵌套出牌与非动力格挡不借用绑定。普通 `AfterCardPlayed` 仅在实际计算过增益时减去出牌开始层数。`Glitterstream.cs:30–36` 的延迟格挡先用同一次 `CardPlay` 计算再存入能力，`Rally` 则由同一次出牌给多个队友格挡。回放覆盖 `Survivor` 暂停、Sly 自动出牌新增层数、附着钩子已观察到新层数，以及外层出牌恢复后只消耗原层数。

`MelodyCmd.cs:33–74` 从已完成的出牌记录按出牌者和精确回合查询 Wah、Cho、Ki；旋律 VFX 不写状态。`MelodicShot.cs:32–62` 在占槽前计算 `1 + 不同标签数`，整组只用一支箭；同标签重复不叠加，一张多标签牌分别贡献不同标签，队友标签不计。旧箭先受本次全部命中并可能触发 Twine，新箭随后从 3 起算。v1 Trace 默认不持有起点前的历史；只有明确声明初始快照从战斗开始，才允许运行依赖完整历史的牌。

`Florescence.cs:30–44`、`PlayerCombatState.cs:73–85`、`CardCmd.cs:238–251`：按手牌、抽牌堆、弃牌堆、出牌堆顺序快照持有者未耗尽的 Shoot 实例，逐张走原版耗尽命令，然后生成并按原牌升级 The Shot，再进手牌。`TheShot.cs:44–74` 以本实例快照张数乘 10/13 作为单发基础伤害；零张也生成并能射击，正常出牌后进弃牌堆。v1 保存每张 The Shot 的 `florescenceExhausted`；缺值不会当作零。

`Coda.cs:33–59`、`ChoLimbs.cs:34–77`：牌实例在普通 `Hook.ModifyEnergyCostInCombat` 阶段修饰自己的局部修饰后正费用；Coda 按不同标签每个减 2，Cho Limbs 有 Wah 或 Ki 就只减 2，最低为零。`AllForOne.cs:29–46` 从弃牌堆查询同一最终费用。严格回放缺历史时不把正费用按无旋律处理；已经被局部修饰为零的费用不需要旋律历史。Cho Limbs 的两次格挡分别结算，并可各自得到同一次出牌的 Stretch。

`KiRest.cs:56–64`：先给下回合能量，有 Wah 或 Cho 才保留手牌。`WahBlast.cs:29–55`：有 Cho 或 Ki 时执行两轮全体攻击，不倍增单击；上回合标签不计。`SteadyCadence.cs:38–44`：执行攻击后按当前不同旋律标签数抽牌，不按打过的旋律牌数量。

`ChoKi.cs:44–60` 在动力格挡前快照 Stretch，格挡后通过普通能力命令重施正的快照量，之后仍由 `StretchPower.cs:99–109` 扣除本次绑定的起始层数。格挡基础值为 8/11；无 Stretch 时不新建能力。

`LostLute.cs:23–36` 是能力牌，不是遗物。`LostLutePower.cs:27–53` 在普通 `AfterCardPlayed` 中，只对持有者出牌的、当回合恰好出现一次的**开始记录**逐标签计数；同一张 Cho+Ki 可以贡献两个标签。已完成记录供 `MelodyCmd.PlayedThisTurn` 使用，不能代替开始记录。`CardModel.cs:2094–2134` 先记录本次完成，再派发出牌后钩子。依 `Hook.cs:317–332`，普通监听者须等待其自动出牌批次（含暂停选牌）全部结束，才到下一个普通监听者及 Late 阶段。

`CardPileCmd.cs:1162–1212` 先将整批牌从抽牌堆顶放入 Play，必要时重洗，之后逐张进入 `CardCmd.AutoPlay`（`CardCmd.cs:51–137`）。没有抽牌事件、手牌上限或支付，自动挑选合法目标；X 值仍捕获当时的资源。`Cascade.cs:17–24` 的升级额外保留一张，`Havoc.cs:19–26` 使用强制耗尽；三者走同一可暂停执行路径。固定向量区分先保留与逐张取牌、Stretch 两种监听顺序和致死后的未执行尾部。Lean CLI 验证 `Tutor` 由同伴选择、用外层行动编号恢复；C# 差分未覆盖跨玩家的手动续接。

`TheDevil.cs:19–32` 在 The Devil 已移入 Play 后快照手牌，再逐张耗尽；批次大小读原快照，不读耗尽后的手牌。升级版通过 `CardPileCmd.cs:1180–1193` 在移入 Play 前升级每张保留牌，之后才逐张无支付地自动出牌。`CardCmd.cs:272–290` 跳过已达上限的牌；`CardModel.cs:2308–2334` 先升等级再执行 `OnUpgrade`，不派发战斗钩子。`CardEnergyCost.cs:353–384` 降低基础能量费时压低过高的绝对修饰；`CardModel.cs:1445–1462` 降星费时移除高于新基础值的临时星费。此批次不强制耗尽嵌套牌。

`DarkEmbracePower.cs:37–58` 按被耗尽牌的所有者触发。普通耗尽立即走普通抽牌，哪怕牌自身带 Ethereal；只有 `causedByEthereal` 为真才记一次事件。`CombatManager.cs:1868–1895,1900–1933` 先清手并处理回合末费用，再触发侧回合结束监听；Dark Embrace 按当前层数乘待结算次数抽牌，然后清零，即使抽牌被阻断也不累积到下回合。`NoDrawPower.cs:19–38` 在同一监听阶段移除，故能力顺序决定本次抽牌是否受阻。普通抽牌可在 The Devil 保留批次前改变堆顶，但不改变批次张数。

`BurningSticks.cs:33–60` 每场只复制第一张耗尽的己方技能牌（包括因 Ethereal 耗尽），先标记用过，再按 `CardModel.CreateClone` / `CardPileCmd.AddGeneratedCardToCombat` 保留实例升级与费用、清除临时强制耗尽、生成到手牌。`JossPaper.cs:60–74,102–149` 跨战斗保留余数；每满五次抽一张，Ethereal 次数在清手后并入，抽取被阻止也不返还计数，战斗结束只清零待结算次数。`ForgottenSoul.cs:16–29` 每次己方耗尽后从此刻可击中的敌人中用 CombatTargets 抽一个，即使只有一个目标也消耗随机数；空列表不抽样。`CombatState.cs:423–448` 按取得顺序遍历同一玩家的遗物；`Hook.cs:36–46,276–285` 已开始的耗尽派发不会被先行致死打断，故 Charon's Ashes 先致死时，后续 Joss Paper 仍计数，其抽牌命令单独判定停战。

`CardPileCmd.cs:1016–1074,1082–1141,1162–1198,1204–1213`：弃牌重洗入抽牌堆后派发 `AfterShuffle`，再回到调用它的抽牌或自动出牌批次。`TheAbacus.cs:17–27` 获得 6 点无动力格挡；`WhittlingKnife.cs:17–27` 对持有者施加 5 层 Aim；`BiiigHug.cs:30–39` 随机将真实 Soot 实例加入抽牌堆。生成可触发 Smokestack 并致死：后续普通抽牌或自动出牌不能实际取走牌。开局洗牌不派发这一回调；v1 延用旧版单随机流。

`SpeedsterPower.cs:15–22` 只响应持有者在自己一侧的非起手抽牌，对可击中的敌人造成无动力、可格挡的直接群伤，不创建攻击命令。`CorrosiveWavePower.cs:26–50` 对每次持有者抽牌（包括起手）分别向当前可击中敌人施加 Poison，按各目标的 Artifact 结算；持有者参与侧回合结束时移除。两者不响应移牌、生成和自动出牌储备。`StratagemPower.cs:17–27` 的重洗选牌需要暂停并恢复抽牌或自动出牌，目前未建模；`BiiigHug.cs:24–27` 取得时移除四张永久卡也不在战斗覆盖内。

`PoisonPower.cs:31–39,55–80` 冻结触发次数（当前层数与 1 加存活对手 Accelerant 层数总和的较小者），逐次读取最新层数并造成无来源、无动力的穿甲伤害。每个回执之后仍存活才调用 `PowerCmd.Decrement`；原版死亡清理移除 Poison 而不是先减一层。`EnvenomPower.cs:20–25` 与 `ConcoctPower.cs:21–34` 在 `CreatureCmd.cs:457–478` 的实际接收者回执上触发，要求动力攻击且 `UnblockedDamage > 0`；Concoct 在持有者的对侧回合末移除。`NoxiousFumesPower.cs:26–43` 在持有者参与侧开始后对可击中敌人逐个施加 Poison。`SneckoSkull.cs:19–29` 按真实施加者加一层，再通过 `PowerCmd.cs:123–131,231–239` 的 Artifact 与叠加处理。战斗未结束时，死亡回执可先进入施加命令；`Creature.CanReceivePowers` 仍检查 `ShouldAllowHitting`，存在 `DieForYouPower` 时会拒绝死亡目标。

`Hook.cs:1214–1225` 的侧回合开始监听逐个结算。同一快照中，先行 Poison 致死会移除持有者的 Noxious Fumes，轮到后者时不再施毒。

`AutomationPower.cs:27–50` 每个独立能力实例计十次己方实际抽牌（包括起手），第十次经 `PlayerCmd.GainEnergy` 获能，阻断也复位。`CacophonyPower.cs:20–38` 每个实例计三十三次全队实际抽牌，抽样一个当时可击中的目标并造成无动力、可格挡伤害；无目标仍复位。移牌、生成和自动出牌储备不算抽牌。Roslyn 提取 `PowerModel.InstanceType`，Lean/C# 严格按同类型是否独立或按施加者分实例；v1 从原版目录恢复实例类型，按实例保存可选的 `drawsUntilTrigger`。

`ConfusedPower.cs:31–54` 在普通 `AfterCardDrawn` 为持有者的每张实际抽牌按 `Canonical >= 0` 取样，写入本场绝对费用；X 的 Canonical 为零，仍取样但支付规则不变。`SneckoEye.cs:33–49` 与 `FakeSneckoEye.cs:31–39` 在战斗开始前施加同一个 Single 减益，只有真品每次起手加抽二张。`SneckoOil.cs:43–65` 先令目标玩家抽七张，再按其当前手牌顺序为非 X 且未修饰基础费用非负的牌追加绝对费用，期限为回合末或打出；抽牌被阻止不跳过后续费用操作。`RunRngSet.cs:139–142`、`Rng.cs:65–67,94–98`、`StringHelper.cs:139–151` 确定独立费用流；v1 含该能力或药水时缺少 `combatEnergyCostsRng` 明确拒绝。

`Pocketwatch.cs:35–107` 在普通 `AfterCardPlayed` 按牌所有者累计，实际完成的自动出牌照计。`BeforeSideTurnStart` 仅给参与的持有者把本回合计数移到上回合；非首回合且上回合至多三次时起手加三。结束战斗清零两项；v1 沿用 `counter` 并用可选字段 `pocketwatchPlayedLastTurn` 保存上一回合。

`PanachePower.cs:44–75` 同一持有者的实例独立计算：首次自己的 `AfterCardPlayed` 只启用；之后每满五次，对当时可击中的全体敌人造成可格挡、无动力、无牌来源的直接伤害，然后复位。`Panache.cs:15–29` 在出牌结算中施加伤害值 10/14 的新实例，所以打出第二张 Panache 也会推进旧实例，但不推进自身。持有者参与 `AfterSideTurnEnd` 时复位进度而不提前启用。v1 可选字段 `playsUntilTrigger` 保存启用状态及剩余次数。

`Shuriken.cs:90–113,123–129`、`Kunai.cs:90–113,123–129`、`OrnamentalFan.cs:90–113,123–127` 仅在战斗进行中的普通 `AfterCardPlayed` 统计持有者的攻击牌，每三张依遗物持有顺序分别加 1 力量、1 敏捷、4 无动力格挡。持有者参与 `BeforeSideTurnStart` 时清零；胜利的 `AfterCombatEnd` 仅 Shuriken、Kunai 清零，Fan 等下一次起始钩子。`Nunchaku.cs:59–72,88–100` 统计自己的已完成攻击牌，跨战斗保存，不要求计数时战斗仍在进行；获能需战斗仍进行且通过 `PlayerCmd.GainEnergy` 的终局及获能修饰。没有合格箭槽或存在多段命中不改变一次完成出牌的计数。

`Kusarigama.cs:39–43,87–122,132–138` 在持有者第三张已完成的攻击牌后对当时可击中的一名随机敌人造成 6 点伤害。按 `Rng.cs:300–309`，没有敌人时不消耗随机数，只有一个也取样一次。`LetterOpener.cs:39–43,87–121,131–136` 每三张自己的技能牌对当时可击中的全体敌人造成 5 点伤害。两者都走 `CreatureCmd.Damage` 的无牌来源、无动力、可格挡路径。两者开战前清零；Kusarigama 在持有者参与侧回合末和战斗结束时清零，Letter Opener 则在持有者参加的非首回合 `AfterSideTurnStart` 清零，战斗结束回调不清其计数。

`CreatureCmd.cs:635–656` 在最后一名主要敌人死亡后直接杀死其余存活的次要敌人，再返回出牌结算。该清理不是攻击或伤害回执，仍按死亡流程回收次要敌人携带的箭；仅逃跑不发起此死亡链。因此最后一击后的 Kusarigama 不会为这些敌人消耗随机数。

`Permafrost.cs:33–52` 进入战斗房间时重置，本场首次完成自己的能力牌时先锁存再获 7 无动力格挡。`TuningFork.cs:59–75,97–109` 以存档计数累计持有者已完成的技能牌，达到十时先尝试获 7 无动力格挡，再扣十，余数跨战斗保留。`RippleBasin.cs:22–33` 在普通 `BeforeSideTurnEnd` 阶段按参与者与 `CombatHistoryEntry.cs:62–94` 的完整回合戳查持有者已完成的攻击牌，不看命中；没有则给 4 无动力格挡。`CardModel.cs:2128–2134` 先记完成再派发出牌后回调。部分 v1 回放可用已观测的本回合攻击排除触发，否则无法证明「无攻击」，严格模式拒绝。格挡统一走 `CreatureCmd.cs:751–772` 的终局检查与数值管线。

`RazorTooth.cs:13–29` 与 `CardType.cs:3–11` 只对自己的已完成攻击牌或技能牌调用 `CardCmd.Upgrade`。`CardCmd.cs:272–290` 在战斗正在结束时跳过升级，检查等级上限并当场完成升级。Razor Tooth 和 The Devil 共用源码升级规格；不同实例和永久牌组不变。

`Apotheosis.cs:22–36` 遍历 `PlayerCombatState.cs:63–85` 的手、抽、弃、耗尽、出牌堆，按实例排除自身；永久牌组和队友不参与。`Armaments.cs:23–38` 先获 5 动力格挡，基础版按 `CardSelectCmd.cs:746–792` 取消同玩家已排队的出牌，对零或一张可升级候选自动确定结果；升级版不选牌，直接升级手牌。`CardModel.cs:866–875,2308–2334` 按实例等级检查上限，升级并立即清除预览状态，不派发战斗钩子。

`Charge.cs:24–35` 与 `Seance.cs:26–38` 选择抽牌堆，`Begone.cs:21–32` 与 `Guards.cs:23–35` 选择手牌。`CardSelectCmd.cs:266–313,653–680` 不筛查 Eternal 或 Unplayable；抽牌堆选择不取消排队出牌，手牌选择取消。`CardModel.cs:818–830` 仅在永久牌组禁止变形 Eternal。`CardCmd.cs:342–459,535–545` 的单张战斗替换创建同归属的新实例，在原索引插入，记一次生成并派发入战与生成钩子；这批牌的改堆与变形专用回调不改变战斗状态。Charge+ 在生成回调后升级，Begone+／Guards+ 在插入前升级，Seance+ 只降自身费用。`VitruvianMinion.cs:17–48` 按来源牌拥有者和 Minion 标签翻倍伤害及格挡，不限制攻击属性。若原版会运行尚未建模的相关附加状态回调或 `SoulboundPower` 跟随生成，严格回放拒绝。

`CardModel.cs:2043–2195,2208–2213` 先选归堆位置和段数，支付、选定目标与归堆在整个系列中各一次；每段单独派发开始、牌面、完成、普通和晚期回调。`Hook.cs:715–725,1426–1440` 只通知实际改变段数的修饰器。`DuplicationPower.cs:18–37`、`BurstPower.cs:19–42`、`OneTwoPunchPower.cs:19–42`、`KiVersePower.cs:19–43` 和 `SignalBoostPower.cs:15–31` 每次匹配加一段、减一层，只有 Signal Boost 不在持有者回合末移除。`EchoFormPower.cs:56–68` 统计完整回合戳内的第一段开始；`TagTeamPower.cs:19–43` 按独立实例消耗，排除施加者并匹配单体目标或全体攻击；`ThrowingAxe.cs:27–63` 只使持有者本场第一次出牌增加一段。

后续段读取同一实例的新状态，因此 Razor Tooth 可改变同一系列后续段的数值。`BlackHolePower.cs:21–26` 只在有实付星费的最后一段触发；`RightHandHand.cs:44–53` 查询的是 `ResourceInfo.EnergyValue` 而非实付，`CardCmd.cs:99–130` 的自动出牌也可有非零能量值。

`Cinder.cs:27–45` 先完成动力攻击，再对当时的手牌用 `CombatCardSelection.NextItem`；`Rng.cs:300–309` 空集不推进、单候选也推进。`CardCmd.cs:238–251` 在终战或牌主死亡时跳过耗尽；因此最后一击仍可能推进选牌随机数，但不会触发耗尽钩子。

`Yoga.cs:27–43` 将同侧存活玩家（含施法者，不含宠物）快照后交给 `PowerCmd.cs:36–51,71–92` 逐个施加 Stretch。`BladeSymphony.cs:26–49` 则在遍历到每名队友时检查资格，逐张调用 `Shiv.cs:83–104`；每张飞刀的生成者是接收者，不是施法者，满手改入弃牌。联机限定见 `CardModel.cs:1196–1213` 的局内可用卡池判断，战斗回放不负责组建该卡池。

`IntimidatingHelmet.cs:24–30` 与 `IvoryTile.cs:26–32` 同样读取每段的 `Resources.EnergyValue`：前者在开始前给 4 无动力、无卡来源格挡（阈值 2），后者在完成后走 `PlayerCmd.GainEnergy`（阈值 3，回 1，受禁止获得能量和战斗结束保护）。`ResourceInfo.cs:5–15` 明确区分该值与实付；`CardModel.cs:2064–2094` 各段复用同一份资源回执。

`CardModel.cs:452–488,1250–1253,1764–1776` 将基础 Replay 与当前回合的额外 Replay 相加，再应用附魔，最后由 `GeneratePlayCount` 加基础的一段并派发战斗钩子。`Glam.cs:24–41` 首次完成该实例时关闭附魔，当前系列的段数已确定；`Spiral.cs:30–33` 每次均加一。`Transfigure.cs:31–48,CardSelectCmd.cs:653–679` 从整手选一张原实例；只对非 X、非负基础费用加 1 本场费用，但总是加 1 Replay。`SoldiersStew.cs:18–34,PlayerCombatState.cs:63–85` 在五个战斗牌堆中只更改受药玩家的 Strike 标签牌。v1 的 Replay 字段不纳入既有校验和；尚缺 `SwordSagePower.cs` 的王剑变更回调。

`Adroit.cs:17–29` 与 `CardModel.cs:2101–2134`：每段先运行牌面，再以同一 `CardPlay` 发送 `Amount` 的动力格挡命令，随后才记录出牌完成；`StretchPower.cs:35–111` 将附魔赋予的格挡资格纳入绑定。`Nimble.cs:20–22`、`Sharp.cs:15–21`、`Instinct.cs:13–19` 分别增加格挡、增加动力伤害和翻倍动力伤害；`Hook.cs:1364–1393,1537–1550` 在战斗钩子前应用附魔，并让 cap-only 伤害跳过它。四者都不读 `disabled`。

`Corrupted.cs:20–31` 的动力乘数 1.5 先于战斗加算；每段牌面后走 `CreatureCmd.cs:119–121,285–363` 的同一有来源自伤命令，穿甲但不免疫 Buffer 或 Tungsten Rod。最后一个敌人死亡不阻断自伤；玩家死亡会先于出牌完成检查。`Momentum.cs:34–46` 在每段牌面后累加附魔私有值，v1 以 `momentumDamage` 恢复，不改永久牌组。`Vigorous.cs:18–37` 在持有实例的普通出牌后钩子禁用，故整次多段攻击均有增伤，而同一张牌的下一次 Replay 段没有。`CardModel.cs:1337–1341` 与 `Player.cs:813–821` 区分当前战斗实例克隆与新战斗从牌组克隆。

`Swift.cs:15–30` 和 `Sown.cs:13–27` 在未禁用时于牌面之后走常规抽牌或能量命令。`CardPileCmd.cs:1016–1075` 与 `PlayerCmd.cs:29–41` 决定终战、禁止抽牌与禁止获得能量等边界；`CardModel.cs:2101–2134` 先运行附魔，再记录出牌完成，最后由附魔的普通完成监听禁用同一实例（即使抽牌或能量命令未生效）。

`Goopy.cs:25–46` 施加时加 Exhaust，格挡加算为 `Amount - 1`，在持有实例的普通出牌后回调分别增加本牌以及 `DeckVersion.Enchantment.Amount`。`Player.cs:813–821` 仅在入战时赋予永久牌链接；`CardModel.cs:1314–1374,2378–2393` 复制附魔却清除链接。`BurningSticks.cs:44–53` 在消耗触发时复制当时的层数，打出副本不回写永久牌。

局外的 `RelicCmd.cs:35–54` 先获得遗物、移除非叠加遗物的池条目，再执行 `AfterObtained`。`PaelsClaw.cs:32–42` 对**所有**合格永久牌施加 1 层 Goopy；`Pael.cs:172–178` 的三张门槛只决定古神选项是否展示。`TriBoomerang.cs:23–33`、`PunchDagger.cs:24–32` 和 `GnarledHammer.cs:28–40` 分别为三张攻击施加 Instinct、一张攻击施加 5 层 Momentum、零到三张攻击施加 3 层 Sharp。`EnchantmentModel.cs:280–300` 拒绝状态、诅咒、任务、不可打出与已有附魔的牌（这些附魔均不可叠加）；`CardSelectCmd.cs:490–553` 在候选数不超过最少选择数时自动全选。模型接收已确认的永久牌 ID，不生成古神选项、商店报价或选择界面。

`FresnelLens.cs:23–73` 在奖励候选、商店候选及新牌实际入组前为直接获得格挡的牌施加 Nimble 2，不覆盖已有附魔。`Kifuda.cs:24–36` 让持有者选零至三张永久牌施加 Adroit 3。`MoltenEgg.cs`、`ToxicEgg.cs` 和 `FrozenEgg.cs` 共用 `EggRelicHelper.cs:10–20`，按牌型升级；`NoHookUpgrades` 只阻止奖励预览的 Egg，不阻止商店或实际入组。入组时 Molten/Toxic 不再升级已升级的牌，Frozen 仍按原版升级上限判断。`Hook.cs:1399–1420,1496–1518,1845–1850` 与 `CardPileCmd.cs:483–513` 区分成批改候选与逐张入组。已恢复的奖励快照不重复生成。

`BeautifulBracelet.cs:31–44` 依 `IEnumerableExtensions.TakeRandom` 完整洗牌后取最多四张可附魔的永久牌，施加 Swift 2；`ListExtensions.UnstableShuffle:45–59` 即使候选为空也从 `NonCombatGeneration` 取一次子种子。`WingCharm.cs:24–44` 用持有者的 `Rewards.NextItem` 给一张合格奖励施加 Swift 1：空集不推进，单候选仍推进一次。`Glitter.cs:18–35` 给所有合格奖励施加 Glam，不消耗随机数；按遗物顺序读取已变更的候选。同一玩家的多个奖励共用并推进自己的流，领取时不再抽样。输入使用明确的玩家已解析 RNG 状态，不从战斗 RNG 或旧 v1 快照猜测。

`SilkenTress.cs:42–82` 获得时扣清金币，对首批带 `IsCardReward` 的候选施加 Glam。`SilverCrucible.cs:94–147` 升级前三批这类奖励的所有可升级牌，不读取 `NoHookUpgrades`。二者的次数在 `Hook.AfterModifyingCardRewardOptions:730–737` 统一提交，生成时消耗，候选无可修改项也消耗；跳过整个修改阶段或恢复已经生成的奖励不消耗。`TreasureRoom.cs:34–47` 先增加 Silver Crucible 的到访数；其首个宝箱同时阻止金币与遗物生成（`OneOffSynchronizer.cs:79–95`、`TreasureRoomRelicSynchronizer.cs:96–116`），不读取已用升级次数。模型接通宝箱门槛，不预测箱内奖励。

`LavaLamp.cs:20–88` 在房间进入时复位；仅在战斗房间中，对 `CreatureCmd.cs:457–478` 传入的实际伤害接收者检查持有者、正数 `UnblockedDamage` 和非 `Unblockable`。若从未记录该伤害，则在同一房间的晚期奖励回调升级所有可升级候选，不读取 `IsCardReward` 或 `NoHookUpgrades`。战斗后的奖励结算保留伤害标记，下场战斗在 `CombatRoom.cs:222–227` 的房间回调重新初始化。单独恢复旧快照不凭空补出无伤状态。

`DemonTongue.cs:19–36` 同侧首次实际损血先标记再治疗，以 `AfterDamageReceived` 的实际接收者为准，敌方回合、零损血和仍死亡的致死回执不触发。`BeatingRemnant.cs:35–82` 在 Osty 定位或溢伤后，以 `min(amount, 20 - 已结算损失)` 修饰 HP 损失，遗物按原库存顺序执行；仅回执的实际 HP 损失累加，治疗不归还额度。`CreatureCmd.cs:303–355,456–479` 先计算同批回执再派发受伤钩子，因此额度不是对整个批次预扣的硬上限。`CombatManager.cs:723–742` 按真正开始回合的参战者复位，非参与者（包括额外回合中被跳过的队友）不复位。

`EmotionChip.cs:19,40–56` 在正常 `AfterPlayerTurnStart` 检查持有者收到的 `!WasFullyBlocked` 回执；显示状态仅供 UI，不能代替判定。`CombatHistoryEntry.cs:99–107` 只对比持有者独立的 `TurnNumber - 1`，敌方回合和额外回合不靠阵营或轮数猜测。`CreatureCmd.cs:325–354` 在真实接收者 HP 损失修饰后判定全挡，故零失血未必全挡。`OrbCmd.cs:155–167` 对每一槽依次检查战斗结束，再按次数钩子执行被动；较早槽位致死后跳过后续槽位。

`HiddenGem.cs:27–64` 从抽牌堆按可打出关键词、牌型及附魔后的 Replay 筛选，优先攻击、技能与能力牌；只给选中实例增加 2/3 Replay，不移牌。`TrueGrit.cs:27–49` 先获得格挡，再在基础版随机耗尽剩余手牌；升级版改用手牌选择。两者均依 `RunRngSet.cs:59–72` 使用独立选牌流；`Rng.cs:300–309` 空集不推进、单元素也推进一次。v1 的 `combatCardSelectionRng` 缺省不影响无需采样的路径，也不加入原校验和。

`PenNib.cs:53–65,94–166` 在牌移入 Play 后、牌面执行前累计攻击牌并按十取余，第十次绑定当前牌实例；仅该牌的普通完成钩子解除绑定。未绑定时，计数九只放大 Play 之外的来源牌（如预览）。实际倍增要求动力伤害、非空来源及持有者本体或 `Player.Osty` 为伤害者。`RainShot.cs:63–76` 的主伤害获倍增，后续溅射沿用本次伤害回执并仅走伤害上限修饰，不再乘二。无箭攻击和实际开始的自动攻击也会推进计数；v1 可选字段 `attackToDoubleCardId` 保留牌实例身份。

`ViolentChordPower.cs:21–27` 与 `MelodyCmd.cs:42–55` 比较持有者本回合第一条 Wah 开始记录的 **出牌身份**，而不是牌实例 ID 或 Wah 次数。`Lost Lute` 在前面自动打出第二次 Wah 时，第二次不触发，第一张恢复后仍触发；同一实例重新出牌也不重复触发。伤害为按实时层数结算的一组无动力、可格挡、无牌来源的直接伤害；不增加攻击命令历史，也不推进 Impaled。`ViolentChord.cs:16–31` 施加 9/12 层。

`LullabyPower.cs:44–70` 以持有者的 Wah、Cho、Ki **完成记录**为准。补齐第三个标签时，在普通出牌后阶段先锁存再给无动力格挡；首次施加时若三类已齐则只锁存，不补发格挡。`PowerCmd.cs:111–160` 的叠层路径不再调用 `AfterApplied`。只有持有者参与 `BeforeSideTurnStart` 才复位。v1 `lullabyTriggered: true` 可恢复已触发状态；缺历史且需要查标签时严格拒绝。

`Tune.cs:22–35` 施加 1 层 Tune，升级只把能量费从 2 降到 1。`TunePower.cs:20–26` 在玩家侧 `AfterSideTurnEnd`（`CombatManager.cs:1868–1895`，清手完成后）读持有者本回合的**已完成 Ki**。至少一次就按 Tune 当前层数施加 Free Card；重复 Ki 不倍增，队友或旧回合的 Ki 不计，已有层数叠加而非覆盖。含 Tune 的严格 v1 回放缺完整历史前缀时拒绝推进该玩家回合结束。

`FreeCardPower.cs:14–60` 分开处理费用与耗层：只在持有者的 Hand 或 Play 将普通能量费在 Late 阶段归零，不改变星费、能量 X 或弃牌堆查询。`CardModel.cs:1969–2004,2026–2097` 先支付、移入 Play，随后 `BeforeCardPlayed` 扣一层，所以原本零费、能量 X 和已进入实际出牌的自动牌也耗层；未出牌不耗层。不另存牌面费用覆盖，未使用层数可跨回合。

`VigorPower.cs:30–86`、`AimPower.cs:34–99` 与 `QuietusPower.cs:51–110`：符合条件的攻击在命令开始时绑定能力实例。每次命中的伤害修饰读实时层数；Vigor 和 Aim 在匹配的命令结束时扣除开始时层数，即使中途叠加也不多扣。原版这两种能力未清除旧绑定；剩余层数不会由另一张牌的新命令消耗。`GigantificationPower.cs:28–84` 以卡牌所有者为准（包括 Osty 代打），动力伤害乘 3；匹配命令结束时解除绑定并减一层。没有箭槽时不开始攻击；Rain Shot 只在成功占槽后开始一个分组，附着后才结束。其溅射不重复加算或乘算。终场抑制攻击后钩子，但普通 AttackCommand 仍记录攻击历史。

`Akabeko.cs:23–29`：只在持有者参与且其个人回合数不超过 1 时走普通能力命令施加 8 Vigor，能与现有层数叠加；熔毁不触发。`CreatureCmd.cs:635–650` 的死亡后清理覆盖模型中的这些攻击能力。

`Omnislice.cs:25–46` 与 `RainShot.cs:35–79` 共用回执溅射。`Omnislice` 没有 `FromArrow`，不清 Aim 或 Quietus。`EchoingSlash.cs:23–34` 每次实际击杀追加一轮，下一轮重新选取可命中的敌人；同一轮两次击杀会追加两轮。`AttackContext.cs:30–74` 仅派发一次前置和一次后置，不经过普通攻击的命中次数修饰（如 Thumbscrew），不生成 `CreatureAttacked` 历史。

`SkittishPower.cs:56–86`：只有带 `Move` 且来源为卡牌的攻击符合条件；在有序回执中只查自己的第一条，完全格挡后同组的后续扣血不会补触发。格挡在整组攻击完成后无动力、无牌来源地结算；两名玩家在同一侧回合共享该能力的触发标记。在另一侧回合结束时复位。`PowerCmd.cs:124–143` 的多人倍率仅用于能力首次施加到敌方，不重新缩放叠层或快照恢复的现有层数。

`BoneFlute.cs:17–30` 只查攻击者是否为 Osty、其 `PetOwner.Creature` 是否为遗物持有者。`AttackCommand.cs:663–666` 在最后一段后先记录命令，再派发 `AfterAttack`。它不查伤害回执，因此全挡同样触发；反伤杀死 Osty 不会抹去这次已发起命令的归属，`DieForYouPower.cs:40–51` 保留宠物。`Hook.cs:56–65,131–137` 与 `CreatureCmd.cs:751–760` 共同限制终局及死者格挡。

`AttackCommand.cs:663–666,683–685` 在记录原始攻击历史前保留每次伤害调用的回执组，`AttackContext.cs:55–59` 按 `AddHit` 的调用分组。`SuckPower.cs:22–45` 浅拷贝外层列表，删同组宠物主人的回执，再按正未格挡伤害的组数给力量；后继监听者会看到删改，历史及已结算的 HP 不变。`PainfulStabsPower.cs:24–62` 在死亡时保留，按首次出现顺序统计玩家受伤回执；`CardPileCmd.cs:1237–1254` 对存活玩家逐张生成无创建者的 Wound。两种能力只处理自身对不同阵营发起的动力攻击命令。

`CreatureCmd.cs:696–718` 的逃跑不是死亡：快照所有 Impaled 实例，不检查施加者生死，按队列拔箭且不传卡牌来源；再清能力、重置怪物状态机并加入逃跑名单（`CombatManager.cs:1445–1463`、`CombatState.cs:274–278`）。`ArrowCmd.cs:272–282` 先出队，再派发回调，才回收普通槽；已标记摧毁的槽跳过回调。最后一个主敌仍在场时 Twine 与 Yah 可正常结算，但 `EpicRetrieval.cs:42–47` 不会因无牌来源的拔箭给能量。

`FatGremlin.cs:50–79` 先醒来（仅演出），下一次行动进入共享逃跑命令。逃跑发生在敌方回合末的 Doom 之前。`CombatManager.cs:1506–1523` 每只怪行动后检查终局；只剩带 `MinionPower` 的次要敌人时，后续敌方行动及回合末不再执行。v1 可选 `escapedCreatures` 恢复逃跑名单，保留 HP 与逃跑顺序；FNV v1 不单独哈希该名单。

**范围边界。** 尚未接入 Gremlin Merc 的召唤、Heist 与赃款奖励，以及 Thieving Hopper 的偷牌和逃跑分支；Fossil Stalker 的完整状态机、Test Subject 的复活阶段及 Hellraiser 的抽牌自动出牌仍未覆盖。v1 Trace 未序列化攻击绑定；也不从已暂停的初始快照恢复出牌。v1 可恢复已建模的附魔实例及 Goopy 链接；局外附魔施加走显式 Expedition 动作，不从战斗快照推断。严格回放拒绝未建模的出牌和所需升级（包括 Dingy Dagger 的逐级增伤、Show Off 的实例累积）；能打出某张牌不代表所有能力或遗物组合已经实现。`AfterOrbEvoked` 的其他订阅者仍未覆盖。

本批以本地反编译树为规则输入：`AssemblyInformationalVersion` 含 `d09d48e516…`；3,887 个 C# 文件的原始指纹为 `ee7e2f617cdf5bfe515240e3cf3d68b27bcc0e1647711de7b615a060a9e049e8`，无 `decompilation.json`，不等同于锁定的 Windows x64 导出。未做实机验收。

- **Lean 工具链**: `leanprover/lean4:v4.36.0`（纯 `Std`，零 `Mathlib`）
- **可信核保证**: `Sts2Model/`、`Sts2Proofs/`、`Sts2Tests/` 与 `Sts2Sim/` 的代码主体无 `sorry`、自定义 `axiom` 或 `native_decide`
- **四库与核心边界保证**: `Sts2Model` 与 `Sts2Proofs`、`Sts2Tests`、`Sts2Sim` 分离，核心引擎不导入 `Content/`；下游工具示例如 [ReplayAnalyzerExample.lean](../contrib/examples/ReplayAnalyzerExample.lean) 归档于 `contrib/`，严格建构在核心公开 API 之上
- **审计与回归工具**: `lake test`（164 项单元/见证 + 5 域 2,456 条黄金向量）、`tools/Sts2VersionAudit`（`.NET 9` 零第三方 NuGet 包）与 `uv run python`（仅使用 Python 标准库）

---

## 1. 模块溯源对照表（Lean 4 / .NET 9 ↔ C# Reference）

### 1.1 `Sts2Model/Core/` 基础设施层

| Lean 4 模块 | C# 参考源码 (`reference/sts2/`) | 建模范围与关键对齐点 |
|---|---|---|
| [Sts2Model/Core/Dec.lean](../Sts2Model/Core/Dec.lean) | `System.Decimal`（贯穿 `Hook.cs`、`CreatureCmd.cs`、`PowerCmd.cs`、`Core.Models/*`） | 任意精度 base-10 有符号定点数 `(mantissa : Int, scale : Nat)`；`truncate` 采用 `Int.tdiv` 向零截断，严格对齐 C# `decimal.Truncate` 与 `(int)decimalVal`；含符号保号、交换律与单调性引理 |
| [Sts2Model/Core/Enums.lean](../Sts2Model/Core/Enums.lean) | `Core.ValueProps/ValueProp.cs`, `ValuePropExtensions.cs` 及 `CardType` / `CardRarity` / `TargetType` / `CardKeyword` / `CardTag` / `PowerType` / `PowerStackType` / `PowerInstanceType` / `RelicRarity` / `PileType` 等枚举 | 位标志与枚举定义完全对应 C# 原值；提供 `isPowered` / `isUnblockable` 等扩展判定函数 |
| [Sts2Model/Core/Enums.lean](../Sts2Model/Core/Enums.lean) 的 `AscensionLevel` / `AscensionVal` | `AscensionHelper.GetValueIfAscension` / `AscensionLevel` | A8 Tough Enemies 与 A9 Deadly Enemies 等进阶阈值；`AscensionVal.eval` 选择基础值或进阶值 |
| [Sts2Model/Core/Ids.lean](../Sts2Model/Core/Ids.lean) | `Core.Models/ModelId.cs`, `AbstractModel.cs`, `Core.Entities.Models/DeterministicModelComparer.cs`, `Core.Combat/CombatId.cs` | `ModelId (category, entry)`、`CreatureId` / `PlayerId` / `CardInstanceId` 等运行时 ID、`CanonicalModel α` vs 可变战斗实例区分，及字典序/确定性比较 |
| [Sts2Model/Core/Rng.lean](../Sts2Model/Core/Rng.lean) | `Core.Random/MegaRandom.cs`, `Rng.cs`, `RunRngSet.cs`, `Core.Extensions/ListExtensions.cs` | **Bit-exact** `SplitMix64` + `Xoshiro256**`、`NextDouble` / `NextFloat` / `NextGaussian` 前进状态及子 RNG 派生的 Fisher-Yates `UnstableShuffle`；含长度保持与置换群 (`List.Perm`) 证明 |
| 命名随机流：[`RunRngSet.fromNativeSeed`、`PlayerRngSet.fromNativeSeed`](../Sts2Model/Core/Rng.lean) | `RunRngSet.CreateRng`、`PlayerRngSet.CreateRng`、`Rng(ulong, string)`、`StringHelper.SnakeCase` / `GetDeterministicHashCode` | 输入已哈希的局种子，按 snake_case 流名的 XXH64 偏移派生；玩家流先加槽位，均以 UInt64 回绕。`uv run python scripts/check_combat_rng_seed.py` 分别核对两端流的首字与回绕向量。 |

### 1.2 `Sts2Model/Model/` 领域实体状态层

| Lean 4 模块 | C# 参考源码 (`reference/sts2/`) | 建模范围与关键对齐点 |
|---|---|---|
| [Sts2Model/Model/Cost.lean](../Sts2Model/Model/Cost.lean) | `Core.Entities.Cards/CardEnergyCost.cs`, `LocalCostModifier.cs`, `TemporaryCardCost.cs` | 绝对/相对局地费用修正 (`Absolute` / `Relative`, `IsReduceOnly`)、过期策略 (`WhenPlayed` / `EndOfTurn` / `EndOfCombat`)、X 费捕获值、升级减费及 `GetWithModifiers` 计算顺序 |
| [Sts2Model/Model/Card.lean](../Sts2Model/Model/Card.lean) | `Core.Models/CardModel.cs`, `EnchantmentModel.cs`, `AfflictionModel.cs`, `Core.Entities.Cards/CardPile.cs`, `CardPlay.cs` | `CardInstance`、`EnchantmentInstance`、`AfflictionInstance`、`PlayerPiles`（Draw / Hand / Discard / Exhaust / Play 五个战斗牌堆，上限 `maxCardsInHand = 10`）与 `CardPlay` 记录 |
| [Sts2Model/Model/Power.lean](../Sts2Model/Model/Power.lean) | `Core.Models/PowerModel.cs`, `Core.Entities.Powers/*.cs` | `PowerInstance`、`clampPowerAmount`（`[-999999999, 999999999]`）、`shouldRemoveDueToAmount` 及 `getTypeForAmount`（处理 `Counter + AllowNegative` 在负值时显式视为 Debuff） |
| [Sts2Model/Model/Creature.lean](../Sts2Model/Model/Creature.lean) | `Core.Entities.Creatures/Creature.cs`, `DamageResult.cs`, `SummonResult.cs` | 生物 HP / Block / Powers / `IsPrimaryEnemy` / Osty 标志、`loseHpInternal` 与 `DamageResult` 全字段（含 `overkillDamage` / `wasBlockBroken` / `wasFullyBlocked`） |
| [Sts2Model/Model/Orb.lean](../Sts2Model/Model/Orb.lean) | `Core.Entities.Orbs/OrbQueue.cs`, `Core.Models/OrbModel.cs`, `Core.Models.Orbs/*.cs` | `OrbQueue`（最大槽位 `maxCapacity = 10`）及 Lightning / Frost / Dark / Plasma / Glass 五类充能球模型 |
| [Sts2Model/Model/Player.lean](../Sts2Model/Model/Player.lean) | `Core.Entities.Players/Player.cs`, `PlayerCombatState.cs`, `Core.Entities.FoolArrows/ArrowSlot.cs` | 玩家套牌 `deck`、战斗资源 `energy` / `stars`、遗物/药水、Fool `ArrowSlot` 及 Regret/Regent 星能换算检查 `checkResourcesFor` |
| [Sts2Model/Model/State.lean](../Sts2Model/Model/State.lean) | `Core.Combat/CombatState.cs`, `PendingLossState.cs`, `Core.Runs/RunState.cs` | 完整 `CombatState`（`allies`、`enemies`、`players`、`modifiers`、`dominion`、`history`、`pendingLoss`、`rng`）与 `RunState` |

### 1.3 `Sts2Model/Hook/` 钩子总线与 Modding 注册层

| Lean 4 模块 | C# 参考源码 (`reference/sts2/`) | 建模范围与关键对齐点 |
|---|---|---|
| [Sts2Model/Hook/Registry.lean](../Sts2Model/Hook/Registry.lean) | `Core.Hooks/Hook.cs`, `CombatState.cs` (`IterateHookListeners`, `Contains`), `RunState.cs` (`IterateHookListeners`) | `Hook.cs` 全部 **154** 个公开钩子名录（`16 Before` / `68 After` / `41 Modify` / `27 Should` / `2 Try`）、13 种 `ListenerRef`、快照收集 (`snapshotCombatListeners` / `snapshotRunListeners`) 与执行前存活校验 (`isListenerAlive`) |
| [Sts2Model/Hook/ModHelper.lean](../Sts2Model/Hook/ModHelper.lean) | `Core.Modding/ModHelper.cs`, `Core.Models/AbstractModel.cs`, `Core.Models.Powers/*.cs`, `Core.Models.Relics/*.cs` | 统一建模 `HookBehavior` 接口、`ModPoolRegistry`（卡池/遗物池/药水池不可逆冻结 `isFrozen`）与 `ModHookRegistry`（Ordinal 字符串排序去重注册表） |
| [Sts2Model/Hook/Pipeline.lean](../Sts2Model/Hook/Pipeline.lean) | `Core.Hooks/Hook.cs` | 完整还原 `ModifyDamage` / `ModifyDamageInternal`（附魔 → 加算 → 乘算 → 后期乘算 → 上限截断 → `max 0`）、`ModifyBlock`、`ModifyHpLost`（Before/After Osty 四阶段与截断增量日志）、`ModifyEnergyCostInCombat`（含 `originalCost < 0` 早返回）、`ModifyPowerAmountGiven/Received`、`ModifyPreBlockDamageTarget`、`ModifyUnblockedDamageTarget` 及 `Should*` / `Before*` / `After*` 流水线 |
| `modifyHandDraw` / `setupPlayerTurn` | `Core.Hooks/Hook.cs` → `Core.Combat/CombatManager.cs::SetupPlayerTurn` → `Core.Commands/CardPileCmd.cs::DrawInternal` | 首回合双遗物走普通阶段；支持 Late 与修改后回调；Imbued/Innate 重排、手牌上限、正小数向上取整 |
| `modifyMaxEnergy` / `setupPlayerTurn` | `Core.Hooks/Hook.cs::ModifyMaxEnergy` → `Core.Entities.Players/PlayerCombatState.cs::{MaxEnergy,ResetEnergy,AddMaxEnergyToCurrent}` | Decimal 的监听者折叠后向零截断；重置或累加本回合最大能量 |
| `setupPlayerTurn` 能量重置后回调 | `Core.Hooks/Hook.cs::AfterEnergyReset`、`Core.Models.Powers/{Spinner,EnergyNextTurn,Radiance,LightningRod}Power.cs`、`Core.Commands/OrbCmd.cs` | 正常/Late 各自取监听快照，在抽牌前派发增能、充球和层数结算 |

### 1.4 `Sts2Model/Command/` 与 `Sts2Model/Combat/` 战斗命令与状态机层

| Lean 4 模块 | C# 参考源码 (`reference/sts2/`) | 建模范围与关键对齐点 |
|---|---|---|
| [Sts2Model/Command/AttackCommand.lean](../Sts2Model/Command/AttackCommand.lean) | `Core.Commands.Builders/AttackCommand.cs` | 多段攻击构建器，按段分发伤害、汇总 `DamageResult` 并驱动 `AfterAttack` |
| [Sts2Model/Command/CreatureCmd.lean](../Sts2Model/Command/CreatureCmd.lean) | `Core.Commands/CreatureCmd.cs`、`Core.Entities.Creatures/Creature.cs`、`SelfFormingClay.cs`、`SlipperyPower.cs` | 伤害预计算 → 伤前反应 → 目标改写 → 格挡吸收 → Osty 转伤和溢伤 → 按实际接收者执行伤后回调；仍死亡的致死结果不触发 Clay 或层数扣减，已开始的伤害不因反应杀死攻击者而中断 |
| [Sts2Model/Command/CardCmd.lean](../Sts2Model/Command/CardCmd.lean) | `Core.Commands/CardCmd.cs`、`CardPileCmd.cs`、`Core.Models/CardModel.cs`、`ReboundPower.cs`、`CorruptionPower.cs` | 抽牌/弃牌/消耗/洗牌与支付；普通和可暂停出牌共用收尾，先求牌自身归堆位置，再顺序修改并通知确实改变位置的监听者；回手遇满手改入弃牌堆。生成牌先记历史，再尝试入堆，最后派发生成监听 |
| [Sts2Model/Command/PowerCmd.lean](../Sts2Model/Command/PowerCmd.lean) | `Core.Commands/PowerCmd.cs`, `Core.Models/PowerModel.cs`, `Core.Models.Powers/ArtifactPower.cs` | 能力施加：`Single` 幂等覆盖、`Counter` 叠加、Artifact 对可见 Debuff（含可负 Counter 降为负数场景）拦截并自减 1、`±999999999` 截断、零/非正值自动移除 |
| [Sts2Model/Command/PlayerCmd.lean](../Sts2Model/Command/PlayerCmd.lean) | `Core.Commands/PlayerCmd.cs`、`NoEnergyGainPower.cs`、`StarNextTurnPower.cs`、`BlackHolePower.cs`、`ChildOfTheStarsPower.cs` | 能量效果不改变回合复位；星星增益（含延迟增益）在资源入账后派发，Child of the Stars 在支付后给格挡，Black Hole 的支付伤害在 `OnPlay` 后、归堆前派发 |
| [Sts2Model/Command/OrbCmd.lean](../Sts2Model/Command/OrbCmd.lean) | `Core.Commands/OrbCmd.cs`、`Core.Models.Orbs/*.cs`、`ThunderPower.cs`、`Voltaic.cs` | 共用被动/激发/满槽充能路径；Thunder 沿用激发抽到的存活目标、不再抽样，Voltaic 读取本人已成功充入的雷电球事件 |
| [Sts2Model/Command/HookEffects.lean](../Sts2Model/Command/HookEffects.lean) | `Hook.cs` 与原版命令模块 | 回合、抽牌与生成后的效果指令共用执行器；手牌回合末伤害保留牌源 |
| [Sts2Model/Combat/GameAction.lean](../Sts2Model/Combat/GameAction.lean) | `Core.GameActions/{GameAction,ActionExecutor,PlayCardAction,EndPlayerTurnAction,UndoEndPlayerTurnAction}.cs` | 多人同步确定的 `GameAction` 队列模型与序列化执行器 |
| [Sts2Model/Combat/MonsterAI.lean](../Sts2Model/Combat/MonsterAI.lean) | `Core.MonsterMoves.MonsterMoveStateMachine/*.cs` | `MonsterState`（`MoveState` / `ConditionalBranchState` / `RandomBranchState`）与良基无环 (`StrictlyDecreasingRank`) 状态机解析 |
| [Sts2Model/Combat/TurnLoop.lean](../Sts2Model/Combat/TurnLoop.lean) | `Core.Combat/CombatManager.cs`、`Core.Models.Powers/{Poison,Doom,Plating,Ritual,Vulnerable,Weak,Frail}Power.cs`、`OrbQueue.cs` | 两阶段结束玩家回合，Hook 收集/执行回合始末效果；Poison 先伤后按存活减层、Doom 敌侧回合末处决、Plating 格挡与衰减、Ritual 叠加力量、球被动及停战早退 |

### 1.5 `Sts2Model/Multiplayer/`、`Combat/EffectM` 与 `Replay/` 无头多人时间线与仿真层

| Lean 4 模块 | C# 参考源码 (`reference/sts2/`) | 建模范围与关键对齐点 |
|---|---|---|
| [Sts2Model/Multiplayer/ActionQueueSet.lean](../Sts2Model/Multiplayer/ActionQueueSet.lean) | `Core.Entities.Actions/GameActionState.cs`, `Core.Entities.Multiplayer/{GameActionType,PlayerChoiceOptions}.cs`, `Core.GameActions.Multiplayer/{ActionQueueSet,PlayerChoiceSynchronizer}.cs` | 多玩家独立动作队列、`getReadyAction` 最小 ID 选择、`pauseActionForPlayerChoice`（含 `cancelPlayCardActions` 与 `waitingForResumption` 缓冲）、`resumeAction` 及 `ChoiceStream` |
| [Sts2Model/Model/History.lean](../Sts2Model/Model/History.lean) | `Core.Combat.History/CombatHistory.cs`, `Entries/*.cs` (18 种), `Core.Runs.History/*.cs` (9 种) | 全量 18 种战斗语义历史 (`CombatHistoryEntryEx`)、通用步索引包装 `TimedCombatHistoryEntry`、9 种局外历史 (`RunHistoryEntryEx`) 与单次命中归因快照 `DamageAttribution` |
| [Sts2Model/Combat/EffectM.lean](../Sts2Model/Combat/EffectM.lean) | 脱机无 UI 效果 DSL（抽象自 `Cards/*.cs`, `Potions/*.cs`, `Monsters/*.cs`） | 闭环纯函数效果解释器（`execPlayCardHeadless`、`execUsePotionHeadless`、`execEnemyTurnHeadless`）与长尾 `OpaqueStateDelta` 黑盒步进 |
| [Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean) | `Core.Models.{Powers,Cards,Potions,Monsters}/*.cs` | `vanillaEffectEnv` 唯一原版卡牌入口；每个 `OnPlay` 由生成或手写实现，缺项拒绝；`exploratoryVanillaEffectEnv` 显式近似，药水与怪物分发不变 |
| [Sts2Model/Replay/Timeline.lean](../Sts2Model/Replay/Timeline.lean) | `Core.Multiplayer.Replay/{CombatReplay,CombatReplayEvent,CombatReplayEventType,CombatReplayWriter}.cs`, `ChecksumTracker.cs` | 统一时间线事件流、`buildArchive` 关键帧归档、随机定位 `seek`、通用分叉 `forkTimeline`、纯内核可归约 64 位 FNV-1a 状态校验和 (`computeStateChecksum`) 与视角切换 `switchViewer` |
| [Sts2Model/Replay/TraceCodec.lean](../Sts2Model/Replay/TraceCodec.lean) | `NetFullCombatState.cs`、`CombatReplayEvent.cs`、`ChecksumTracker.cs` | `schemaVersion = 1`，64 位整数用十进制字符串；战斗 `ascensionLevel` 可回退到局状态；以 `petOwnerId` 和 `applierId` 保存归属，不保存初始历史 |

### 1.6 `Sts2Model/Mechanics/` 角色核心机制层

| Lean 4 模块 | C# 参考源码 (`reference/sts2/`) | 建模范围与关键对齐点 |
|---|---|---|
| [Sts2Model/Mechanics/Orbs.lean](../Sts2Model/Mechanics/Orbs.lean) | `Core.Models.Orbs/*.cs`、`OrbCmd.cs` | Plasma 在回合开始触发；其他内置球在回合结束前触发。实际效果统一调用 `OrbCmd` |
| [Sts2Model/Mechanics/Necrobinder.lean](../Sts2Model/Mechanics/Necrobinder.lean) | `Core.Commands/OstyCmd.cs`, `Core.Models.Powers/DieForYouPower.cs`, `DoomPower.cs` | Osty 召唤/复活与动力攻击代伤；模型在敌方回合末对 `HP ≤ DoomAmount` 的活目标调用 `kill`，未覆盖玩家侧 Doom 结算 |
| [Sts2Model/Mechanics/Regent.lean](../Sts2Model/Mechanics/Regent.lean) | `Core.Commands/ForgeCmd.cs`, `Core.Models.Cards/SovereignBlade.cs`, `PlayerCombatState.cs` | 星辰 (`Stars`) 资源、1 点缺少的能量由 2 颗星替代 (`shouldPayExcessEnergyCostWithStars`)、`Forge` 自动生成/强化 `SovereignBlade` 并标记锻造状态 |
| [Sts2Model/Mechanics/Fool.lean](../Sts2Model/Mechanics/Fool.lean) | `Core.Entities.FoolArrows/{ArrowSlot,ArrowStatus}.cs`, `Core.Commands/ArrowCmd.cs`, `ImpaledPower.cs` | `Retrieved` / `Away` / `Destroyed`、末可用槽预留、施加者独立绑定和箭拔除 |
| [Sts2Model/Mechanics/Melody.lean](../Sts2Model/Mechanics/Melody.lean) | `Core.Commands/MelodyCmd.cs`, `Coda.cs`, `ChoLimbs.cs` | 旋律标签去重、首次开始与已完成出牌查询、费用修饰 |
| [Sts2Model/Mechanics/Dread.lean](../Sts2Model/Mechanics/Dread.lean) | `Core.Models.Dread/{DreadRunModel,DominionModel}.cs`, `Core.Models.Cards/AscendersBane.cs` | `Dread` 模式生命周期：`actIndex > 0` 插入 `Ascender's Bane`、进房附加 `Dominion`、进入 Boss 房强制清除当前幕 `Dominion` |

### 1.7 `Sts2Model/Run/`（7 通用模块）与 `Content/{Characters,Encounters}/` 局外建模

| Lean 4 模块 | C# 参考源码 (`reference/sts2/`) | 建模范围与关键对齐点 |
|---|---|---|
| [Sts2Model/Run/Map.lean](../Sts2Model/Run/Map.lean) | `Core.Map/{MapCoord,MapPoint,StandardActMap}.cs` | 坐标图、行单调递增路径 (`StrictlyRowIncreasing`) 与 `ActMap` DAG 拓扑结构 |
| [Sts2Model/Run/Odds.lean](../Sts2Model/Run/Odds.lean) | `Core.Odds/{CardRarityOdds,PotionRewardOdds,UnknownMapPointOdds}.cs`, `Core.Runs/RelicGrabBag.cs` | 双轨建模：精确 `Dec` 版 `CardRarityOddsDec`（供内核定量/边界定理证明）+ bit-exact IEEE-754 `Float32` 版 `CardRarityOddsF32`（供 `.NET 9` 位级对拍）；未知房间保底负概率排除与 `RelicGrabBag` 前后抽取队列 |
| `PotionRewardOdds` | `PotionRewardOdds.cs:54–72` | Float32 严格小于，精英奖励阈值加 `0.25 × 0.5`，成功减 `0.1`、失败加 `0.1`；强制掉落提前返回，不改赔率或 RNG。`uv run python scripts/check_potion_reward_odds.py` 独立核对阈值和补偿。 |
| [Sts2Model/Run/Acquisition.lean](../Sts2Model/Run/Acquisition.lean) | `Core.Rewards/LinkedRewardSet.cs`, `Core.Runs/RunState.cs` | 地图跳转、`LinkedRewardSet` 互斥选取、切幕重置 `UnknownMapPointOdds` 与 Dread 领域状态刷新 |
| [Sts2Model/Run/Expedition.lean](../Sts2Model/Run/Expedition.lean) | `RunManager.EnterMapCoord` / `EnterNextAct` / `WinRun`、`CombatRoom`、`Player.PopulateCombatState` / `AfterCombatEnd`、`RewardsSet` | 显式地图/房间输入，分离战斗实例与永久牌组，使用战斗引擎首次返回的结果；奖励处理、二 Boss 与最终事件分阶段 |
| [Sts2Model/Run/Expedition.lean](../Sts2Model/Run/Expedition.lean) | `PotionReward.cs:54–101`、`PotionCmd.cs:28–60`、`Player.cs:635–713`、`PotionModel.cs:301–307` | 已填充药水奖励的满槽保留、首空槽、弃置不移动、跨房消费；交互不重抽已解析奖励 |
| [Sts2Model/Run/Rewards.lean](../Sts2Model/Run/Rewards.lean)、[Sts2Model/Run/Rewards.lean](../Sts2Model/Run/Rewards.lean) | `RewardsSet.cs:85–100,126–147,223–255`、`PlayerOddsSet.cs:22–26`、`PotionRewardOdds.cs:54–72`、`PotionFactory.cs:76–95`、`GoldReward.cs:69–73`、`CardFactory.cs:90–109,215–305`、`WhiteBeastStatue.cs:11–22` | 同一玩家的 Rewards 流先决出掉落，再填充金币、药水、三张牌；Float32 补偿及原版升级比较，不按已建模效果筛池；末幕无默认抽样 |
| [Sts2Model/Content/Characters/Silent.lean](../Sts2Model/Content/Characters/Silent.lean)、[Content/Characters/Silent.lean](../Sts2Model/Content/Characters/Silent.lean) | `SilentCardPool.cs:24–137`、`CardPoolModel.cs:101–114`、`CardCreationOptions.cs:79–106,132–136`、`CardModel.cs:1196–1213`、`SilentPotionPool.cs:16–32`、`SharedPotionPool.cs:13–86`、`PotionFactory.cs:92–95` | 单人候选按原版顺序过滤六个 Epoch 和多人专用卡；药水按职业、共享顺序拼接；抽到的牌仅记 ID 与升级，缺构造或出牌规则在领取时拒绝 |
| [MerchantStockRoll.lean](../Sts2Model/Run/Merchant.lean)、[MerchantCards.lean](../Sts2Model/Run/Merchant.lean) | `MerchantInventory.cs:22–35,125–165,192–205,238–246`、`MerchantCardEntry.cs:36–48,65–90,108–143`、`MerchantRelicEntry.cs:36–49`、`MerchantPotionEntry.cs:27–34,49–90`、`RelicGrabBag.cs:156–173,218–272`、`CardFactory.cs:37–79`、`CardRarityOdds.cs:96–125`、`Rng.cs:189–196` | 先两次遗物稀有度、后取袋并定价，再选药水并定价；最后五张有色、两张无色，折扣重新抽价后向下取半。仅推进 Shops，不改掉落补偿；完整报价保留未建模商品 |
| [卡牌构造表](../Sts2Model/Content/Cards/Verify.lean)、[跨战夹具](../Sts2Tests/Fixtures/OvergrowthFixture.lean) | `Acrobatics.cs:14–34`、`CardSelectCmd.cs:653–679,721–734`、`Flechettes.cs:18–43`、`CalculatedVar.cs:62–70`、`Slice.cs:19–43`、`ExplosiveAmpoule.cs:18–36` | 原始掉落沿现有构造、升级、暂停恢复、动态多段及全体伤害路径领取并结算；领取或跳过不额外消耗 Rewards 流 |
| [Sts2Model/Content/Encounters/Acts.lean](../Sts2Model/Content/Encounters/Acts.lean) | `CombatState.CreateCreature`、`Creature.SetUniqueMonsterHpValue`、`VantomBoss.cs:35–38`、`FuzzyWurmCrawlerWeak.cs:12–20`、`FuzzyWurmCrawler.cs:29–33,48–89`、`TunnelerWeak.cs:12–20` | 按遭遇生成顺序消耗 Niche 流；Overgrowth 弱遭遇的酸液、蓄力与独立进阶阈值使用共用行动解释器 |
| [Sts2Model/Core/Rng.lean](../Sts2Model/Core/Rng.lean)、[Sts2Model/Run/Rooms.lean](../Sts2Model/Run/Rooms.lean)、[Sts2Model/Content/Encounters/Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) | `StringHelper.cs:139–152`（`XxHash64`）、`EncounterTag.cs`、`GrabBag.cs`、`RoomSet.cs`、`ActModel.cs:339–456`、`Overgrowth.cs`、`EncounterModel.cs:255–282`、`RunManager.cs:819–839` 及 Overgrowth 全 22 遭遇 `.cs` | 纯内核 UTF-8 + XXH64 哈希与 `Rng.forEncounter`；通用 `GrabBag` / `ActRoomSet` / `generateActRooms`（含标签去重、多人/Blitz 房间数、首局教学 `SwapToOrCreateAtIndex`、Boss 发现序、Epoch 门控与 A10 Double Boss）；Overgrowth 22/22 全量遭遇（含 5 个随机变体、Inklets 中位旋风、Nibbits 前后槽、The Kin / Ceremonial Beast Dread 缩放）与 `Expedition.startOvergrowthEncounter` |
| [Sts2Model/Content/Encounters/Acts.lean](../Sts2Model/Content/Encounters/Acts.lean)、[Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean) | `NibbitsWeak.cs:18–22`、`NibbitsNormal.cs:13–29`、`Nibbit.cs:28–38,70–118`、`CombatState.cs:512–517` | 单只/前槽/后槽各自初始化同一行动循环；先后槽顺序建立同侧互异生命，不消耗 Monster AI；缺已解析招式时拒绝 |
| [Sts2Model/Content/Encounters/Acts.lean](../Sts2Model/Content/Encounters/Acts.lean)、[Sts2Model/Command/PowerCmd.lean](../Sts2Model/Command/PowerCmd.lean)、[Sts2Model/Hook/ModHelper.lean](../Sts2Model/Hook/ModHelper.lean)、[Sts2Model/Command/CreatureCmd.lean](../Sts2Model/Command/CreatureCmd.lean) | `ShrinkerBeetleWeak.cs:10–20`、`ShrinkerBeetle.cs:21–67`、`BeetleJuice.cs:19–35`、`ShrinkPower.cs:25–41,80–107`、`PowerCmd.cs:110–161,169–203`、`CreatureCmd.cs:619–647` | 甲虫永久 `-1`、甲虫汁有限 `+4`；原施加者保留；有限层按所属侧减少；仅持有者的动力攻击乘 0.70；非玩家源死亡才解除 |
| [Sts2Model/Content/Encounters/Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean) | `AncientEventModel.cs:165–185,259–266,299–357`、`Pael.cs:25–78,172–191` | 二幕 Pael 入场缺血治疗、Weary Traveler 截断、已解析三池与资格校验；Claw 与 Blood 共用局外获得入口 |
| [Sts2Model/Content/Encounters/Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean) | `Nonupeipe.cs:36–49,144–154`、`AncientEventModel.cs:165–185,259–276`、`BeautifulBracelet.cs:31–37` | 三幕古神入场治疗复用；单池三项去重、Swift 资格、按显示槽领取及玩家随机流隔离 |
| [Sts2Model/Command/CreatureCmd.lean](../Sts2Model/Command/CreatureCmd.lean)、[Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean) | `BurrowedPower.cs:16–42`、`Creature.cs:524–543`、`MonsterModel.cs:425–430`、`Tunneler.cs:40–54,69–103,132–146` | 破盾共用监听；潜地格挡跨回合保留，主动破盾和伤害破盾均排入一次 `STUNNED`，不写常规行动滚动日志，之后回到 Bite |
| [Sts2Model/Command/HookEffects.lean](../Sts2Model/Command/HookEffects.lean)、[Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean) | `TheInsatiable.cs:58–78,105–183`、`SandpitPower.cs:33–37,70–124`、`FranticEscape.cs:28–50`、`Hook.cs:1214–1225`、`CardPileCmd.cs:507–511` | 二幕 The Insatiable：逐玩家绑定沙坑、按 Shuffle 流随机入堆、侧回合晚阶段到期、解除后的强制死亡和打出牌实例费用递增 |
| [Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean)、[Sts2Model/Run/Expedition.lean](../Sts2Model/Run/Expedition.lean) | `Aeonglass.cs:42–98,111–184`、`WitheringPresencePower.cs:46–58`、`Wither.cs:54–100`、`RunManager.cs:1394–1427`、`TheArchitect.cs:330–369` | 第三幕附着目标的出牌计数、变化中的手牌末伤害、随机状态与强度增长；首领胜利不直接进入整局胜利，Architect 的 Proceed 才记胜 |
| [Sts2Model/Run/Expedition.lean](../Sts2Model/Run/Expedition.lean) | `RewardsSet.cs:85–100,154–165`、`NRewardsScreen.cs:575–589`、`RoyaltiesPower.cs:14–17` | 末幕所有首领禁止默认掉落，保留已解析附加奖励；可推进空奖励页，双首领仍由地图点决定换幕或进入终局 |
| [Sts2Tests/Fixtures/SilentVictoryFixture.lean](../Sts2Tests/Fixtures/SilentVictoryFixture.lean) | `Silent.cs:34–60`、`EncounterModel.cs:65–100`、`RewardsSet.cs:223–255`、`MerchantCardEntry.cs:36–48,114–142`、`RunManager.cs:1394–1427` | 原版起始牌组经已解析奖励、商店、营火和三幕首领，实际把同一份 Expedition 推进到 Architect 胜利；不从存档恢复或重置跨战牌组 |

### 1.8 `Sts2Model/Catalog/`, `Sts2Model/Content/`, `Sts2Tests/`, `Sts2Sim/` 与 `tools/`

| 文件 | 参考源 / 职责 | 说明 |
|---|---|---|
| [Sts2Model/Catalog/Types.lean](../Sts2Model/Catalog/Types.lean) | 静态目录类型与排序归并引理 | 定义 `RelicCatalogEntry`、`PowerCatalogEntry` 与 `isStrictlySorted` / `strictlySorted_join` / `isStrictlySorted_implies_nodup` |
| [Sts2Model/Catalog/Relics.lean](../Sts2Model/Catalog/Relics.lean) · [Powers.lean](../Sts2Model/Catalog/Powers.lean) | `MegaCrit.Sts2.Core.Models.{Relics,Powers}/*.cs` | 全部 **316** 个原版遗物（分 11 块）与 **304** 个具体能力（分 11 块） |
| [TemporaryPowers.lean](../Sts2Model/Catalog/TemporaryPowers.lean) | 四种 `Temporary*Power` 基类及 `IsPositive` | 22 条临时属性 ID、基础能力与方向映射 |
| [Sts2Model/Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean) | 纯 Lean 4 内核目录证明 | 遗物 316 / 能力 304 精确数量定理与 `Nodup` 定理（零 `native_decide`） |
| [Sts2Model/Content/Cards/Verify.lean](../Sts2Model/Content/Cards/Verify.lean) | `MegaCrit.Sts2.Core.Models.Cards/*.cs` | 统一 `CardDef` 按原版卡池拆分 9 文件（717 全量造牌 + 589/717 可执行 `OnPlay`）及分池 `Nodup` 证明 |
| [Sts2Model/Content/Potions/Verify.lean](../Sts2Model/Content/Potions/Verify.lean) · [Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean) | `Potions/*.cs` · `Monsters/*.cs` | 40 个 `PotionDef` 与 28 个 `MonsterDef`（含状态图良构 `allMonsterDefs_wellFormed`） |
| [Sts2Model/Content/Registry.lean](../Sts2Model/Content/Registry.lean) | `Std.HashMap` 统一环境汇总 | O(1) 分派 `vanillaBehaviorRegistry`、`instantiateCard`、`lookupCardUpgrade` 与 `vanillaEffectEnv` |
| [Sts2Tests/](../Sts2Tests/Main.lean) | `lake test` 独立回归套 | 5 域（`Core`/`Combat`/`Cards`/`Replay`/`Run`）164 项单元/见证测试 + 2,456 条黄金回归向量（`Sts2Tests/Data/*.tsv`） |
| [Sts2Sim/Main.lean](../Sts2Sim/Main.lean) | 极简 CLI (`lake exe sts2sim`) | `--audit-card-programs`、`--export-sample-trace`、`--inspect` 及原生只读存档审计 |
| [Sts2Sim/RunHistoryAudit.lean](../Sts2Sim/RunHistoryAudit.lean) · [ActMapAudit.lean](../Sts2Sim/ActMapAudit.lean) | `RunHistory` / `SerializableRun` | 两个独立只读命令：schema 9 账目与终局记录，schema 16 当前幕图和已走边 |
| [tools/Sts2VersionAudit/Program.cs](../tools/Sts2VersionAudit/Program.cs) · [BehaviorInventory.cs](../tools/Sts2VersionAudit/BehaviorInventory.cs) | 轻量化 Roslyn 版本差异审计器 | 仅输出 `docs/model_behavior_inventory.json`（1,527 个具体模型指纹雷达）并支持 `--diff old.json new.json` |
| [contrib/](../contrib/README.md) | 归档外围工具与下游示例 | `timeline_viewer`、`silent_rl`、`observed_combat` 与 `examples`（`ModTemplates`、`ReplayAnalyzerExample`） |

---

## 2. 已证明的形式化定理全表（全部纯 Lean 4 内核证明，零 `sorry` / `native_decide`）

### 2.1 伤害与格挡管线 — [Sts2Proofs/DamagePipeline.lean](../Sts2Proofs/DamagePipeline.lean)

| 定理名 | 核心保证 |
|---|---|
| `modifyDamageWithListeners_nonneg` | 带监听器伤害管线输出恒满足 `Dec.Nonneg` |
| `modifyDamage_nonneg` | `Hook.ModifyDamage` 结果恒非负 |
| `modifyBlockWithListeners_nonneg` | 带监听器格挡管线输出恒非负 |
| `modifyBlock_nonneg` | `Hook.ModifyBlock` 结果恒非负 |
| `damage_cap_dominates` | 伤害上限（如 `IntangiblePower` 压制至 1）最终主导结果上界 |
| `capOnly_damage_eq` | 仅封顶的命令直接封顶输入数值，不再应用附魔、加算、乘算 |
| `enchantment_applied_before_listeners` | 附魔伤害修正必先于能力/遗物全局监听器生效 |
| `unpowered_ignores_powered_damage_modifiers` | 非动力攻击（`!isPoweredAttack`）跳过力量等动力加算与易伤/虚弱等动力乘算 |
| `unpoweredAttack_does_not_claim_attack_powers` | 非动力攻击不绑定或消耗攻击作用域能力 |
| `firstUnblocked_ignores_later_hits` | 攻击收尾只使用该接收者的第一条伤害回执，后续命中不改变判定 |
| `unpowered_ignores_powered_block_modifiers` | 非动力获得格挡（`!isPoweredCardOrMonsterBlock`）跳过敏捷与脆弱修正 |
| `stretch_ignores_unpowered_block` | 非动力格挡不会取得 Stretch 增益 |
| `accuracy_ignores_unpowered` | 非动力伤害不受 Accuracy 增伤 |
| `pen_nib_distinguishes_preview_binding_and_cap_only` | 预览、Play 中实例匹配及仅伤害上限路径分别按各自乘区结算 |
| `unblockable_bypasses_block` | `ValueProp.unblockable` 伤害完全无视目标现有格挡、不消耗格挡直接扣血 |
| `truncate_ofNat` | 自然数转换与向零截断幂等一致性引理 (`(Dec.ofNat n).truncate = (n : Int)`) |
| `damage_block_hp_conservation` | 存活生物受 `dmg ≤ Creature.statCap` 伤害时严格满足 `blocked + res.unblockedDamage + res.overkillDamage = dmg`，且准确扣减 `block` 与 `currentHp` |
| `osty_redirection_conservation` | Osty 与 Necrobinder 本体均存活且 `unblocked ≤ Creature.statCap` 时，Osty 承伤与溢出转伤满足 `res1.unblockedDamage + res2.unblockedDamage + res2.overkillDamage = unblocked` |
| `vulnerable_factor_bounds` / `vulnerable_damage_ge_unvulnerable` / `vulnerable_damage_strictly_gt_for_ge_two` | 易伤 `×1.5` 与 Paper Phrog `×1.75` 对非负伤害严格单调；且对任意整数基础伤害 `n ≥ 2`，易伤截断后整数伤害严格更高 |
| `vulnerable_with_paper_phrog_powered_and_unpowered` | `PAPER_PHROG` 仅对持有者的非自身动力攻击将 Vulnerable 乘数升为 `1.75`，自伤保持 `1.5`，非动力攻击跳过（`1.0`） |
| `undyingSigil_requires_powered_doomed_other` | `UNDYING_SIGIL` 仅当其他单位以动力攻击袭击持有者且攻击者 `currentHp ≤ DOOM_POWER` 时将伤害减半（`0.5`） |
| `conductorsBatonPower_powered_and_unpowered` | `CONDUCTORS_BATON_POWER` 仅对持有者受到的动力攻击乘 `0.75`，非动力攻击不生效（`1.0`） |

### 2.2 Hook 快照与 Modding 安全性 — [Sts2Proofs/HookSafety.lean](../Sts2Proofs/HookSafety.lean)

| 定理名 | 核心保证 |
|---|---|
| `runSnapshotHooksTraced_fst_eq` | 快照钩子追踪执行的主结果与无追踪版本完全一致 |
| `snapshot_ignores_newly_added_listeners` | 触发循环期间在状态中新增的监听器不会被当轮快照回溯执行 |
| `snapshot_skips_removed_listeners` | 触发期间已被移除的监听器即使尚在旧快照列表内也会被 `isListenerAlive` 跳过 |
| `snapshot_cons_skips_dead` | 对失活首元监听器的归纳跳过定理 |
| `modHelper_pool_freeze_monotonic` | `ModPoolRegistry` 冻结操作具有单调持久性（一旦冻结不可解冻再注入条目） |
| `modHelper_combat_sort_order_independent` | `ModHookRegistry` 对战斗钩子按 Ordinal 字典序规范化排序去重后，与各 Mod 加载顺序无关 |
| `modHelper_run_sort_order_independent` | 局外钩子订阅注册表同样满足按 Ordinal 排序后的加载顺序无关性 |
| `mod_additive_hooks_commute` | 任意两个纯加法型 Hook 修改器满足交换律 |
| `mod_multiplicative_hooks_commute` | 任意两个纯乘法型 Hook 修改器满足交换律 |
| `mod_mixed_add_mul_noncommutative` | 显式构造反例证明加乘混合 Mod 钩子**不满足**交换律（因此需要固定阶段与确定性注册顺序） |
| `chemicalX_owner_order_and_melted` | X 从零也可增加；Chemical X 只影响持有者的牌，熔化后不生效，且在尾部 Mod 订阅者之前应用 |

### 2.3 卡牌堆守恒与费用安全 — [Sts2Proofs/CardPiles.lean](../Sts2Proofs/CardPiles.lean)

| 定理名 | 核心保证 |
|---|---|
| `upgradeProgram_preserves_card_identity` | 升级不改变牌实例 ID、模型 ID 或所有者 |
| `removeCardById_none` | 按不存在 `instanceId` 删除牌时原列表无损保留 |
| `removeCardById_some_perm` | 删除存在的卡牌时与原列表互为单元素移除置换 |
| `removeCardById_some_length` | 成功删除后列表长度精确减 1 |
| `insertIntoPileList_perm` | 插入 (`top` / `bottom`) 形成包含该新卡的准确置换 (`List.Perm`) |
| `insertIntoPileList_length` | 插入卡牌后列表长度精确加 1 |
| `moveCard_totalCount` | 战斗内五个牌堆之间移动卡牌（非移回 `deck`/`none`）总张数严格不变 |
| `moveCard_preserves_invariant` | `moveCard` 维持跨牌堆两两互斥无重复不变量 |
| `shuffleDiscardIntoDraw_totalCount` | 弃牌堆洗入抽牌堆不改变玩家战斗总牌数 |
| `shuffleDiscardIntoDraw_preserves_invariant` | 洗牌操作维持牌堆互异与无重不变量 |
| `cloneDeckForCombat_preserves_deck` | 开战克隆生成临时实例后，原始局外主牌组 `deck` 与其中卡牌列表严格不变 |
| `canPlay_implies_sufficient_resources` | 若 `canPlay` 返回 `true`，则资源检定保证能量/星辰足以支付且不发生无符号下溢 |
| `capturePayments_lastStarsSpent` | 出牌捕获值等于实际支付的星星，包括覆盖上次非零支付的本次零支付 |
| `unexhaustedCardIds_exhaust_irrelevant` | 使用任意牌筛选条件时，修改耗尽堆不会改变待耗尽的快照 |
| `trickShot_preserves_nonDiscard` | 可用箭只影响 Trick Shot 的默认弃牌结果，不覆盖消耗或移除 |
| `canonicalModel_toMutable_preserves_id` | 权威静态原型转换为战斗可变实例时保留 `ModelId` |

### 2.4 能力叠加与 Artifact — [Sts2Proofs/PowerSystem.lean](../Sts2Proofs/PowerSystem.lean)

| 定理名 | 核心保证 |
|---|---|
| `shouldRemoveDueToAmount_false_iff` | 未被移除的能力精确满足：`allowNegative` 时 `amount ≠ 0`，否则 `amount > 0` |
| `validPowerEntry_of_not_removed` | 结合 `Single`、`±999999999` 界与移除谓词证明条目有效性 |
| `filter_not_removed_preserves_valid` | 按移除谓词过滤列表保留全部条目有效性 |
| `filter_preserves_uniqueness` | 过滤保持能力集合唯一键不变量 |
| `map_filter_preserves_powerListInvariant` | 修改现有能力数值并清理零/非正条目后仍维持整个 `PowerListInvariant` |
| `append_new_power_preserves_invariant` | 插入尚未持有的合法新能力保持 `PowerListInvariant`（区分 `None` 与 `InstancedPerApplier` 键语义） |
| `artifact_blocks_visible_debuff` | 持有正数层 `Artifact` 时，首次生效的可见 Debuff 申请被完全抵消且 `Artifact` 层数减 1 |
| [`tickDownDuration_clears_skip_without_decrementing`](../Sts2Proofs/PowerSystem.lean#L185) | 已置跳过标志时仅清标志 |
| [`tickDownDuration_decrements_when_not_skipped`](../Sts2Proofs/PowerSystem.lean#L194) | 未置跳过标志时执行层数递减 |
| [`thornsBehavior_ignores_unpowered_attacks`](../Sts2Proofs/PowerSystem.lean#L203) | 无动力攻击不触发 Thorns |
| [`poisonBehavior_schedules_live_instance`](../Sts2Proofs/PowerSystem.lean#L212) | 参与者的 Poison 钩子按实例派发，不预计算单次扣血 |
| [`doomBehavior_triggers_only_on_enemy_side`](../Sts2Proofs/PowerSystem.lean#L228) | 模型 Hook 只在敌侧回合末发出处决指令 |
| `ruinedHelmet_doubles_positive_strength_once` | `RUINED_HELMET` 每场战斗仅对持有者首次收到的正 `STRENGTH_POWER` 翻倍，非正增量与已触发后均不变 |
| `slowPower_scales_powered_attack_only` | `SLOW_POWER` 仅对持有 `slowCardsPlayed` 的有动力攻击提供乘法增伤，无动力攻击与 0 次出牌均不缩放 |
| `illusionPower_blocks_hitting_while_reviving` | `ILLUSION_POWER` 复活锁启用期间阻断对其施暴命中及常规死亡结算，直至复活态清除 |
| `infestedPower_stops_combat_from_ending` | `INFESTED_POWER` 存活宿主存在时显式声明 `shouldStopCombatFromEnding` 阻止战斗提前结算胜利 |
| `plowPower_ceremonialBeast_applies_ritual_iff_dread` | `CEREMONIAL_BEAST` 打破 `PLOW_POWER` 时清理力量并切换 `BEAST_CRY_MOVE`，且仅当 `cs.isDread` 为真时施加 2 层 `RITUAL_POWER` |
| `applyPower_minionPower_sets_secondary_enemy` | 通过 `applyPower` 新安装 `MINION_POWER` 时强制设置 `ownerIsSecondaryEnemy = true`，保证首领战死后立即判定胜利 |

### 2.5 回合状态机与怪物 AI — [Sts2Proofs/TurnMachine.lean](../Sts2Proofs/TurnMachine.lean)

| 定理名 | 核心保证 |
|---|---|
| `prepareOpeningDraw_perm` / `prepareOpeningDraw_count_capped` | 起手重排保留全部牌实例，首回合的抽牌请求不超过手牌上限 |
| `openingHandRelic_other_player` | 两件起手遗物的共用行为不修改其他玩家的抽牌量 |
| `fiddle_allows_hand_draw` / `iceCream_still_resets_first_turn` / `demesne_does_not_increase_teammate_energy` | Fiddle 放行起手抽牌、Ice Cream 不跳过首回合重置、Demesne 不修改队友最大能量 |
| `spinner_channels_per_stack` | Spinner 为持有者按当前正层数请求充入 Glass |
| `checkWinCondition_none_ongoing_when_stopped` | 当全局战斗结束锁存为已结束或停机标志生效时不会维持进行中状态 |
| `pendingLoss_implies_defeat` | `PendingLossState` 激活时优先结算为失败，压倒常规胜利分支 |
| `checkWinCondition_respects_stopCombatHook` | 即使主要敌方单位全灭，只要存在监听器声明 `ShouldStopCombatFromEnding = true` 就阻断胜利判定 |
| `victory_iff_conditions` | 胜利状态充要刻画：无等待失败、敌方主单位全灭、无监听器阻断 |
| `win_loss_mutually_exclusive` | 胜利与失败严格互斥 |
| `monster_stateMachine_terminates` | 具备良序等级函数 `rank` 的无环 `MonsterStateMachine` 必然在有限步内停机于 `MoveState` |
| `orb_turn_end_passives_preserve_capacity` | 回合末球被动保持各玩家球槽容量 |
| `dispatchCurrentHpChanged_preserves_orbCapacities` / `healWithHooks_preserves_orbCapacities` / `dispatchHpLost_preserves_orbCapacities` | `AfterCurrentHpChanged`、带钩子治疗、生命损失及 `tryPreventDeath` / `applyPreventDeathEffect` 均不改变各玩家球槽容量 |
| `dislodgePlayerArrows_preserves_orbCapacities` | 主动拔箭及其回调不改变任何玩家的球槽容量 |
| `escapeCreature_preserves_orbCapacities` | 逃跑前回收箭槽并执行回调，不改变任何玩家的球槽容量 |
| `escapeCreature_not_targetable` | 已逃跑的活体不再能被活动战斗实体查询找到 |
| `runSideTurnEndLifecycle_noop_when_not_in_progress` | 停战后回合末生命周期保持原状态 |
| `lethal_burn_ends_player_side` | 单人战斗中手牌 Burn 致死即结束玩家侧，不切敌侧 |
| `darkEmbrace_ethereal_draw_after_flush` | 场景核验：Ethereal 耗尽先仅计数；清手后抽牌并清零 |
| `jossPaper_ethereal_keeps_remainder_after_flush` | 场景核验：清手后合并 Ethereal 次数，按整五次抽牌并保留余数 |
| `draw_recycle_triggers_owner_relics_once` | 场景核验：单张重洗触发持有者遗物一次，不影响队友 |
| `poison_trigger_uses_living_opponents_and_bypasses_block` | 场景核验：计入多个存活对手，按不同层数产生独立穿甲回执并减层 |
| `automation_own_draw_keeps_independent_counters` | 场景核验：两实例分别结算，队友抽牌不推进持有者的 Automation |
| `panache_two_instances_skip_and_trigger_independently` | 场景核验：未启用实例跳过本次完成出牌，另一实例触发可格挡直接伤害 |
| `snecko_oil_samples_only_eligible_hand_cards` | 场景核验：跳过 X 和负费用；只消耗费用 RNG，临时到期后恢复战斗费用 |
| `letter_opener_uses_direct_unpowered_damage` | 场景核验：技能触发可格挡直接伤害，攻击牌不触发，不新增攻击记录 |
| `noDraw_allows_hand_draw` | `NoDrawPower.ShouldDraw` 不阻止起手抽牌 |
| `ascensionVal_eval_monotone_when_asc_ge_base` | 进阶值不低于基础值时，`eval` 随等级单调不减 |
| `crackedCore_turn2_noop` | `CRACKED_CORE` 在持有者第 2 回合起不再额外充入 Lightning 球 |
| `divineRight_afterCombatRoomEntered` | `DIVINE_RIGHT` 在进入战斗房时为持有者授予 3 点星辰 |
| `songBow_afterCombatRoomEntered` | `SONG_BOW` 在进入战斗房时对持有者施加 6 层 `AIM_POWER` |
| `redSkull_noop_outside_combat` | `RED_SKULL` 在非战斗进行中（如战后治疗回血）触发 `AfterCurrentHpChanged` 恒不修改力量或标志 |
| `symbioticVirus_turn2_noop` / `exerciseMat_turn2_noop` | `SYMBIOTIC_VIRUS` 与 `EXERCISE_MAT` 在第 2 回合起的侧回合开始回调恒返回空效应列表 |
| `beltBuckle_dexterity_toggles_cleanly` / `stoneCalendar_triggers_turn7_only` | `BELT_BUCKLE` 按药水栏空满状态精确切换 `±2` 敏捷；`STONE_CALENDAR` 仅在第 7 回合末触发 52 点非牌无动力群伤 |
| `girya_afterCombatRoomEntered_applies_lifts_strength` | `GIRYA` 按持久化举铁次数在进入战斗房时为持有者施加对应力量 |
| `randomBranch_cannotRepeat_excludes_last` / `randomBranch_useOnlyOnce_excludes_seen` / `randomBranch_cooldown_excludes_recent` | `MonsterAI` 动态随机分支精确屏蔽 `cannotRepeat` 上一步、`useOnlyOnce` 历史已选节点与 `cooldown` 冷却窗口内节点 |
| `enterMonsterReviveState_avoids_revive_loop` | 刚复活尚未出招即再次被击杀时，`enterMonsterReviveState` 保留有效后续意图而不锁死于 `"REVIVE_MOVE"` 循环 |
| `spawnEncounterMonsters_sets_spawnedThisTurn_iff_same_side` | 战斗中动态生怪按 `cs.currentSide == .enemy` 设定 `spawnedThisTurn` 并透传 `shouldDisappearFromDoom` 标志 |

### 2.6 PRNG 与多人确定性 — [Sts2Proofs/Determinism.lean](../Sts2Proofs/Determinism.lean)

| 定理名 | 核心保证 |
|---|---|
| `splitmix64_deterministic` | 相同输入下 `SplitMix64` 输出比特完全相同 |
| `xoshiro_ofSeed_deterministic` | 相同 64-bit 种子导出完全一致的 `Xoshiro256**` 四字初始状态 |
| `xoshiro_nextULong_deterministic` | 相同生成器状态下 `NextULong` 单步状态与返回值唯一确定 |
| `rng_nextULong_stream_deterministic` | 相同种子导出的任意长度随机流完全一致 |
| `unstableShuffle_deterministic` | 相同列表与相同 `Rng` 下的洗牌结果严格相等 |
| `unstableShuffle_preserves_length` | `unstableShuffle` 不改变列表长度 |
| `unstableShuffle_preserves_elements` | `unstableShuffle` 严格保留多重集合元素 (`List.Perm`) |
| `actionQueue_multiplayer_deterministic` | 多人同一动作队列在同状态与同种子下执行产生完全相同的终态与历史记录 |
| `actionQueue_preserves_sync_invariants` | `ActionExecutor` 队列化处理保持序列与历史日志同步不变式 |
| `actionQueue_nil` / `actionQueue_append` | 空队列恒等性与动作批次追加同态律（函子结合律） |
| `xxh64String_matches_native_rng_streams` | 纯内核 `decide` 核证 `xxh64String` 与 `RunRngSet` (12) + `PlayerRngSet` (4) 共 16 个原生 seed-0 XXH64 偏移比特级完全一致 |
| `forEncounter_deterministic` / `nextItem_nil` / `nextItem_nonempty` | 遭遇本地 RNG 种子确定性与 `Rng.nextItem` 空表不动/非空必返回 `some` 且递增 `counter` |

### 2.7 角色机制不变量 — [Sts2Proofs/Mechanics.lean](../Sts2Proofs/Mechanics.lean)

| 定理名 | 核心保证 |
|---|---|
| `orbQueue_addCapacity_le_max` / `orbQueue_removeCapacity_le_max` | 充能球队列容量始终有界 `≤ 10` |
| `plasma_immune_to_focus` | Plasma 球无视任意正负 `Focus` 层数加成/削减 |
| `effectivePassiveVal_nonneg` | 任意充能球的实际被动数值均截断保护非负 |
| `glass_evoke_is_double_passive` / `glass_passive_nonneg` | Glass 球 `evoke` 数值严格为 `passive` 的 2 倍且被动值非负 |
| `dieForYou_ignores_unpowered` / `dieForYou_ignores_dead_osty` | `DieForYouPower` 绝不拦截非动力攻击且跳过已死 Osty |
| `isCreatureDoomed_iff` | 生物因 Doom 被处决当且仅当有正数 Doom 层且 `currentHp ≤ doomAmt` |
| `updatePlayer_findPlayer` | 更新玩家状态与查询函数互换律 |
| `forgeSovereignBlade_stopped_noop` | 战斗停止后，锻造不分配牌实例、不改牌堆、不记生成历史 |
| `loseStars_le_available` | 星辰消耗量严格不超过玩家当前持有量 |
| `retrieveArrowSlot_destroyed_none` | 已被摧毁 (`Destroyed`) 的 Fool 箭槽不可再次回收 |
| `impaledCounterAfterHit_bounded` | 有效的 Impaled 命中计数在动力命中后仍在 1–3 范围内 |
| `melodiesThisTurn_le_three` | Fool 每回合激活的不同旋律标签严格 `≤ 3` |
| `playedAnyTagThisTurn_ignores_started` | 仅开始而未完成的出牌不能触发按已完成标签查询的效果 |
| `firstStartedMelodyCount_ignores_finished` | 仅增加出牌完成记录不会改变 Lost Lute 查询的本回合首见标签数 |
| `isFirstMelodyPlayThisTurn_ignores_result_pile` | 首见判定依赖出牌身份，和该次出牌的归堆位置无关 |
| `freeCard_lateCost_ignores_discarded_card` | 不在手牌或出牌堆的实例不享受 Free Card 的 Late 能量费修饰 |
| `dreadBeforeRoomEntered_boss_clears_dominion` | 进入 Boss 房间时必定清空当前活跃的 `Dominion` 模型 |

### 2.8 地图拓扑、赔率与局外运行 — [Sts2Proofs/MapTopology.lean](../Sts2Proofs/MapTopology.lean)

| 定理名 | 核心保证 |
|---|---|
| `validPath_row_strictly_increasing` | 合法地图路径中节点行号严格单调递增 |
| `validMap_acyclic` | 符合 `StrictlyRowIncreasing` 的 `ActMap` 为严格有向无环图（不存在自环或路径环） |
| `validPath_length_bounded` / `validPath_from_zero_le_bound` | 路径节点数以最大行号加一为上界，确保爬塔路径探索必定停机 |
| `cardRarityOdds_offset_invariant` | 滚轮稀有度补偿偏移恒保持在 `[-0.05, 0.40]` 区间 |
| `cardRarityOdds_rare_resets` | 抽出稀有卡后偏移重置回 `-0.05`（不超出合法区间） |
| `cardRarityOdds_boss_always_rare` | Boss 战卡牌掉落保底稳定返回 `Rare` |
| `unknownMapPointOdds_never_rolls_negative` | 未知问号房随机采样永不落入当前赔率 `< 0` 的分支 |
| `relicGrabBag_pullFromFront_decreases_count` | 从非空稀有度池头抽取遗物时该池及总计数严格减 1 |

| 房间与商人/营火/幕抽签不变量 — [Sts2Proofs/RoomInvariants.lean](../Sts2Proofs/RoomInvariants.lean) | `merchantRemovalPrice_step`、`removeMerchantCard_used`、`removeMerchantCard_insufficientGold`、`restSiteBaseHeal_le_maxHp`、`smithRestSiteCard_keeps_ids`、`restSiteHealWithRelics_le_maxHp`、`membershipCard_and_courier_discount_stack`、`obtainRunRelicWithHp_gainMaxHp_bounds`、`juzuBracelet_blocks_monster_and_elite`、`bowlerHat_and_dragonFruit_gold_gain`、`miniatureTent_keeps_remaining_rest_options`、`girya_lift_bounded_by_three`、`swapToOrCreateAtIndex_length`、`swapToOrCreateAtIndex_places_target`、`grabBag_ofUniformList_nonempty`、`grabAndRemove_unconditional_nonempty`、`addWithoutRepeatingTags_nonempty_length`、`drawEncountersFromPool_length`、`generateActRooms_lengths`、`generateActRooms_doubleBoss_distinct` |

### 2.9 并发队列与通用关键帧时间线引擎 — [Sts2Proofs/ReplayTimeline.lean](../Sts2Proofs/ReplayTimeline.lean)

| 定理名 | 核心保证 |
|---|---|
| `actionQueueSet_enqueue_increments_id` | 每次入队严格递增全局 `nextActionId` |
| `pickBestReady_some_of_eligible` / `pickBestReady_le_eligible` / `actionQueueSet_getReadyAction_is_min_id` | `ActionQueueSet.getReadyAction` 清理Canceled队头后恒返回跨所有玩家就绪队头中的最小 `actionId` 动作 |
| `actionQueueSet_pause_blocks_only_owner` | 玩家 1 队列暂停等待选牌（`gatheringPlayerChoice`）期间不阻塞玩家 2 就绪队列的执行选择 |
| `actionQueueSet_early_resume_buffered_and_applied` | 早于 `pauseActionForPlayerChoice` 到达的 `resumeAction` 会进入 `waitingForResumption` 并在暂停时立即消费赋值并转为 `readyToResumeExecuting` |
| `replayEvents_nil` / `replayEvents_append` | 空时间线恒等律与分段事件重放的结合律 (`foldl_append`) |
| `list_take_split` | 前缀切片等价引理（用于将全量重放拆分为关键帧前缀与增量切片） |
| `buildArchive_validKeyframes` | 由 `buildArchive` 生成的任一时间线归档恒满足 `ValidKeyframes` 不变量（含精确前缀状态与 64 位 FNV-1a 校验和） |
| `keyframe_seek_exact_equivalence` | 在 `ValidKeyframes` 条件下，从最近关键帧 `seek env archive k` 恢复与增量执行严格等于从事件 `0` 全量重放 `events.take k` |
| `forkTimeline_exact_equivalence` | 在 `ValidKeyframes` 条件下，`forkTimeline env archive branchIdx altEvents` 严格等价于从事件 `0` 重放 `events.take branchIdx ++ altEvents` |
| `viewer_switch_preserves_seek_and_checksum` | `switchViewer` 切换检视玩家视角后，任意步 `seek` 状态及 64 位 FNV-1a 状态校验和完全不变 |
| `decodeChoiceResult_encodeChoiceResult` / `decodeActionPayload_encodeActionPayload` / `decodeCombatReplayEvent_encodeCombatReplayEvent` / `decodeOutOfCombatSync_encodeOutOfCombatSync` / `decodeOpaqueDelta_encodeOpaqueDelta` / `decodeTimelineEvent_encodeTimelineEvent` | 外部 JSON Trace 线协议对全部 `ChoiceResult`、`ReplayActionPayload` (11 类)、`CombatReplayEvent`、`OutOfCombatSyncEvent` (8 类)、`OpaqueStateDelta` 与 `TimelineEvent` 满足零损双向可逆 (`decode (encode x) = .ok x`) |
| `decodeArchiveBundle_rejects_bad_version` | 当输入 Trace `schemaVersion ≠ traceSchemaVersion (= 1)` 时解码必定安全拒绝 (`isOk = false`) |
| `verifyTraceChecksums_of_validKeyframes` | 任意满足 `ValidKeyframes` 的时间线归档经 `verifyTraceChecksums` 审计自身导出关键帧列表时必返回 `allMatched = true` |
| `execUsePotionResumable_rejects_automatic` | 标注 `PotionUsage.automatic` 的药水（如 `FAIRY_IN_A_BOTTLE`）不可被玩家主动使用，直接拒收且不改状态 |
| `fairyInABottle_shouldDie_false_for_owner` | `FAIRY_IN_A_BOTTLE` 钩子的 `shouldDie` 对持有者返回 `false`，激活 `afterPreventingDeath` 防死链路 |

### 2.10 静态目录、内容核证、钩子名录与历史数量定理

- [Sts2Model/Hook/Registry.lean](../Sts2Model/Hook/Registry.lean):
  `hookCatalog_before_count` (`= 16`)、`hookCatalog_after_count` (`= 68`)、`hookCatalog_modify_count` (`= 41`)、`hookCatalog_should_count` (`= 27`)、`hookCatalog_try_count` (`= 2`)、`hookCatalog_total` (`= 154`)。
- [Sts2Model/Model/History.lean](../Sts2Model/Model/History.lean):
  `combatHistoryKindCount` (`= 18`)、`runHistoryKindCount` (`= 9`)。
- [Sts2Model/Catalog/Verify.lean](../Sts2Model/Catalog/Verify.lean):
  `allRelics_count` (`= 316`)、`allRelics_nodup`、`allPowers_count` (`= 304`)、`allPowers_nodup`。
- [Sts2Model/Content/Cards/Verify.lean](../Sts2Model/Content/Cards/Verify.lean):
  分池计数（`ironcladCards_length = 90`、`silentCards_length = 91`、`defectCards_length = 91`、`necrobinderCards_length = 91`、`regentCards_length = 91`、`foolCards_length = 90`、`colorlessCards_length = 66`、`tokensCards_length = 39`、`specialCards_length = 68`）、`allCardDefs_length` (`= 717`) 与 `allCardDefs_nodup`。
- [Sts2Model/Content/Potions/Verify.lean](../Sts2Model/Content/Potions/Verify.lean) · [Potions/Hooks.lean](../Sts2Model/Content/Potions/Hooks.lean) · [Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean) · [Encounters/Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean):
  `allPotionDefs_length` (`= 68`)、`allPotionDefs_nodup`、`potionHookEntries_nodup`、`allMonsterDefs_length` (`= 47`)、`allMonsterDefs_nodup`、`allMonsterDefs_wellFormed`、`overgrowthRosterIds_length` (`= 29`)、`allOvergrowthMonsters_modeled`、`overgrowthEncounters_length` (`= 22`)、`overgrowthEncounters_nodup`、`overgrowthEncounterCounts` (`4/12/3/3`)、`allOvergrowthEncounterMonsters_modeled`。
- [Sts2Model/Content/Characters/Verify.lean](../Sts2Model/Content/Characters/Verify.lean) · [Content/Registry.lean](../Sts2Model/Content/Registry.lean) · [Content/Relics/Run.lean](../Sts2Model/Content/Relics/Run.lean):
  `allCharacterPoolData_length` (`= 6`)、`allCharacterPoolData_nodup`、`ironcladPotionPool_nativeOrder`、`silentPotionPool_nativeOrder`、`defectPotionPool_nativeOrder`、`necrobinderPotionPool_nativeOrder`、`regentPotionPool_nativeOrder`、`foolPotionPool_nativeOrder`、6 个角色的 `RewardCardRows_nodup` / `allCharacterRelicPools_valid` / `allCharacterClassPotions_valid`，以及 `powerEntries_nodup`、`relicEntries_nodup`、`runRelicEntries_nodup`、`allCharacterStarterRelics_modeled`、`allCharacterClassRelics_modeled`、`allSharedRelics_modeled`。
- [contrib/examples/ModTemplates.lean](../contrib/examples/ModTemplates.lean) / [ReplayAnalyzerExample.lean](../contrib/examples/ReplayAnalyzerExample.lean)（归档示例）:
  `modBloodthirst_unpowered_safe`、`modAegisWard_caps_at_five`、`late_vulnerable_counterfactual_witness` 等。

---

## 3. 全量静态目录与内容核证审计

`Sts2Model/Catalog/` 与 `Sts2Model/Content/` 对 `reference/sts2/`（STS2 `v0.113.1`）具体模型的收录与排除规则如下：

| 模型类别 | C# 源码目录 (`reference/sts2/`) | 具体实例数 | 精确排除项说明 | 内核证明方式 |
|---|---|---|---|---|
| **Cards** | `MegaCrit.Sts2.Core.Models.Cards/*.cs` | **717** | 无 | 分池 `isStrictlySorted` + 跨池标签划分 + 纯内核 `decide` → `allCardDefs_length` & `allCardDefs_nodup` |
| **Relics** | `MegaCrit.Sts2.Core.Models.Relics/*.cs` | **316** | `VakuuCardSelector.cs`（非 `RelicModel` 子类的辅助选择器） | 11 个 30-item 分块 + `strictlySorted_join` + 纯内核 `decide` → `allRelics_count` & `allRelics_nodup` |
| **Powers** | `MegaCrit.Sts2.Core.Models.Powers/*.cs` | **304** | `TemporaryDexterityPower.cs`、`TemporaryFocusPower.cs`、`TemporaryStrengthPower.cs`、`TemporaryThornsPower.cs`（4 个 `abstract` 基类） | 11 个 30-item 分块 + `strictlySorted_join` + 纯内核 `decide` → `allPowers_count` & `allPowers_nodup` |
| **Hooks** | `MegaCrit.Sts2.Core.Hooks/Hook.cs` | **154** | 全部 `public static` 钩子 | `Hook/Registry.lean` 中由 `rfl` / `simp` 核证（`16+68+41+27+2 = 154`） |

> **零 `native_decide` 技巧说明**：在 Lean 4 内核中直接对长度数百的列表执行 `List.Nodup` 的 `decide` 会展开为 $O(N^2)$ 次字符串对比，易触及内核归约上限。本项目采取分块排序或按唯一标签分区（`isStrictlySorted` + `strictlySorted_join` / `nodup_of_tag_partition`）与纯内核 `decide`，以线性代价证毕全局 `Nodup`。

---

## 4. 黄金回归向量库与关键语义边界（`lake test`）

早期研发阶段曾通过独立 `.NET 9` 预言机与 Lean 4 逐行差分验证全部语义边界；v0.2.0 重构已将原 **19 族 2,460 条**经原版 C# 源码预期与 12 组 SHA-256 摘要 lock 的高价值验证向量直接收编为纯 Lean 黄金语料（[Sts2Tests/Data/*.tsv](../Sts2Tests/Data/core.tsv)），配合 340 项 Lean 单元与见证测试由 `lake test` 一键本地回归：

| 回归域 | 黄金语料 | 族与向量数 | 覆盖要点 |
|---|---|---|---|
| `core` | [core.tsv](../Sts2Tests/Data/core.tsv) | **310**（`RNG_SEQ` 60 · `RNG_SHUFFLE` 65 · `RARITY_ODDS` 80 · `MOD_SORT` 45 · `QUEUE_SET` 60） | `SplitMix64` / `Xoshiro256**` bit-exact、IEEE-754 `Float32` 赔率、Ordinal 排序与并发 `ActionQueueSet` |
| `combat` | [combat.tsv](../Sts2Tests/Data/combat.tsv) | **1,049**（`DMG_PIPE` 100 · `BLK_PIPE` 60 · `CREATURE_DMG` 100 · `POWER_STACK` 80 · `CARD_COST` 80 · `TURN_LIFECYCLE` 144 · `HAND_DRAW` 71 · `ATTACK_TRACE` 39 · `ARROW_TRACE` 375） | 伤防/穿甲/Osty 溢伤、Artifact、`Hook.cs:1626` 早返回、Fool 箭槽与全回合遗物/能力反应 |
| `cards` | [cards.tsv](../Sts2Tests/Data/cards.tsv) | **833**（`TIER2_EFFECTS` 85 · `TIER2_CARD` 748） | 卡牌、全量 68 药水与怪物 `EffectM` 执行、付费归堆、Sly 弃牌嵌套续体与缺程序严格拒绝 |
| `replay` | [replay.tsv](../Sts2Tests/Data/replay.tsv) | **151**（`TIMELINE_SEEK` 60 · `TRACE_JSON` 91） | 多人协战回放、关键帧 `seek`、FNV-1a 校验和与 `schemaVersion = 1` TraceCodec 编解码 |
| `run` | [run.tsv](../Sts2Tests/Data/run.tsv) | **117**（`EXPEDITION` 117） | 普通房间、跨战永久牌与命名流、全 6 角色奖励/商店报价/遗物袋、药水满槽与遗物获得 |
| **合计** | `Sts2Tests/Data/*.tsv` | **2,460** | **外加 340 项 `Sts2Tests` 单元/见证/通关测试（含 `sample_trace_export_verify`、`PotionTests` 7 项、`CharacterTests` 6 项、`ClassRelicTests` 16 项、`SharedRelicWave1ATests` 24 项、`SharedRelicWave1BTests` 25 项、`SharedRelicWave1CTests` 18 项、`OvergrowthWave2ATests` 16 项、`OvergrowthWave2BTests` 14 项与 `OvergrowthWave2CTests` 16 项套组）** |

全量 68 药水溯源要点：`FAIRY_IN_A_BOTTLE` 标为 `PotionUsage.automatic`，通过 `afterPreventingDeath` 按精确槽位移除自身并按 `max(30% MaxHp, 1)` 治疗及触发 `AfterPotionUsed`（`force = true` 必杀绕过）；`AMBERGRIS` 通过 `EXTRA_TURN_POWER` 的 `shouldTakeExtraTurn` 与 `afterTakingExtraTurn`（递减层数）兑现额外回合；`ENTROPIC_BREW` 遍历空余药水栏按 `vanillaOutOfCombatPotionPool` 与每玩家 `nonCombatGenerationRng` 生成并遵守 `Sozu`；选牌/选牌堆/生成选一药水（`ATTACK_POTION`、`SKILL_POTION`、`POWER_POTION`、`COLORLESS_POTION`、`ASHWATER`、`DROPLET_OF_PRECOGNITION`、`GAMBLERS_BREW`、`LIQUID_MEMORIES`、`TOUCH_OF_INSANITY`）及 `DISTILLED_CHAOS` 统一经 `execUsePotionResumable` 与 `awaitChoice` 暂停恢复。

原生文件验收与战斗观测：v0.107.1 的 48 点胜局由 `sts2sim --audit-run-history` 与 `uv run python scripts/test_run_history_audit.py` 核对；schema 16 保存地图由 `sts2sim --audit-act-map` 与 `uv run python scripts/test_act_map_audit.py` 核对；[contrib/observed_combat/](../contrib/observed_combat/check_observed_survivor.py) 归档离线录制检视工具。

### 关键语义边界示例（`CARD_COST` 早返回）

`CardEnergyCost.GetWithModifiers` 与 `Hook.ModifyEnergyCostInCombat` 在 `CARD_COST` 回归中核验了原版一个极易写错的边界：
- 先叠加局地费用修饰，当结果暂时降为负数（`originalCost < 0`）时，原版 `reference/sts2/MegaCrit.Sts2.Core.Hooks/Hook.cs:1626` 直接早返回原值，**跳过所有战斗内全局 `ModifyEnergyCostInCombat` 加费钩子**；
- 最终外层再以 `max 0` 截断为非负费用（[Sts2Model/Hook/Pipeline.lean](../Sts2Model/Hook/Pipeline.lean)）。

### Underdocks Wave 3A-1

- [Monsters/Underdocks.lean](../Sts2Model/Content/Monsters/Underdocks.lean) 对应 `reference/sts2/MegaCrit.Sts2.Core.Models.Monsters/` 下的 `CorpseSlug.cs:87`、`FossilStalker.cs:45`、`GasBomb.cs:53`、`HauntedShip.cs:41`、`LivingFog.cs:61`、`PunchConstruct.cs:71`、`SewerClam.cs:29`、`SludgeSpinner.cs:38`、`Toadpole.cs:69` 和 `TwoTailedRat.cs:117`。遭遇分配的开局招式由生成器传入怪物初始状态。
- [Powers/Underdocks.lean](../Sts2Model/Content/Powers/Underdocks.lean) 对应 `RavenousPower.cs:24` 的死亡触发顺序，以及 `SmoggyPower.cs:22`、`:39`、`:47` 和 `:64` 的技能污染、入场、清除与出牌判定。
- [UnderdocksWave3A1Tests.lean](../Sts2Tests/UnderdocksWave3A1Tests.lean) 覆盖招式循环、进阶阈值、范围击杀、卡牌替换、炸弹召唤与爆炸，以及鼠群预告、召唤计数和 Trace 往返。

### Act 2 Hive：怪物与能力（Wave 3B-2）

[Act2.lean](../Sts2Model/Content/Monsters/Act2.lean) 与 [Hive.lean](../Sts2Model/Content/Powers/Hive.lean) 的行为由 [HiveWave3B2Tests.lean](../Sts2Tests/HiveWave3B2Tests.lean) 覆盖；`hiveRoster_matches_act2` 和 `allHiveMonsters_modeled` 核证 26 个 ID 与幕目录一致且全部注册。

| 原版 `MegaCrit.Sts2.Core.Models.*` | 行为与证明 |
|---|---|
| `Powers/SurroundedPower.cs:46–119`、`CrabRagePower.cs:31–40` | 卡牌、药水和死亡改变朝向；背击倍率见 `surrounded_backAttack_multiplier_matches_facing`。 |
| `Monsters/DecimillipedeSegment.cs:123–178`、`Powers/ReattachPower.cs:30–108` | 分节生命去重、死亡待机、再接合与最后一节的致命奖励；见 `setMonsterMoveImmediate_sets_move_and_preserves_orbCapacities`、`reattach_blocks_hitting_while_reviving_and_allows_otherwise`。 |
| `Powers/PersonalHivePower.cs:23–42`、`VitalSparkPower.cs:25–98` | 有动力攻击向攻击者的抽牌堆插入晕眩；棱镜的技能污染随能力增长、移除而清除。 |
| `Monsters/KnowledgeDemon.cs:137–200`、`Powers/SlothPower.cs:22–51`、`DisintegrationPower.cs:19–26` | 每名玩家独立选择；出牌上限见 `sloth_blocks_play_at_limit`，解体在回合结束晚期结算。 |
| `Monsters/ThievingHopper.cs:189–235`、`Powers/SwipePower.cs:50–78`、`FlutterPower.cs:27–56` | 四级偷牌优先序、死亡归还与逃跑丢失、振翅减伤和眩晕后的行动。 |

### Underdocks Wave 3A-2

- [怪物名录](../Sts2Model/Content/Monsters/Verify.lean) 的 `allUnderdocksMonsters_modeled` 对照 `Acts/Underdocks.cs:68–94` 的 20 个遭遇、各自的 `AllPossibleMonsters` 和召唤路径核证 22 个不同 ID。四个既有 ID 仍由 Act1 提供。本波不装配遭遇。
- [怪物](../Sts2Model/Content/Monsters/Underdocks.lean) 与 [能力](../Sts2Model/Content/Powers/Underdocks.lean) 对照 `GremlinMerc.cs:37–146`、`ThieveryPower.cs:15–29`、`SurprisePower.cs:18–45`、`HeistPower.cs:15–28`、`SneakyGremlin.cs:21–69` 和 `FatGremlin.cs:50–79`。佣兵攻击按 A8 提升，Blitz 跳过偷金。每位玩家各有偷金实例，胖地精死亡产生按玩家归属的独立返还奖励，逃跑不触发。遭遇自身的逃跑金币比例见 `GremlinMercNormal.cs:53–65`，留给遭遇装配。
- `CombatState.cs:240–253`、`Creature.cs:371–391`、`MultiplayerScalingModel.cs:32–39` 对应 [死亡召唤](../Sts2Model/Command/CreatureCmd.lean)。先后创建胖地精、潜行地精，两次以原敌方队列排除重复 HP 并消耗 Niche，按相反次序入场。缺流经 [CardExec](../Sts2Model/Combat/CardExec.lean) 拒收。返还奖励在 [Expedition](../Sts2Model/Run/Expedition.lean) 胜利结算时加入，`returnedGold_recipient` 和 `returnedGold_other` 证明归属与隔离。
- `LagavulinMatriarch.cs:49–73,131–132,172–254` 和 `AsleepPower.cs:21–56` 对应自然醒与未格挡伤害惊醒、移除镀层、眩晕后斩击及 Dread 增量。`TerrorEel.cs:35–45,65–117` 和 `ShriekPower.cs:15–33` 对应半血阈值眩晕、恐吓与活力。
- `PhantasmalGardener.cs:36–50,93–152`、`SkittishPower.cs:56–87` 对应四槽差异开局与首次卡牌伤害格挡。`SkulkingColony.cs:37–103`、`HardenedShellPower.cs:37–87` 对应双冲撞、惯性强化和双方回合开始前分别重置的 HP 损失上限。
- `SoulFysh.cs:50–74,120–218` 对应 Beckon 随机入抽牌堆、Dread 额外入手、弃牌堆生成与无实体循环。`WaterfallGiant.cs:69–99,204–325` 和 `SteamEruptionPower.cs:15–40` 对应蒸汽累积、压力炮递增、死亡时重设生命并强制换招、保存蒸汽值并在下一次行动引爆。
- [行为测试](../Sts2Tests/UnderdocksWave3A2Tests.lean) 通过出牌、伤害、敌方回合及 Trace 快照检查以上行为。

### Underdocks Wave 3A-3

- [幕选择与抽签](../Sts2Model/Content/Encounters/Underdocks.lean) 的 `selectFirstAct` 对照 `ModelDb.cs:303–345` 和 `ActModel.cs:564–591`，仅执行索引 0 的选择。单人首次发现已解锁的 Underdocks 时跳过抽样，多人或测试模式按池抽取，只有 Overgrowth 时仍消耗一次 RNG。`underdocksActSpec` 对照 `Acts/Underdocks.cs:15–48,68–112` 和 `ActModel.cs:339–395,430–456`，使用共享事件及 Epoch 门控。调用 `generateActRooms` 生成普通、精英、Boss、古神与事件队列。Boss 首见顺序为 Waterfall Giant、Soul Fysh、Lagavulin Matriarch，首局没有额外换位。
- 20 个 `EncounterSpec` 按原版顺序登记 4 个弱敌、10 个普通、3 个精英和 3 个 Boss。`underdocksEncounterRoster_exact` 双向检查全部 `AllPossibleMonsters` 与 22 个怪物 ID 的一致性。`generateUnderdocksEncounterMembers` 依据各同名遭遇的 `GenerateMonsters` 生成开场队列。特别是 `SeapunkNormal.cs:20` 先生成 Calcified Cultist，`GremlinMercNormal.cs:48` 和 `LivingFogNormal.cs:33` 不提前加入召唤物。
- `EncounterModel.cs:255–268`、`CorpseSlugsNormal.cs:19`、`CorpseSlugsWeak.cs:21`、`CorpseSlug.cs:93–110,138–148` 与 `TwoTailedRatsNormal.cs:28–43`、`TwoTailedRat.cs:117–144` 对应每组从遭遇独立流抽一次起始偏移并循环分配招式。`ToadpolesWeak.cs:15`、`Toadpole.cs:69–85` 对应前后排固定开局。`PhantasmalGardenersElite.cs:36` 对应四个具名槽位。`Expedition.startUnderdocksEncounter` 调用 `prepareSpawnEntries` 逐个从 Niche 抽取去重生命值，使用怪物的 `MinInitialHp` 与 `MaxInitialHp`，包括 `LagavulinMatriarch.cs:49` 的 Dread 加成。
- [战斗结算](../Sts2Model/Run/Expedition.lean) 与 [金币抽取](../Sts2Model/Run/Rewards.lean) 对照 `GremlinMerc.cs:136–146`、`SurprisePower.cs:24–40`、`GremlinMercNormal.cs:53–69`、`CombatRoom.cs:232`、`EncounterModel.cs:65–102`、`RewardsSet.cs:225–230` 和 `GoldReward.cs:69–73`。普通 A0 原生奖励中，胖地精逃走时从已记录的 Heist 转移判断是否带走赃款。带走时无普通金币且不消耗该次 Rewards，空手逃走抽 5–10 金，未逃走抽 10–20 金。规则由遭遇传入，未声明规则的逃跑仍拒收。其他进阶的原生随机奖励沿用既有范围限制，调用方可直接传入已确定的奖励。
- [RoomInvariants](../Sts2Proofs/RoomInvariants.lean) 中 `monsterGold_rng_consumption` 和 `monsterGold_bounds` 分别证明金币 RNG 步数与区间。[16 项端到端测试](../Sts2Tests/UnderdocksWave3A3Tests.lean) 覆盖上述分支，包括启动全部 20 个遭遇并完成首个敌方回合，以及出牌打完佣兵战斗后的奖励领取。

### Hive Wave 3B-3

- [Hive 遭遇与幕抽签](../Sts2Model/Content/Encounters/Hive.lean) 对照 `Acts/Hive.cs:17–51,71–109` 和 `ActModel.cs:339–395,430–456`。第二幕含 4 个弱敌、10 个普通、3 个精英和 3 个 Boss，普通队列单人 14 间，开头 2 间为弱敌。保留原版 Kaiser Crab 在 Infested Prisms 之前的枚举顺序，仅在证明中排序。Boss 首见顺序为 The Insatiable、Knowledge Demon、Kaiser Crab。Orobas 和 Colorful Philosophers 分别依赖 OrobasEpoch 和 Event3Epoch。
- `hiveEncounterRoster_exact` 双向核对 20 个同名遭遇的 `AllPossibleMonsters` 与 26 个已建模 ID。`BowlbugsNormal.cs:54–71` 从 Egg、Silk、Nectar 依次无放回抽两只，`BowlbugsWeak.cs:27–34` 只在 Egg 与 Nectar 间抽一次。`ChompersNormal.cs:18–29` 的第二只先尖叫。`DecimillipedeElite.cs:35–51`、`DecimillipedeSegment.cs:120–178` 使用一次遭遇随机数分配三个开场招式，进场再调整生命值。`ExoskeletonsNormal`、`ExoskeletonsWeak`、`MytesNormal`、`SlumberingBeetleNormal` 和 `KaiserCrabBoss` 按各自的 `GenerateMonsters` 分配具名槽位。`TheInsatiable.cs:58–60` 的 Dread 额外增加 20 点生命。
- [召唤生命值](../Sts2Model/Command/CreatureCmd.lean) 对照 `CreatureCmd.cs:39–45`、`CombatState.cs:240–253`、`Creature.cs:371–391`、`MultiplayerScalingModel.cs:32–44`。`Ovicopter.cs:82–96` 和 `TheObscura.cs:78–85` 在行动时召唤 Tough Egg 与 Parafright，每次从 Niche 抽取去重 HP，固定 HP 也消耗一次。`ToughEgg.cs:169–174` 孵化时直接抽区间并按人数缩放。[Determinism](../Sts2Proofs/Determinism.lean) 的 `rollSpawnHp_consumes_one` 证明成功抽样恰好推进一次。
- [五张状态牌](../Sts2Model/Content/Cards/Tokens.lean) 继承 `CardModel.cs:1806–1809` 的空 `OnPlay`。实际能力分别由 `Amnesia.cs:30–33`、`Disintegration.cs:25–28`、`MindRot.cs:25–28`、`Sloth.cs:25–28` 和 `WasteAway.cs:28–31` 的 `OnChosen` 触发。依据 `KnowledgeDemon.cs:45–61,82–92,158–200` 和 `CardSelectCmd.cs:68–95` 分配卡牌实例，按玩家选择施加能力，以选中的卡牌为来源，不加入手牌。Disintegration 三轮分别为 6、7、8，Dread 为 8、9、10，另一项依次为 Mind Rot、Sloth、Waste Away。
- `KnowledgeDemonBoss.cs` 的 `GetDominion` 对应 `KnowledgeDemonDominion.cs:26–40`。携带该 Dominion 的存活玩家首次抽牌前必须在 Sloth 和 Amnesia 中选择。[Amnesia](../Sts2Model/Content/Powers/Hive.lean) 对照 `AmnesiaPower.cs:26–49`，少抽两张，回合开始后失去一点能量，玩家侧回合结束移除。[ReplayTimeline](../Sts2Proofs/ReplayTimeline.lean) 的两条 `powerChoice_` 定理验证索引范围及拒绝跳过或按牌堆 ID 作答。
- [16 项端到端测试](../Sts2Tests/HiveWave3B3Tests.lean) 使用单人 `Expedition.startHiveEncounter` 启动全部遭遇。敌方回合的阻塞选择通过 `endTurnWithChoices` 提供，首抽前的选择通过 `answerCardChoice` 恢复。未知卡牌、无效选择、多余选择和缺失的召唤或孵化随机流均拒收。卡牌审计为 712/717，剩余五张 Quest 牌仍严格拒收。

### Glory Wave 3C-1

- `Acts/Glory.cs:69–91` 列出 18 个遭遇。逐个检查 `Models.Encounters/*.cs`，直接引用 23 个怪物 ID。`FabricatorNormal.cs:19–43` 还合并了 `Fabricator.cs:24–35` 中的两组机器人，去重后共 27 个。已有 Aeonglass、Devoted Sculptor、Turret Operator、Cubex Construct 和 Punch Construct。首批覆盖 17 个 ID，完整目录证明见 3C-2。
- [Fabricator 与四种机器人](../Sts2Model/Content/Monsters/Act3.lean) 对照 `Fabricator.cs:41–118`、`MonsterModel.cs:420–422`、`EncounterModel.cs:241–244`。敌方存活数含自身，少于 4 时等权选择召唤两只或攻击后召唤一只。每次召唤用 MonsterAi 从候选池排除上次种类后抽取，使用首个空槽。`CreatureCmd.cs:624–643`、`CombatState.cs:240–253`、`Creature.cs:371–391`、`MultiplayerScalingModel.cs:32–45` 对应死亡移除、Niche 去重抽取生命和多人缩放。
- `Guardbot.cs:40–54` 提供 15 点无动力格挡。`Noisebot.cs:44–64` 和 `CardPileCmd.cs:511` 对应每名玩家弃牌堆一张 Dazed、抽牌堆用 Shuffle 随机插入一张。`Stabbot.cs:25–53` 攻击后施加脆弱。`Zapbot.cs:25–51` 与 `HighVoltagePower.cs:18–27` 按回合参与者给自身加力量。
- `FrogKnight.cs:37–43,63–119` 的冲锋只在强化后、当前生命严格小于最大生命整数除二且尚未冲锋时触发。`LivingShield.cs:30–78` 独存时转入连续 Smash。`RampartPower.cs:18–35` 和 `PowerModel.cs:510–513` 规定多人缩放和普通玩家回合开始时只给 Turret Operator 格挡。
- `MechaKnight.cs:48–56,78–140` 的 Charge 仅开场一次，Flamethrower 往手牌加入四张 Burn。`SlimedBerserker.cs:45–95` 对应十张 Slimed、四连击、无施加者的虚弱和自身力量、Smother。`SoulNexus.cs:26–32,78–116` 固定以 Soul Burn 开场，后续三招等权且不能连用同一招。
- `TheLost.cs:21–60`、`TheForgotten.cs:20–67` 和 [Possess 能力](../Sts2Model/Content/Powers/Glory.lean) 对照 `PossessStrengthPower.cs:31–67`、`PossessSpeedPower.cs:31–67` 与 `PowerCmd.cs:129–161,233–252`。按施加者、玩家和属性记录修正后的负变化，叠加归零时先通知再移除，神器抵消时不记账。持有者确认死亡后无施加者返还。Dread 伤害取当前敏捷。
- [PowerSystem](../Sts2Proofs/PowerSystem.lean) 的 `possess_records_loss`、`possess_ignores_other_applier`、`possess_refund_backed` 证明累计量、施加者隔离和返还依据。[12 项行为测试](../Sts2Tests/GloryWave3C1Tests.lean) 覆盖进阶、出招、多人、缺流拒绝，以及 [TraceCodec](../Sts2Model/Replay/TraceCodec/Wire.lean) 往返后保留召唤记录、MonsterAi、Shuffle、Niche 和按玩家累计的属性返还量。

### Glory Wave 3C-2

- [完整目录](../Sts2Model/Content/Monsters/Verify.lean) `allGloryMonsters_modeled` 核对 27 个原版 ID 的严格顺序与覆盖，并证明去除共享的 `CUBEX_CONSTRUCT` 和 `PUNCH_CONSTRUCT` 后与 [Act3](../Sts2Model/Content/Monsters/Act3.lean) 逐项相等。遭遇装配另属 3C-3。
- `Axebot.cs:40–55,84–136`、`StockPower.cs:17–40`：本体先用 Hammer Uppercut。两次替换都在原槽创建新实例，固定生命也消耗 Niche，剩余库存为零时不再施加 Stock。Boot Up 力量按已替换次数计算。`Creature.cs:748–755`、`MultiplayerScalingModel.cs:32–46`：第三幕多人生命乘人数及普通战 1.2 / Boss 战 1.3。
- `TestSubject.cs:81–113,172–188,201–230,263–349`、`AdaptablePower.cs:24–60`：前两次死亡保留实例、阻止结算与受击；`CombatManager.cs:1506–1518` 让仍在场的怪物执行强制复活行动。第二形态按爪击次数递增连击，并由 `PainfulStabsPower.cs` 按未格挡命中生成 Wound；第三形态移除 Adaptable 和 Painful Stabs，`NemesisPower.cs` 仅在自身参与的回合结束时交替施加或移除 Intangible。[复活与替换测试](../Sts2Tests/GloryWave3C2RevivalTests.lean) 覆盖多人生命缩放、缺失 Niche 拒绝及 `TraceCodec` 往返后的 Dread 与各阶段 Doom 消失标记。
- `FlailKnight.cs:42–64`、`SpectralKnight.cs:42–68`、`MagiKnight.cs:57–112`：三骑士分别从 Ram、Hex、Power Shield 开始。`HexPower.cs` 只对 Hexed 牌提供虚无，施加者死亡后清除；`DampenPower.cs` 记录原升级等级，最后一个施加者死亡后恢复。`GlobeHead.cs:43–89`、`GalvanicPower.cs` 对应开战及新入场能力牌的 Galvanized，出牌后的无动力伤害仍受格挡。
- `ScrollOfBiting.cs:73–125`、`PaperCutsPower.cs:16–23`、`CreatureCmd.cs:955–971`：仅来自持有者、穿透格挡的动力攻击按命中降低玩家生命上限。`OwlMagistrate.cs:95–146`、`SoarPower.cs` 仅将持有者受到的动力攻击减半，Verdict 后移除。
- `Queen.cs:129–168,175–256`、`TorchHeadAmalgam.cs:32–65`：Dread 合并两次开场减益；随从死亡仅打断已预告的 Burn Bright for Me。`ChainsOfBindingPower.cs:33–98` 在抽牌后施加 Bound，手动和自动出牌共享每回合一次的限制。相关行为见 [GloryWave3C2Tests](../Sts2Tests/GloryWave3C2Tests.lean)。

### Glory Wave 3C-3

- [Glory.lean](../Sts2Model/Content/Encounters/Glory.lean) 按 `Acts/Glory.cs:16–49,69–98` 的原序列出 3 弱、9 普通、3 精英和 3 首领遭遇。`gloryEncounters_nodup`、`gloryEncounterCounts`、`allGloryEncounterMonsters_modeled`、`gloryEncounterRoster_exact`、`gloryEncounterHp_complete` 核证 ID、分组、与 27 只怪物的双向覆盖及两档生命值资料。
- `ActModel.cs:261–268,339–395,430–441`、`RunManager.cs:808–831`：单人 13 间、多人 12 间；Blitz 将前两场弱战改为一场。Reflections 受 `Event2Epoch` 限制。幕内三位古神均无解锁条件，另加本幕共享子集。先应用首领发现顺序，再抽不同的第二首领。
- `EncounterModel.cs:255–267`、`ScrollsOfBitingWeak.cs:18–31`、`ScrollsOfBitingNormal.cs:16–33`、`ScrollOfBiting.cs:93–101`：一次遭遇随机抽取轮转前三只的 Chomp、Chew、More Teeth；第四只固定 More Teeth。`QueenBoss.cs` 的成员清单以 Queen 开头，但 `GenerateMonsters` 先放 Amalgam。`FabricatorNormal.cs` 只生成本体。`AxebotsNormal.cs` 使用 `front`，`KnightsElite.cs` 依次为 `first`、`second`、`third`。
- `Aeonglass.cs:58,145–165`：Dread 的 Increasing Intensity 改为向抽牌堆随机插入 2 张 Wither，A9 起为 3 张。[14 项回归](../Sts2Tests/GloryWave3C3Tests.lean) 包含全部 18 场的首次敌方行动、随机流、首领发现与双首领、末幕奖励拒收及非法入口。

### Wave 4A：标准单人古神访问

- `AncientEventModel.cs:165–185,259–276,299–357`、`Neow.cs:219–293`：Neow 先清零再治疗；正面选项排除冲突的诅咒和互斥对子。`Kaleidoscope.cs:24–31`、`ScrollBoxes.cs:50–61`、`MassiveScroll.cs:19–22` 对应角色池解锁、基础牌池下界 `scrollBoxes_basePools_sufficient` 和多人限制。`ancient_reset_missing_hp` 与 `ancient_entry_hp_bounds` 位于 [RoomInvariants](../Sts2Proofs/RoomInvariants.lean)。
- `RunManager.cs:808–817`、`ModelDb.cs:192`、`Darv.cs:151–202`：共享古神仅在首幕后，选项受当前幕限制。`Orobas.cs:86–120,214–235`、`TouchOfOrobas.cs:119–122`、`ArchaicTooth.cs:29–50,148–151` 对应第三槽是否锁定。`Tezcatara.cs:55–108,202–210`、`Tanx.cs:30–45,138–146`、`Vakuu.cs:41–95,245–248` 对应原版池位与牌组条件。见 [Ancients](../Sts2Model/Content/Encounters/Ancients.lean) 的 `ancientSpecsForAct_exact` 和 `ancientPickups_registered`。
- `TriBoomerang.cs:23–28`：领取时传入永久牌选择。`NutritiousOyster.AfterObtained`、`BoomingConch.ModifyHandDraw/AfterSideTurnStart`、`Ectoplasm.ModifyGoldGained/ModifyMaxEnergy`、`SpikedGauntlets.ModifyMaxEnergy/TryModifyEnergyCostInCombat` 对应生命上限、精英首回合、战斗内外金币禁令与能力牌费用。[13 项回归](../Sts2Tests/AncientWave4ATests.lean)覆盖 6 位新增古神的 13 件可领取遗物与错误路径。

### Wave 7：标准单人古神原生选项抽签

- `EventModel.cs:241`、`AncientEventModel.cs:281–315`：[`enterNativeAncient`](../Sts2Model/Content/Encounters/Ancients.lean) 以 `runSeed + xxh64String id` 建立独立流。`Pael.cs:172–193` 的第二池按整池加倍再追加 Growth；`Tezcatara.cs:57–109,202–210`、`Vakuu.cs:43–98,245–248` 按三池原序各抽一项。
- `Neow.cs:68–110,219–293` 先抽诅咒再掷互斥硬币，洗牌取前二；`Tanx.cs:138–146`、`Nonupeipe.cs:144–154` 按可附魔数扩池后洗牌取前三。[Determinism.lean](../Sts2Proofs/Determinism.lean) 的 `nextItem_mem`、`takeRandom_distinct_eligible` 分别证明抽取归属和洗牌截取的数量、唯一性与归属。
- `Darv.cs:151–203`、`DustyTome.cs:51–56` 每个合格单元素组消耗一次抽取，洗牌后才决定是否展示书；`Orobas.cs:214–237` 先抽其他解锁角色，再比较 `0.3333333f`，仅显示 Sea Glass 时传递角色。见 [11 项固定种子回归](../Sts2Tests/AncientWave7Tests.lean)。

### Wave 4B-1：已解析的事件与古神遗物

- `BathRobes.cs:46`、`BigMushroom.cs:24,36`、`ChosenCheese.cs:16`、`FakeMango.cs:19`、`RoyalPoison.cs:18`：首次首领前治疗、拾取加生命与首手减抽、战后加生命、无动力穿甲自伤。
- `BoneTea.cs:50`、`EmberTea.cs:57`、`SwordOfJade.cs:21`、`TormentousCollar.cs:24`、`FakeHappyFlower.cs:83`、`FakeVenerableTeaSet.cs:43,53`：一次首手升级、五场力量与常驻力量、精英首回合虚弱、跨战斗五回合及营火蓄能。
- `DaughterOfTheWind.cs:18`、`LostWisp.cs:19`、`MrStruggles.cs:15`、`ThrowingAxe.cs:27–65`、`IronClub.cs:83`：按出牌类型触发、按个人回合数伤害、首次双打与跨场每四次出牌抽牌。
- `Crossbow.cs:17`、`CardFactory.cs:120–130`：每个己方回合用 CombatCardGeneration 从角色攻击池生成本回合免费牌。`VelvetChoker.cs:43–71` 按本回合开始出牌次数限制，`SneckoEye.cs:25–49` 仅战斗中拾取才即时施加混乱，`SignetRing.cs:15` 走标准金币管线。见 [16 项回归](../Sts2Tests/EventRelicWave4B1Tests.lean) 和 `eventAncientPickups_modeled`。

### Wave 4B-2：永久牌选择与拾取结算

- `ListExtensions.cs:22–31,45–59`、`CardModel.cs:2473–2525`：按已建模的比较字段排序，再从父流派生子流洗牌。`SandCastle.cs:22–30`、`FragrantMushroom.cs:29–39`、`WarHammer.cs:19–33` 分别取 6、2、4 张，最后一项仅在精英胜利时执行。[RoomInvariants](../Sts2Proofs/RoomInvariants.lean) 的 `stableUpgradeTargets_size_and_stream` 与 `stableUpgradeTargets_subset` 证明数量、父流和候选归属。
- `CardSelectCmd.cs:365–380,573–611`、`CardModel.cs:818,866–876`：升级候选受等级上限约束，移除排除 Eternal。`selectDeckInstances_exact` 证明固定选择配额与合法性。`Pomander.cs:19`、`YummyCookie.cs:76` 选 1/4 张升级；`NeowsTalisman.cs:18–28` 只尝试最后一张基础 Strike 和 Defend，不向前补选。
- `PreciseScissors.cs:20`、`EmptyCage.cs:20`、`PrecariousShears.cs:26–30`、`BiiigHug.cs:26–40` 移除 1/2/2/4 张；剪刀惩罚在移除之后，蘑菇扣血在升级之前。`CreatureCmd.cs:285` 的伤害管线保留 Tungsten Rod 与 Fairy in a Bottle；`StoneHumidifier.cs:18–24` 在休息治疗后增加生命上限。
- `FakeLeesWaffle.cs:19–22` 按最大生命的 10% 治疗。Bath Towel、Fake Anchor、Fake Blood Vial、Fake Orichalcum、Fake Snecko Eye、Fake Strike Dummy 通过领取接入原有战斗钩子。[16 项回归](../Sts2Tests/EventRelicWave4B2Tests.lean)。

### Wave 4B-3：固定加牌、诅咒与复制

- `CardPileCmd.cs:396–409,489–509,539–543,1269–1287`、`Hook.cs:206–218`：新牌先修正再入堆，按监听顺序通知。`DollysMirror.cs:20–27` 未传复制来源；`BingBong.cs:12–21` 只复制无来源的加入。副本仍触发 `DarkstonePeriapt.cs:16–25`、`LuckyFysh.cs:18–25`、`BookOfFiveRings.cs:71–88`。[RoomInvariants](../Sts2Proofs/RoomInvariants.lean) 的 `freshDeckId_bounds` 与 `deckGainMaxHp_preserves_deficit` 证明永久 ID 下界和最大生命封顶时的缺血量守恒。
- `NeowsTorment.cs:19–23`、`PaelsHorn.cs:17–26`、`JewelryBox.cs:19–23`、`Storybook.cs:17–21`、`TanxsWhistle.cs:17–21` 分别加入 Neow’s Fury、两张 Relax、Apotheosis、Brightest Flame 和 Whistle。`LoomingFruit.cs:45` 复用增加 31 最大生命的拾取。`relicDeckGrants_modeled` 核证赠牌均有出牌定义。
- `CursedPearl.cs:19–23` 先加 Greed 再获 333 金；`BloodSoakedRose.cs:31–43` 加 Enthralled 并提高能量上限；`PreservedFog.cs:20–27` 先移除三张再加 Folly。`SereTalon.cs:31–40` 先损失 9 最大生命再加三张 Wish；`CreatureCmd.cs:955–971`、`Creature.cs:493–500` 先结算溢出伤害，再设置上限。
- `HandDrill.cs:21`、`Thumbscrew.cs:11`、`ForgottenSoul.cs:18`、`ObsidianVice.cs:21` 的已有战斗行为接入事件拾取。[16 项回归](../Sts2Tests/EventRelicWave4B3Tests.lean)。

### Wave 4B-4：药水抽样、混合奖励与战斗计数

- `PotionFactory.cs:45–53,77–96`、`PotionCmd.cs:28–49`、`Player.cs:635–660`：批量抽药在本批中不放回，先生成后入槽。`AlchemicalCoffer.cs:20–30` 指定新增槽，`PhialHolster.cs:26–33` 找首个空槽。`DelicateFrond.cs:12–22` 逐瓶重抽、失败即停，`Sozu.cs:17–30` 阻止获得并加 1 最大能量。`rollDistinctPotions_length`、`rollDistinctPotions_subset`、`rollDistinctPotions_nodup` 证明数量、归属和 ID 唯一性。
- `LostCoffer.cs:16–24`、`DreamCatcher.cs:16–25`、`CardFactory.cs:245–265`、`CardRarityOdds.cs:136–151`：前者用基础概率，后者读写遭遇偏移。`RewardsSet.cs:126–146` 先生成，后按 `RewardsSetIndex` 排列。
- `SmallCapsule.cs:13–20`、`BlackStar.cs:13–26`、`LavaRock.cs:38–64`、`WongosMysteryTicket.cs:72–110` 通过 `RelicFactory.cs:29–32,53–57` 从前端取出遗物。`SwordOfStone.cs:40–51` 第五次精英胜利时按 `RelicCmd.cs:74–82` 原位替换；`victoryReplacements_modeled` 核证替换目标。[12 项跨房间回归](../Sts2Tests/EventRelicWave4B4Tests.lean)。
- `PaelsTears.cs:34–60`、`SealOfGold.cs:17–32`、`PollinousCore.cs:59–71,88–121` 和 `TheBoot.cs:26–48`：剩余能量、金币换能量、跨战斗抽牌计数、动力伤害下限。[4 项战斗回归](../Sts2Tests/EventRelicWave4B4CombatTests.lean)。

### Wave 4B-5 遗物选牌、永久变牌与拾取钩子

- `ArcaneScroll.cs:19–28` 直接加一张稀有牌，`HeftyTablet.cs:22–45` 从三张不同的稀有牌中选一或跳过，两者均不掷升级骰。后者即使跳过也追加 Injury。按 `CardPileCmd.cs:476–544` 和 `BingBong.cs:12–21`，整批入牌后才依次通知，复制牌排在诅咒之后。`LeadPaperweight.cs:18–35` 用基础概率生成两张无色牌，保留遭遇稀有度偏移。
- `GlassEye.cs:15–32` 生成五组各三张牌的独立奖励，依次两组普通、两组罕见、一组稀有，只在组内去重。`CardFactory.cs:90–109,215–265`、`CardCreationOptions.cs:124–126,162–165`、`CardReward.cs:118–119,153–166` 和 `DingyRug.cs:14–29` 区分直接选牌与带 IsCardReward 标记的奖励。`sampleDistinctCards_consumption` 和 `sampleDistinctCards_subset_nodup` 核证均匀抽样的消耗、归属及唯一性。
- `NewLeaf.cs:20–28`、`Astrolabe.cs:19–29` 逐张变换一张或三张牌，后者先升级替换牌。`CardSelectCmd.cs:419–440` 与 `CardModel.cs:758–774` 限定可选目标，`chosenTransform_eligible` 核证选择结果。`LeafyPoultice.cs:18–36` 按 `CreatureCmd.cs:955–971` 先减 12 最大生命，再取首张基础打击与防御。`PandorasBox.cs:18–30` 取全部可移除的基础打击和防御。
- `PlayerRngSet.cs:19–34` 将 Transformations 与 Rewards 分流。`CardFactory.cs:171–212` 按原牌所属池生成，排除自身，特殊来源转无色池，诅咒和状态池沿用 `CurseCardPool.cs` 与 `StatusCardPool.cs` 顺序。`CardCmd.cs:330–358,378–461` 按请求顺序生成并移除，按移除时的下标排序追加，记录变换并触发入牌钩子。
- `MightyWings.cs:19–35` 对持有者或其 Osty 的单次动力攻击检查含格挡的总伤害，达到 30 时给持有者施加无来源的 2 力量。`DivineDestiny.cs:16–24` 首回合获得 7 星。`Storyteller.cs:22–46` 入战斗房获得 12 Aim，持有者参与的回合结束前再加 3。
- `RelicCmd.cs:35–46`、`Circlet.cs:5–10`、`DeprecatedRelic.cs:8–13` 规定可叠加拾取保留两份遗物袋中的条目，`stackableRelics_exact` 核证名单。`FakeMerchantsRug.cs` 和 `WongoCustomerAppreciationBadge.cs` 只覆盖事件稀有度，继承空钩子。来源见 `FakeMerchant.cs:161` 与 `WelcomeToWongos.cs:134`，本波仅处理已确定的拾取。[15 项回归](../Sts2Tests/EventRelicWave4B5Tests.lean)。

### Wave 4B-6：附魔定变、营火新选项、自由飞行与战斗新增怪物钩子

- `ElectricShrymp.cs:19–28`、`Imbued.cs:11–26`、`TurnLoop.lean` (`prepareOpeningDraw`)：为技能牌附加 `IMBUED`，开场置于抽牌堆底（优先于 Innate），首回合 `AfterAutoPrePlay` 自动打出。`NutritiousSoup.cs:21–36`、`TezcatarasEmber.cs:19–30`、`Model/Card.lean`：只附魔基础打击牌，将其永久置零费并加 `Eternal`（不可移除），动力攻击额外 `+3` 伤。
- `Claws.cs:22–64`、`ArchaicTooth.cs:26–54,148–176`、`Run/Acquisition.lean`：无 RNG 整批替换最多 6 张非任务牌为 `MAUL`（保留兼容附魔、丢弃如 `GOOPY`/`IMBUED` 等不兼容附魔）；先祖之齿按角色签名牌无 RNG 原位跃迁为 `BREAK`/`SUPPRESS`/`PROTECTOR`/`METEOR_SHOWER`/`QUADCAST`/`DIVINE_SHOT`（保留升级与附魔）。
- `PaelsGrowth.cs:22–39`、`Clone.cs`、`MeatCleaver.cs`、`PumpkinCandle.cs:52–91`、`Entities.RestSite/{Clone,Cook,Kindle}RestSiteOption.cs`、`Run/Rooms.lean`：新增 `clone`（复制全牌组 `CLONE` 牌）、`cook`（移除门槛 `≥ 2` 张可移除牌并 `+5` 生命上限）与 `kindle`（重置/累加 `PUMPKIN_CANDLE` 计数 5，每战结束减 1 至 0 停用 `+1` 最大能量）。
- `FishingRod.cs:42–60`、`MawBank.cs:43–69`、`WingedBoots.cs:47–93`、`TouchOfOrobas.cs:29–55,158–165`：`FISHING_ROD` 仅统计 `.monster` 胜场每 3 场用 `NonCombatGeneration` 随机升级；`MAW_BANK` 仅主房入场 `+12` 金币（子房不触发）并在正金币商店消费后永久失效；`WINGED_BOOTS` 单人限定邻行跨边飞行最多 3 次；`TOUCH_OF_OROBAS` 替换 6 角色起始遗物并回退 `CIRCLET`，同步清理个人与共享遗物袋。
- `CallingBell.cs:27–64`：`CALLING_BELL` 先加 `CURSE_OF_THE_BELL`（触发 `DarkstonePeriapt`）再无 RNG 依次开出普通/罕见/稀有遗物。`ScrollBoxes.cs:32–105`、`CardCreationOptions.cs:124–126,162–165`、`DingyRug.cs:13–29`：直接生成卡包不带 `IsCardReward`，地毯不加入无色牌。两包各抽两张普通和一张罕见，跨包去重；仅 Defect 每包先掷 1% 的三张 `CLAW`，命中时不占用普通抽样的 ID。选定的卡包逐张入牌，不写 `relicCardHistory`。
- `PhilosophersStone.cs:32–61`、`CreatureCmd.lean` (`dispatchCreatureAddedToCombat`)、`BrilliantScarf.cs:50–144`、`MusicBox.cs:51–102`、`JeweledMask.cs:17–37`、`TeaOfDiscourtesy.cs:56–64`：补全动态入场怪物监听与 `+1` 力量、`BrilliantScarf` 手动第 6 张牌同时免能量与星辰消耗、`MusicBox` 每回合首次攻击结后克隆虚无、`JeweledMask` 首回合抽非 Innate 能力置零费并在满手进弃牌、`TeaOfDiscourtesy` 首战洗入 2 张 `DAZED`。[RoomInvariants.lean](../Sts2Proofs/RoomInvariants.lean) 新增 `deckEnchantment_fromModelId_roundtrip`、`tezcatarasEmber_sets_zero_cost_and_eternal`、`wingedBoots_exhausted_no_freeTravel`、`cookRestSite_requires_two_removable`，[TurnMachine.lean](../Sts2Proofs/TurnMachine.lean) 更新 `dispatchConfirmedDeath_preserves_orbCapacities`。见 [局外 12 项回归](../Sts2Tests/EventRelicWave4B6Tests.lean) 与 [战斗 6 项回归](../Sts2Tests/EventRelicWave4B6CombatTests.lean)。

### Wave 4B-7：跨角色卡池、古神奖励与玩家回合选牌

- `Orobas.cs:213–235`、`SeaGlass.cs:66–85` 和 `CardSelectCmd.cs:137–184`：事件提供已抽出的角色，普通、罕见、稀有各抽五张，逐组执行修饰，按选择顺序逐张入牌。`PrismaticGem.cs:19–48`、`UnlockState.cs:57–85,115`：最大能量加一，只有可扩池的卡牌奖励才并入已解锁角色池。
- `Kaleidoscope.cs:22–49`、`ListExtensions.cs:22–60`、`CardFactory.cs:90–109,215–265` 和 `CardReward.cs:137–166`：两次按池 ID 排序后洗牌，各取三个其他角色，每张独立掷稀有度及升级，结算单张修饰后再生成下一张。`rollMixedClassRewards_shape` 与 `rollMixedClassRewards_nonCombat` 分别证明奖励分组和父流消耗。
- `Darv.cs:157–165`、`DustyTome.cs:SetupForPlayer/AfterObtained`：展示时消耗一次 Rewards，排除跃迁牌，领取才升级入牌。`PaelsWing.cs:TryModifyCardRewardAlternatives/OnSacrifice` 与 `RelicFactory.cs:29–32,76–97`：每两次献祭直接抽取一件遗物，关联奖励同时关闭。
- `DistinguishedCape.cs:30–58` 按 ID 排序无放回抽两张允许生成的诅咒，再给三张 Apparition。`NeowsSacrifice.cs:29–34`、`PotionCmd.cs:29–55`：药水失败不取消诅咒。`Guilty.cs:40–56` 继承 `CardModel.cs:1806–1809` 空出牌逻辑，仅永久实例在第五战后移除。见 `tickDeckCard_expires_iff`、`tickDeckCard_preserves_identity` 及 [8 项回归](../Sts2Tests/EventRelicWave4B7Tests.lean)。
- `PaelsFlesh.cs:37–48` 从第三回合起加一最大能量。`ToastyMittens.cs:31–42`、`ChoicesParadox.cs:27–49`、`Hook.cs:933–956`、`CombatManager.cs:899–945`：每回合消耗手牌后加力量，首回合从五张不同的 Retain 牌中选一。`mandatoryExhaust_accepts_live` 核证强制选择仍须为有效候选，见 [5 项战斗回归](../Sts2Tests/EventRelicWave4B7CombatTests.lean)。

### Wave 4B-8 重抽、蜡制遗物、未知房间任务和战后返牌

- `Driftwood.cs:14–25` 允许各组 CardReward 独立重抽一次。`CardReward.cs:115–119,153–170,328–338` 先记录未选牌再按原始数量与来源生成。`RewardsSet.cs` 的标准掉落带 IsFromCombat，`PrayerWheel.cs:24`、`WhiteStar.cs:24` 和 `TheHunt.cs` 的追加奖励不带此标记。`CombatRoom.cs:260–270` 在重抽前触发计数。`LastingCandy.cs:100–158` 追加能力牌用 Other 的基础概率，不改遭遇偏移。
- `LargeCapsule.cs:23–54` 从个人袋前端逐次抽取并立即获得两件遗物，再分别加入职业打击和防御。`RelicFactory.cs:29–32,53–57` 同步共享袋，空袋使用 Circlet。`RelicCmd.cs:35–56` 调用 AfterObtained。93 件已有战斗行为的掉落遗物继承空拾取和移除，现可直接获得。`allRewardRelics_obtainable` 核证共享及各职业池所有普通、罕见、稀有掉落的稀有度与局外登记。三种 Egg 按 `CardFactory.cs:105–109` 在初次生成和重抽时均处理牌组。
- `NeowsBones.cs:32–58` 从 `Neow.cs:51–110` 原顺序中过滤本身和不满足条件的选项，用 NonCombatGeneration 洗牌。两件必须领取，嵌套奖励独立结算，返回父奖励后才抽诅咒。`ToyBox.cs:87–116` 生成五件可跳过的蜡制奖励，每三战依领取顺序熔化首个存活蜡制品，第十五战停止。`RelicCmd.cs:85–93`、`Player.cs:509–530` 保留槽位。`meltFirstWax_first_live`、`meltFirstWax_inventory` 核证熔化顺序、槽位和数量。[奖励与回放回归](../Sts2Tests/EventRelicWave4B8Tests.lean)。
- `DowsingRod.cs:19–22` 加入不可打出的任务牌。`Dowsing.cs:50–83` 仅在顶层未知点计数，第四次进入前排除普通战和精英战，完成后按 `PlayerCmd.cs:298–301` 与 `CardCmd.cs:342–345,378–459` 记录任务并变为 Abundance。保留 Juzu 排除证明，回放保留独立访问计数。[任务回归](../Sts2Tests/EventRelicWave4B8QuestTests.lean)。
- `PaelsTooth.cs:81–114`、`CardSelectCmd.cs:573–611` 从可移除且可升级的牌中寄存至多五张，按 ID 稳定排序。持有者存活时战后消耗 Rewards 随机流返还一张升级牌。`SerializableCard.cs:73–88` 和 `SerializableEnchantment.cs:40–55` 判等忽略保存属性，删除首个相等快照。`removeStoredCard_consumes_one` 核证单张消耗与显示计数。[寄存回归](../Sts2Tests/EventRelicWave4B8ToothTests.lean)。

### Wave 4B-9 黄金路径、战斗标记与多人选牌

- `Models.Relics/GoldenCompass.cs:30–56`、`Map/GoldenPathActMap.cs:8–72`。在领取幕替换地图，单人 16 个内部节点，多人移除第三个节点。事件集合覆盖原问号房间限制。见 `linearActMap`、`RunNavigationState.unknownExclusions` 及 `Sts2Proofs.linearActMap_step`、`eventOnlyAct_roll`。
- `Models.Relics/FurCoat.cs:52–178`、`Map/ActMap.cs:82–95`、`Random/Rng.cs` 的玩家与模型构造器。按列、行遍历普通和精英战，使用局部种子洗牌，排除其他玩家的标记，保留有效存档坐标。开场记录受影响的玩家和楼层，只处理可攻击敌人。战中入场的所有敌人都设为 1 HP。见 `Commands/CreatureCmd.cs:907–923`、`Sts2Proofs.setHpToOne_preserves_orbCapacities`。
- `Models.Relics/MassiveScroll.cs:18–46`、`Factories/CardFactory.cs:93–109`。已解析的多人拾取通过 `Expedition.offerMultiplayerRelic` 使用接收者的 Rewards 流，从职业和无色池中按原顺序筛选多人专用牌。选择或跳过后仅登记未选牌。延续单人 Expedition 的入口约束。
- [8 项行为测试](../Sts2Tests/EventRelicWave4B9Tests.lean) 覆盖实际路线、换幕、重载、双玩家标记隔离、开战与召唤差异、确定性选牌和拒绝路径。Nonupeipe 旧负例迁至非法附加选牌，另测真实领取。

### Wave 4B-10 领主阳伞与商店购买

- `Models.Relics/LordsParasol.cs:26–146`、`Entities.Merchant/MerchantInventory.cs:127–158`。Expedition 以库存装配完成为自动购买起点。按职业牌、无色牌、遗物、药水的顺序各访问原始槽位一次。自动购买触发的选牌和嵌套奖励会阻止离店，结算后从下一槽位继续。商店普通购买与自动购买共享扣款、入牌组和补货逻辑。
- `MerchantEntry.cs:89–119`、`MerchantPotionEntry.cs:72–89`、`MerchantCardRemovalEntry.cs:46–82`、`MawBank.cs:52–69`。零花费保留存钱罐，药水满槽或禁用时保留对应商品，最后强制手动确认可移除实例并增加跨店次数。见 `Sts2Proofs.freeRemoval_consumes_one`、`freeCardPurchase_preserves_gold`。
- `Models.Relics/{BizarreLamp,Bread,Brimstone,BurningSticks,ChemicalX,MysticLighter,NinjaScroll,RingingTriangle,RunicCapacitor,ScreamingFlagon,TheAbacus,UndyingSigil,VitruvianMinion}.cs` 继承空拾取。补登记局外入口，启用 Lava Lamp、Wing Charm、Punch Dagger、Gnarled Hammer、Kifuda 的后续标准房间与奖励。见 `Sts2Model.Content.allShopRelics_obtainable` 和 [8 项回归](../Sts2Tests/EventRelicWave4B10Tests.lean)。

### Wave 4B-11：回合自动出牌、宠物与 316/316 遗物全覆盖收官

- `Models.Relics/HistoryCourse.cs:13–28`、`CardModel.cs` (`CreateDupe`)、`Command/CardCmd.lean` (`allocCombatCardDupe`)、`Combat/CardExec.lean`：第 2 回合起在 `AfterAutoPrePlay` 自动打出上一玩家回合最后一张非 `IsDupe` 攻击牌的副本（去 `Exhaust`、无 `deckVersionId`、结后归 `.none` 消散）。[RoomInvariants](../Sts2Proofs/RoomInvariants.lean) 的 `allocCombatCardDupe_marks_dupe_strips_exhaust_and_vanishes` 证明副本属性与消散去向。
- `Models.Relics/PaelsEye.cs:17–158`、`Combat/TurnLoop.lean` (`beforeSideTurnEndEarlyExhaustHand` / `shouldTakeExtraTurnEarly` / `onlyParticipants`)、`Combat/CardExec.lean` (`execEnemyTurnResumable`)：每场战斗至多触发一次；若本回合未手动出牌（首回合持有 `WHISPERING_EARRING` 时抑制）且未缺席上一己方回合，则提前消耗手牌并立即执行同轮次额外玩家回合。
- `Models.Relics/WhisperingEarring.cs:20–108`、`Models.Relics/VakuuCardSelector.cs`、`Combat/CardExec.lean` (`afterAutoPrePlayLate` / `autoPlayWhisperingEarring` / `vakuuAutoSelect`)：常驻 `+1` 最大能量；首回合在晚阶段自动出牌至多 13 张，先扣资源再免重复截获 X 费，单体攻击锁最左可受击敌人、友军用 `CombatTargets` 流、选牌由 `VakuuCardSelector` 自动取前 `maximum` 项无阻塞结算。
- `Models.Relics/{Byrdpip,Byrdine}.cs`、`Entities.RestSite/EvolveRestSiteOption.cs`、`Powers/GodByrdPower.cs`、`Run/{Rooms,Acquisition,Expedition}.lean`：`BYRDPIP` 拾取无 RNG 将全部 `BYRDONIS_EGG` 变为 `BYRD_SWOOP`，开战召唤不可受击 `9999/9999` 宠物，累计打出 6 次 `BYRD_SWOOP` 后解锁营火 `.evolve`（由 `RunRelicBehavior.restSiteEvolveTarget` 数据驱动，引擎层零硬编码内容 ID）原位进化为 `BYRDINE` 并保留升级变为 `GOD_BYRD`；`GOD_BYRD_POWER` 在下一玩家回合开始对全体可受击敌人造成无动力伤害并自清。
- `Models.Relics/Wuppy.cs:19–165`、`Entities.RestSite/RestoreRestSiteOption.cs`、`Powers/WuppysLoyaltyPower.cs:10–66`、`Command/CreatureCmd.lean`：`WUPPY` 按 `wuppyMaxHp`（标准 `60` / 受伤 `30`）初始化并跨战同步血量计数器；存活时在格挡前代承主人受到的动力攻击，致命溢出转回主人格挡/生命，阵亡后留场不可受击并保留 `WUPPYS_LOYALTY_POWER`；多件 `WUPPY` 在营火去重展示单个 `.restore` 并各自恢复至自身 `wuppyMaxHp`。[DamagePipeline](../Sts2Proofs/DamagePipeline.lean) 的 `damagePreBlockStage_overkill_conservation` 与 [RoomInvariants](../Sts2Proofs/RoomInvariants.lean) 的 `restoreRestSiteRelic_restores_all_and_preserves_inventory` 证明代伤溢出守恒与营火全量恢复保序。
- `Models.Relics/PaelsLegion.cs:20–229`、`Hook/Behavior.lean` (`modifyBlockMultiplicative` 传入 `Option CardPlay`)：召唤不可受击 `PAELS_LEGION` 宠物，对单次 `CardPlay` 内全部牌面格挡（含 `ADROIT` 附魔后续格挡）翻倍并进入 2 回合冷却（`2 → 1 → 就绪`）；[Ancients.lean](../Sts2Model/Content/Encounters/Ancients.lean) 将 `PAEL` 与 `VAKUU` 补齐至 `10/10`（单人古神累计 **`101/101`**）。
- [Content/Relics/Run.lean](../Sts2Model/Content/Relics/Run.lean) 以结构递归归并排序在纯内核中证明 `runRelicEntries_count`（`316`）、`allCatalogRelics_perm` 与 `allCatalogRelics_modeled`（全量 **316/316 = 100%** 遗物目录 1:1 完备，零 `native_decide`）；[PaelFixture](../Sts2Tests/Fixtures/PaelFixture.lean) 未支持负例迁至非法附加选牌且保留 `Sts2Tests/Data/run.tsv` 原貌。见 [10 项端到端回归](../Sts2Tests/EventRelicWave4B11Tests.lean)。

### Wave 5A：通用 `EventSpec` 引擎、最后 3 张任务牌（717/717 = 100%）与 4 个任务事件

- `Models/EventModel.cs:241,561–601`、`Models/ActModel.cs:463–469`、`Runs/RoomSet.cs:98–125`、`Rooms/CombatRoom.cs:27,53`、`Rewards/RewardsSet.cs:97–100,146`、`Rewards/SpecialCardReward.cs:36`：在核心层（零 `Content` 导入）新增 `EventSpec` / `EventOptionSpec` / `EventEffect` / `EventCombatLaunch`（[Hook/RunBehavior.lean](../Sts2Model/Hook/RunBehavior.lean)）、`ActRoomSet.{eventRng,modifyNextEvent,isForcedEventForAct,pullNextEvent}`（[Run/Rooms.lean](../Sts2Model/Run/Rooms.lean)）、`ExpeditionAction.{enterEvent,chooseEventOption,restHatch,openTreasureChest}`、`Expedition.enterNextActEvent` 与 `ExpeditionEncounter.extraRewards`（`RewardsSetIndex = 4` 排序合并至原生与已解析奖励分支，[Run/Expedition.lean](../Sts2Model/Run/Expedition.lean)）。
- `Models.Cards/ByrdonisEgg.cs:9–33`、`Entities.RestSite/HatchRestSiteOption.cs:16–53`、`Entities.Players/Player.cs:243–250`、`Models.Events/ByrdonisNest.cs:15–51`：`BYRDONIS_EGG` 标记 `restSiteHatchRelic := some BYRDPIP` 与空 `OnPlay`，在营火去重展示单个 `.hatch` 选项并在执行时获得 `BYRDPIP`（零 RNG 将全部 `BYRDONIS_EGG` 变为 `BYRD_SWOOP`）；`BYRDONIS_NEST` 受 `HasEventPet` 门控，提供 `EAT`（`+7` MaxHP）与 `TAKE`（加 `BYRDONIS_EGG`）。
- `Models.Cards/LanternKey.cs:8–38`、`Models.Monsters/{MysteriousKnight,FlailKnight}.cs`、`Models.Events/{TheLanternKey,WarHistorianRepy}.cs`：`LANTERN_KEY` 标记 `forcedEventQuest := some ⟨2, WAR_HISTORIAN_REPY⟩`，仅在 Act 3 屏蔽问号房非事件并经 `ModifyNextEvent` 覆盖下一次事件抽签；`THE_LANTERN_KEY` 支持 `RETURN_THE_KEY`（`+100` 金币）与 `KEEP_THE_KEY → FIGHT`（共享事件开战 `MYSTERIOUS_KNIGHT`，基础 101 HP / A8 108 HP，入场 `+6` Strength 与 `+6` Plating，附加 `SpecialCardReward(LANTERN_KEY)` 且 `shouldResume := false`）；`WAR_HISTORIAN_REPY` 默认 `IsAllowed = false` 仅由覆盖进入，支持单人双钥匙解锁 `SECOND_CHEST` / `SECOND_CAGE` 两页流程、`HISTORY_COURSE`、`freedRepy` 标志与 2 药水 + 2 遗物奖励。
- `Models.Cards/SpoilsMap.cs:13–157`、`Multiplayer.Game/OneOffSynchronizer.cs:79–123`、`Models.Events/TheLegendsWereTrue.cs:19–63`：`THE_LEGENDS_WERE_TRUE` 门控 Act 1 + 非空牌组 + HP ≥ 10，提供 `NAB_THE_MAP`（加 `SPOILS_MAP`）与 `SLOWLY_FIND_AN_EXIT`（`8` 点穿甲伤害 + 1 次均匀药水池抽签）；`SPOILS_MAP` 在进入 Act 2 时经 `attachSpoilsMapToActMap` 绑定首个 `.treasure` 坐标并挂载 `ActMap.quests` 标记，`openTreasureChest` 按 `Rewards.NextInt(42, 53)`（A3 `Poverty` 乘 `0.75`；Blitz 与 `SILVER_CRUCIBLE` 抑制）发箱金并结算牌组中全部 `SPOILS_MAP`（每张 `+600` 金币）。
- [Cards/Verify.lean](../Sts2Model/Content/Cards/Verify.lean) 经纯内核证明 `allCardDefs_allModeled` 与 `allCardDefs_modeled_length`（全量 **717 / 717 = 100%** 原版卡牌完备）；[Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean) 增至 `110` 只；[Events/Quests.lean](../Sts2Model/Content/Events/Quests.lean) 证明 `questEventEntries_length` / `questEventEntries_nodup`；[RoomInvariants.lean](../Sts2Proofs/RoomInvariants.lean) 新增 `hatchRestSiteOption_deduplicated`、`forcedEventQuest_forces_event_only_in_target_act`、`pullNextEvent_records_visit_and_applies_override`、`attachSpoilsMapToActMap_marks_first_treasure` 4 项纯内核定理；见 [12 项端到端回归](../Sts2Tests/EventQuestWave5ATests.lean)。

### Wave 5B：Act 1 Overgrowth 全量 13/13 事件收官与 `Sown`/`Slither` 附魔

- `Models/EventModel.cs:241,250`、`Random/Rng.cs:189–197`、`Runs/RelicGrabBag.cs:16–22,47–58`、`Entities.RestSite/HealRestSiteOption.cs:103–110`、`Commands/CardCmd.cs:330–358`、`Commands/CardSelectCmd.cs:365–615`、`Factories/RelicFactory.cs:19–22`：在核心层（零 `Content` 导入）新增 `Dec.ofFloat32`、[Core/Rng.lean](../Sts2Model/Core/Rng.lean) `Rng.nextFloatRange`、[Run/Odds.lean](../Sts2Model/Run/Odds.lean) `RelicGrabBag.hasAvailableRelics`、[Hook/RunBehavior.lean](../Sts2Model/Hook/RunBehavior.lean) `DeckEnchantment.{sown,slither}` / `EventSpec.calculateVars` / `EventOptionSpec.isLocked` 与 11 项正交 `EventEffect`，并在 [Run/Acquisition.lean](../Sts2Model/Run/Acquisition.lean) 与 [Run/Expedition.lean](../Sts2Model/Run/Expedition.lean) 贯通 `applyRunGoldGainDec`、事件 `Rng` 跨效果与跨页推进、`MimicRestSiteHeal`（含 `STONE_HUMIDIFIER` / `DREAM_CATCHER` / `TINY_MAILBOX`）、选牌移除/升级/变形/附魔与按事件 `Rng` 抽取遗物。
- `Models.Enchantments/{Sown,Slither}.cs`、`Content/Enchantments.lean`、`Replay/TraceCodec/Wire.lean`：`SOWN` 与 `SLITHER` 接入 `DeckEnchantment`；`SLITHER` 严格拒收不可打出与 X 费牌，并在战斗中抽入手牌时通过 `combatEnergyCostsRng.NextInt(4)`（`.randomizeDrawnCardCost`）随机化本场费用。
- `Models.Events/{AromaOfChaos,DenseVegetation,JungleMazeAdventure,LuminousChoir,MorphicGrove,SapphireSeed,SunkenStatue,TabletOfTruth,UnrestSite,Wellspring,WhisperingHollow,WoodCarvings}.cs`、`Models.Encounters/DenseVegetationEventEncounter.cs`：在 [Content/Events/Overgrowth.lean](../Sts2Model/Content/Events/Overgrowth.lean) 实现全部 12 个剩余 Overgrowth 事件（含 `DenseVegetation` 四只 `wriggler1..wriggler4` 战斗与 `TabletOfTruth` 五段递增失上限 / 致命击杀早返回逻辑）；[Content/Encounters/Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) 经 `allOvergrowthEvents_modeled` 纯内核核证 Overgrowth 全部 **`13 / 13`（100%）** 事件均已入库，[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 经 `vanillaEventEntries_nodup` 核证总计 `16` 个事件互异。
- 纯内核形式化证明：`Expedition.lockedEventOption_rejected`（[Run/Expedition.lean](../Sts2Model/Run/Expedition.lean)）、`RelicGrabBag.hasAvailableRelics_iff_pullable`（[Run/Odds.lean](../Sts2Model/Run/Odds.lean)）、`slither_rejects_unplayable_and_costsX` / `applyRunGoldGainDec_zero_multiplier_blocks_gain` / `relicGrabBag_hasAvailableRelics_iff_pullable`（[RoomInvariants.lean](../Sts2Proofs/RoomInvariants.lean)）；见 [14 项端到端回归](../Sts2Tests/EventOvergrowthWave5BTests.lean)。

### Wave 5C：Act 1B Underdocks 全量 12/12 事件收官与 `Spiral`/`Steady` 附魔

- `Models.Enchantments/{Spiral,Steady}.cs`、`Hook/RunBehavior.lean`、`Run/{Acquisition,Expedition}.lean`、`Replay/TraceCodec/Wire.lean`：核心层（零 `Content` 导入）扩展 `DeckEnchantment.{spiral,steady}`（`Spiral` 限基础 Strike/Defend，`Steady` 赋予 `Retain`）、`EventOptionSpec.postVars`（有状态多轮事件变迁）、`EventCombatMember.startingHpReduction`、`EventCombatLaunch.extraRunRewards` / `Expedition.extraRewardSpecs`（对齐 `RewardsSet.cs:95–100` 战后合并排序）、`obtainRelicWithData` 与 5 项正交 `EventEffect`（`offerSpecificPotion`、`addRandomCard`、`obtainRandomRelic`、`obtainRelicWithData`、`addGeneratedRewardCard`）。
- `Models.Events/{AbyssalBaths,DoorsOfLightAndDark,DrowningBeacon,EndlessConveyor,PunchOff,SpiralingWhirlpool,SunkenTreasury,TrashHeap,WaterfallOfObviousSecrets,WaterloggedScriptorium,WuppyInTrouble}.cs`、`Models.Encounters/PunchOffEventEncounter.cs`：在 [Content/Events/Underdocks.lean](../Sts2Model/Content/Events/Underdocks.lean) 完整实现全部 11 个剩余 Underdocks 事件（含 `EndlessConveyor` 加权不重复菜品与第 5 次确定性 `SEAPUNK_SALAD`、`PunchOff` 双 `PUNCH_CONSTRUCT` 战斗与战后 `[RelicReward, PotionReward]`、`WuppyInTrouble` 60/30 MaxHp 分支）；[Content/Encounters/Underdocks.lean](../Sts2Model/Content/Encounters/Underdocks.lean) 经 `allUnderdocksEvents_modeled` 纯内核核证 Underdocks 全部 **`12 / 12`（100%）** 事件完备，[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 累计 `27` 事件经 `vanillaEventEntries_nodup` 核证。
- 纯内核形式化证明：`spiral_requires_basic_strike_or_defend` 与 `steady_adds_retain_keyword`（[RoomInvariants.lean](../Sts2Proofs/RoomInvariants.lean)）；见 [12 项端到端回归](../Sts2Tests/EventUnderdocksWave5CTests.lean)。

### Wave 5D：Wave 5 剩余正交事件原语收口与 Act 2 Hive 全量 10/10 事件收官

- `Models.Enchantments/{PerfectFit,SoulsPower,Vigorous,Corrupted}.cs`、`Command/CardCmd.lean`（`applyPerfectFitShuffleOrder`、`downgradeCardWith`）、`Hook/{Behavior,RunBehavior}.lean`、`Run/{Odds,CrystalSphere,Acquisition,Expedition}.lean`、`Replay/TraceCodec/Wire.lean`：在核心层一次性收口 Wave 5 剩余事件所需的全部正交原语——`DeckEnchantment.{perfectFit,soulsPower,vigorous,corrupted}`、`PerfectFit` 非初始洗牌置顶、`HookEffect.escapeCreature`、[Run/CrystalSphere.lean](../Sts2Model/Run/CrystalSphere.lean) 纯确定性 11×11 占卜状态机、`RelicGrabBag.pullFromFrontMatching`、`EventInitAction`、事件战后恢复（`shouldGiveRewards`/`fixedGoldReward`/`onCombatResume`）与 `EventEffect` / `RunRewardSpec` 扩展；[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 接入原版 `vanillaIsRelicTradable`、`vanillaIsRelicAllowedInShops` 与 `vanillaCurseModifierPool`。
- `Models.Events/{Amalgamator,Bugslayer,ColorfulPhilosophers,ColossalFlower,FieldOfManSizedHoles,InfestedAutomaton,LostWisp,SpiritGrafter,ZenWeaver}.cs`：在 [Content/Events/Hive.lean](../Sts2Model/Content/Events/Hive.lean) 完整实现全部 9 个剩余 Hive 事件；[Content/Encounters/Hive.lean](../Sts2Model/Content/Encounters/Hive.lean) 经 `allHiveEvents_modeled` 纯内核核证 Hive 全部 **`10 / 10`（100%）** 事件完备，[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 累计 `36` 事件经 `vanillaEventEntries_nodup` 核证。
- 纯内核形式化证明：`soulsPower_requires_and_removes_exhaust`、`perfectFit_shuffle_preserves_length`、`pullFromFrontMatching_eligible` 与 `crystalSphere_click_decrements_divinations`（[RoomInvariants.lean](../Sts2Proofs/RoomInvariants.lean)）；见 [10 项端到端回归](../Sts2Tests/EventHiveWave5DTests.lean)。

### Wave 5E：Act 3 Glory 全量 9/9 事件收官（四幕专属事件 100%）

- `Models.Monsters/BattleFriendV{1,2,3}.cs`、`Models.Powers/BattlewornDummyTimeLimitPower.cs`、`Models.Encounters/BattlewornDummyEventV{1,2,3}Encounter.cs`：在 [Content/Monsters/Generic.lean](../Sts2Model/Content/Monsters/Generic.lean) 新增 3 只假人怪物（`allMonsterDefs_length = 113`），在 [Content/Powers/Glory.lean](../Sts2Model/Content/Powers/Glory.lean) 新增 `BATTLEWORN_DUMMY_TIME_LIMIT_POWER`（3 回合倒计时结束后发射 `.escapeCreature`），并在 [Run/Expedition.lean](../Sts2Model/Run/Expedition.lean) 对 `shouldGiveRewards := false` 的事件战斗跳过标准奖励上下文校验。
- `Models.Events/{BattlewornDummy,GraveOfTheForgotten,HungryForMushrooms,Reflections,RoundTeaParty,ShrineOfTheWarlord,ThermaeNonupeipe,TinkerTime,Trial}.cs`、`Models.Events/Nonupeipe.cs:32–49`：在 [Content/Events/Glory.lean](../Sts2Model/Content/Events/Glory.lean) 完整实现全部 9 个 Glory 事件；[Content/Encounters/Glory.lean](../Sts2Model/Content/Encounters/Glory.lean) 经 `allGloryEvents_modeled` 纯内核核证 Glory 全部 **`9 / 9`（100%）** 事件完备，[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 累计 `45` 事件经 `vanillaEventEntries_nodup` 核证；见 [11 项端到端回归](../Sts2Tests/EventGloryWave5ETests.lean)。

### Wave 5F：共享池 Part 1（9 个共享事件，累计 54/62 事件）

- `Hook/RunBehavior.lean`、`Run/Expedition.lean`、`Models.Events/PotionCourier.cs:36–45`：将 `EventEffect.offerSpecificPotion` 泛化为带默认 `count : Nat := 1` 的单屏多药水奖励原语，精确对齐 `PotionCourier.GrabPotions` 单次 `RewardsCmd.OfferCustom` 提供 3× `FOUL_POTION`。
- `Models.Events/{BrainLeech,DollRoom,MuseumOfTorture,PotionCourier,RoomFullOfCheese,SelfHelpBook,Symbiote,TeaMaster,ThisOrThat}.cs`：在 [Content/Events/SharedA.lean](../Sts2Model/Content/Events/SharedA.lean) 完整实现共享池前 9 个事件；[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 累计 `54` 事件经 `vanillaEventEntries_nodup` 纯内核核证；见 [10 项端到端回归](../Sts2Tests/EventSharedWave5FTests.lean)。

### Wave 5G：共享池 Part 2（最终 8 事件 + `FakeMerchantMonster` → 全量 62/62 事件 100% 收官）

- `Models.Monsters/FakeMerchantMonster.cs`、`Models.Encounters/FakeMerchantEventEncounter.cs`：在 [Content/Monsters/Generic.lean](../Sts2Model/Content/Monsters/Generic.lean) 新增 `FAKE_MERCHANT_MONSTER`（`165 / A8 175` HP，`SWIPE_MOVE` / `SPEW_COINS_MOVE` / `THROW_RELIC_MOVE` / `ENRAGE_MOVE` 含 3 回合冷却；[Content/Monsters/Verify.lean](../Sts2Model/Content/Monsters/Verify.lean) 经 `allMonsterDefs_length = 114` 与 `allMonsterDefs_nodup` 纯内核核证）。
- `Models.Events/{CrystalSphere,FakeMerchant,RanwidTheElder,RelicTrader,SlipperyBridge,StoneOfAllTime,TheFutureOfPotions,WelcomeToWongos}.cs`：在 [Content/Events/SharedB.lean](../Sts2Model/Content/Events/SharedB.lean) 完整实现共享池最终 8 个事件（含 `CrystalSphere` 11×11 占卜、`FakeMerchant` 商店与投掷 `FOUL_POTION` 300 金币 + 地毯 + 剩余假遗物战、`RanwidTheElder`/`StoneOfAllTime`/`TheFutureOfPotions` 药水锁、`RelicTrader` 可交易筛选与三槽互换、`SlipperyBridge` 递增失血换牌循环、`WelcomeToWongos` 商店筛选与 2000 积分徽章）；[Content/Encounters/Overgrowth.lean](../Sts2Model/Content/Encounters/Overgrowth.lean) 经 `allSharedEvents_modeled` 纯内核核证全部 `19/19` 共享事件完备，[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 经 `vanillaEventEntries_length = 62` 与 `vanillaEventEntries_nodup` 核证全部 **62/62（100%）** 原版普通与共享事件完备；见 [11 项端到端回归](../Sts2Tests/EventSharedWave5GTests.lean)。

### Wave 9A：标准单人 A0 种子开局

`SeedHelper.cs:36–43`、`StartRunLobby.cs:544–548,877`、`RunRngSet.cs:104–118`、`ActModel.cs:564–590` → `prepareSeededRun` 的输入规范化、哈希和首幕选择。`RunManager.cs:578–582,808–830`、`ActModel.cs:339–395` → 遗物袋、共享古神分配和三幕房间。`Sts2Proofs.sharedAncients_prefix` 与 `sharedAncients_nodup` 证明两幕连续取样且不重复分配。`SeededRunTests` 使用 `05MF1ERX5VEU` 的 FOOL 实机录制核对三幕队列、遗物袋摘要和 `UpFront` 状态，不以录制覆盖账户规则。

### Wave 9B-1：全解锁标准 A10 和恐惧 A10 开局

`NDreadScreen.cs:584,632` 固定 A10；`RunState.cs:351–356,385–388`、`Player.cs:328` 与 `RunManager.cs:576–595` 决定模式、槽位流和初始化顺序。`RelicGrabBag.cs:69–114` 一次共享袋、每人独立个人袋；`AscensionManager.cs:80–92` 每人少一药槽并追加进阶诅咒。`ActModel.cs:261–268,331–336` 按多人缩短队列，`RunManager.cs:826–830` 只在末幕抽第二首领。`Sts2Proofs.doubleBoss_distinct`、`doubleBoss_draw` 核证不重复与非空候选恰好一次抽取。

`05MF1ERX5VEU` 的 1–4 人 A10 预期由独立随机流按原版遭遇顺序计算。`FJCF0ZF4J1M1` 是三人 **A5** 开局实机样本，仅比较共同字段，不把部分解锁的第三人遗物袋或 A10 双首领当成录制见证。

### Wave 6A–6D：全量原版能力 304/304 (100%) 收官

- **Wave 6A（核心引擎原语 + 38 项能力 → `244/304`）**：在核心层（零 `Content` 导入）补齐 `pendingPowerReactions` / `drainPowerReactions` 能力反应队列、战后奖励累积字段 `extraGoldRewards` / `extraCardRemovalCount` 与 [Run/Expedition.lean](../Sts2Model/Run/Expedition.lean) 战后金币/删牌结算、`HookBehavior` 缺失回调（`afterBlockGained`、`afterOrbChanneled`、`afterShuffle`、`beforeCardGenerated`、`afterCardGenerated`、`afterCardAutoPlayed`、`modifyWeakMultiplier` 等）、`BeforeHandDrawEffect.generate(..., noCreator)` 与 `CardPileHookStep.generateDistinctFromList(..., withReplacement)`；在 [Sts2Proofs/PowerSystem.lean](../Sts2Proofs/PowerSystem.lean) 新增 `drainPowerReactionsFuel_clears_pending`、`drainPowerReactions_clears_pending`、`extraGoldRewards_record_and_isolate`、`extraCardRemovalCount_record_and_isolate`，在 [Sts2Proofs/DamagePipeline.lean](../Sts2Proofs/DamagePipeline.lean) 新增 `cruelty_and_debilitate_scale_vulnerable_and_weak`。实现 [Content/Powers/Wave6Core.lean](../Sts2Model/Content/Powers/Wave6Core.lean) 38 项能力并在 [Content/Powers/Core.lean](../Sts2Model/Content/Powers/Core.lean) 接入 `CRUELTY_POWER` / `DEBILITATE_POWER`；同步校验 [cards.tsv](../Sts2Tests/Data/cards.tsv) 第 74 行 `SLITHERING_STRANGLER` 2 回合真实 `ConstrictPower.cs:344–350` 扣血（`58 → 55`）；见 [14 项回归](../Sts2Tests/PowerWave6ATests.lean)。
- **Wave 6B（23 项战斗反应、多人承伤与战后奖励能力 → `267/304`）**：实现 [Content/Powers/Wave6Combat.lean](../Sts2Model/Content/Powers/Wave6Combat.lean) 23 项能力（`BEACON_OF_HOPE`、`COMPOST`、`COVERED`、`FLAME_BARRIER`、`FORBIDDEN_GRIMOIRE`、`GUARDED`、`HAILSTORM`、`INTERCEPT`、`JUGGERNAUT`、`KNOCKDOWN`、`LETHALITY`、`MONARCHS_GAZE`、`REAPER_FORM`、`REFLECT`、`ROYALTIES`、`RUPTURE`、`SHROUD`、`SLEIGHT_OF_FLESH`、`TANK`、`THE_GAMBIT`、`UNDERWORLD`、`UNMOVABLE`、`VICIOUS`），包含 `Expedition` 战后 `claimGold` / `claimCardRemoval` 与 `SleightOfFlesh` 排除 `ITemporaryPower` 包装但响应其联动负力量；见 [14 项回归](../Sts2Tests/PowerWave6BTests.lean)。
- **Wave 6C（24 项牌流、改费与抽牌触发能力 → `291/304`）**：实现 [Content/Powers/Wave6CardFlow.lean](../Sts2Model/Content/Powers/Wave6CardFlow.lean) 24 项能力（`DANSE_MACABRE`、`ENCORE`、`ENSEMBLE`、`FERAL`、`FREE_ATTACK`、`FREE_POWER`、`GRAVITY`、`HELLRAISER`、`ITERATION`、`JUGGLING`、`MOTIF`、`NOSTALGIA`、`OBLIVION`、`ORBIT`、`PAGESTORM`、`PALE_BLUE_DOT`、`RAGE`、`SONG_PATH`、`SPIRIT_OF_ASH`、`STORM`、`SUBROUTINE`、`TANGLED`、`THE_SEALED_THRONE`、`VEILPIERCER`），并在 [Command/CardCmd.lean](../Sts2Model/Command/CardCmd.lean) 移除 `"TANGLED_POWER"` 拒收守卫；见 [14 项回归](../Sts2Tests/PowerWave6CTests.lean)。
- **Wave 6D（最终 13 项池生成/变形/交互选牌能力 → `304/304` = 100%）**：实现 [Content/Powers/Wave6Pools.lean](../Sts2Model/Content/Powers/Wave6Pools.lean) 最后 13 项能力（`AGGRESSION`、`CALAMITY`、`CALL_OF_THE_VOID`、`CREATIVE_AI`、`ECSTASY`、`ENTROPY`、`FOREGONE_CONCLUSION`、`HELLO_WORLD`、`SOULBOUND`、`SPECTRUM_SHIFT`、`STRATAGEM`、`TRASH_TO_TREASURE`、`TYRANNY`），并在 [Command/CardCmd.lean](../Sts2Model/Command/CardCmd.lean) 移除 `"SOULBOUND_POWER"` 拒收守卫；[Content/Registry.lean](../Sts2Model/Content/Registry.lean) 以无闭包纯字符串 ID 列表 + 结构递归 O(N log N) 归并排序在纯内核中证明 `powerEntries_length`（`282`）、`allCatalogPowers_perm`、`powerEntries_nodup` 与 `allCatalogPowers_modeled`（**`304/304` = 100%**，`282` 项 `powerEntries` + `22` 项 [Temporary.lean](../Sts2Model/Content/Powers/Temporary.lean)，零 `native_decide`）；见 [13 项端到端回归](../Sts2Tests/PowerWave6DTests.lean)（累计 **752/752** 单元/见证 + **2,461/2,461** 黄金向量）。

### Wave 9B-2 原始路径

`Run/MapGeneration.lean` 对应 `StandardActMap.cs:91–105,115–239`、`ActModel.cs:261–268`。局部种子为玩法种子加 `act_{幕序号}_map` 的 xxh64，幕序号从 1 开始。按 `Rng.cs:271–293` 和 `MapPointTypeCounts.cs:12–38` 先抽休息与未知配额。整数高斯使用正弦、最近偶数和区间拒绝采样。七条路径依次生成，仅第二条重抽重复入口。每步按 `ListExtensions.cs:22–31,44–61` 消耗一次父流，先洗偏移再限制边界，排除对角交叉。起点与一至两个首领在网格外。

`Sts2Proofs.rawStep_exists`、`rawStep_local`、`nextCoord_succeeds` 证明必有可选方向及其局部约束。[原始图回归](../Sts2Tests/RawMapTests.lean) 的摘要由本地 C# 算例计算，按起点、列优先网格、首领的顺序，保留子边插入顺序。没有使用实机地图录制。

### Wave 9B-3 地图定型与修图

- `Content/Encounters/StandardMaps.lean` 对照 `Models.Acts/{Overgrowth.cs:134–138,Underdocks.cs:114–118,Hive.cs:117–121,Glory.cs:108–112}`，按幕索引和幕 ID 选择房间数与配额参数。
- `Run/MapFinalization.lean` 对应 `StandardActMap.cs:105–112,252–500`。从原始路径的局部随机流继续，固定行后按打乱顺序和相邻点限制分轮分配，再处理剩余点。`MapPathPruning.cs:22–385` 按路径签名分组，保护共享节点、剪去重复路径并补回短缺点型。`MapPostProcessing.cs:20–273` 依次居中、拉开、拉直，移动时同步坐标引用。
- `Sts2Proofs.prunePoint_incidence`、`relocate_preserves_layers` 核证剪点后的入边与水平移动的层号。`MapFinalizationTests` 分别锁定定型、修复和最终图的 C# 摘要（含边顺序）与消耗。标准 A10 种子 `10`，SILENT、FOOL、IRONCLAD、DEFECT 依序入座，第三幕需要三轮分配。

### Wave 9B-4 种子地图与导航

- `RunManager.cs:643–645,864–901` 与 `Hook.cs:688–695,1720–1740`。全解锁新局已揭示 Neow，首幕保留古神起点。按幕序号使用已抽取的队列和第二首领标志，标准图保留宝箱。按 `RunState.cs:576–603,684–691` 先处理活跃玩家的牌组，再处理未熔毁的遗物，最后清理已失效坐标。
- `SpoilsMap.cs:44–98`、`SpoilsActMap.cs:90–105,123–300,344–526`。从独立的 `spoils_map` 流生成沙漏图，靠近宝箱的三步按居中优先级选列，分配点型并剪枝修复后停止。按 `GoldenCompass.cs:31–46`、`GoldenPathActMap.cs:39–69` 再处理本幕的单线替换。任务宝箱绑定最终图的第一个宝箱。`FurCoat.cs:63–121` 在本幕重建地图时重新校验战斗标记。
- `NMapScreen.cs:915–953`、`MapTravel.cs:14–21`、`WingedBoots.cs:47–91`。空历史只能选起点，常规移动保留子边顺序，飞行列举下一行，预览仅在脱离普通边时扣次数。首领之间保留独立边。`previewStep_iff` 和 `previewStep_preserves_draws` 分别证明选择与接受等价、成功时历史追加且图和随机流及共享袋不变。
- `SeededNavigationTests` 以 C# 算例核对单人和多人沙漏图。其余为 Lean 行为见证，涵盖两种首幕、跨幕隔离、非法边、末幕双首领和改图钩子。预览不执行入幕、进房或多人投票。

### Wave 9C-1 入幕与进房

- `RunManager.cs:1431–1476` 的首幕在 AfterActEntered 前进入 Neow，后续幕先打开地图再进入古神。`DreadRunModel.cs:17–81` 在第二、三幕给所有玩家各加一张 Ascender's Bane。领域由第二首领优先决定，进入当前幕首领房时移除。`Content/Encounters/SeededRun.lean` 对照十二个 `Models.Encounters/*Boss.cs` 的 GetDominion，`allActBosses_haveDominions` 核证目录覆盖。
- `Run/Party.lean` 使用一份共享地图、房间队列、实例编号与队伍随机流。依照 `MapSelectionSynchronizer.cs:67,89–147` 和 `EventSynchronizer.cs:77,100–125,146–187`，地图和共享事件各用独立命名流，从按席位排列的完整投票列表抽取。个人事件依 `EventModel.cs:241` 加席位偏移。`RunManager.cs:724–732,987–996,1045–1078,1298–1310`、`RoomSet.cs:88–125` 与 `UnknownMapPointOdds.cs:122–183` 决定商店排除、单精度累计赔率、事件过滤及游标。每个顶层房间只计一次，古神也推进事件游标。
- `Run/Expedition.lean` 将每位玩家的房间进度与共享导航分离。`AncientEventModel.cs:165–185` 处理 Neow 重置与进阶治疗。`Neow.cs:51–110,229–292`、`MassiveScroll.cs:19–46`、`SilverCrucible.cs:83`、`WingedBoots.cs:49`、`NeowsBones.cs:32–48` 决定单人和多人候选池、奖励与二次抽取。
- `PartyRoomTests` 使用原始种子进入 Neow，并用受控的事件队列、坐标及已过幕状态检查后续转换。`party_vote_draw` 证明投票只从已提交项抽取且只推进一次专用流，`party_update_other_slot` 证明写回个人效果保留其他席位。

### Wave 9C-2 队伍战斗

- `CombatState.cs:240–253`、`Creature.cs:371–391,748–755`、`MultiplayerScalingModel.cs:13–48` 对应 `Run/Rooms.prepareEncounterEnemies` 与 `CombatState.enemyScale/blockScale`。按 Niche 抽取基础生命，候选排除场上已有的最大生命。多人按人数乘 1.1、1.2 或末幕首领的 1.3，截断为整数。两人敌方动力格挡只乘 2，三人以上沿用生命倍率。
- `PowerCmd.cs:117–137`、`PowerModel.cs:499–512`、`ArtifactPower.cs:43`、`PlatingPower.cs:85`、`SkittishPower.cs:84`、`SlipperyPower.cs:41` 对应 `Command.initialPowerAmount`。首次对敌人施加时才缩放。三只先前在怪物定义中计算倍率的怪物改为传基础量，既有 Hive 与 Glory 见证显式标注幕索引。
- `CeremonialBeast.cs:55–59,192–197` 与 `PlowPower.cs:26–33`。双人 A0 和 A9 的 Plow 从只乘人数的旧期望 300、320 更正为 330、352。精确验证伤后剩余 HP 高 1 点时不触发，恰好相等时眩晕并移除 Plow。
- `DominionModel.cs` 和 `Models.Dread.Dominions/*Dominion.cs` 对应 `Content.dominionBehavior`。区分进房、召唤、战斗开始和首次抽牌。Waterfall Giant 读取原遭遇规模与弱敌标记，Vantom 区分精英和增援，Soul Fysh 对每位玩家随机插入 Beckon。Queen 的单实例能力保留数值 3。`allActDominions_haveCombatHooks` 核证全部首领的领域。
- `CombatManager.cs:793–856,954–1000,1391–1395`、`ActionQueueSet.cs:108–159,184–251,285–319,523–554`、`PlayerChoiceSynchronizer.cs:69–124`、`Player.cs:832–838` 对应 `PartyBattle`。按席位执行到各自暂停点，动作恢复重新编号，选择号按玩家预留。倒地后无法撤销准备，获胜时由已有的 `checkWinCondition` 复活至 1 HP。
- `PartyCombatTests` 使用 `FJCF0ZF4J1M1` 与 SILENT、FOOL、IRONCLAD、DEFECT 的前 1–4 席。双人标准与恐惧 A10 首战 TOADPOLES_WEAK 的生命均为 50、50，Niche、Shuffle、MonsterAi 计数为 2、2、0。恐惧下另有 Explosive 3。共享事件、非当前领域、末幕首领与胜利复活使用受控状态。以上均为 Lean 见证，未使用实机快照。
