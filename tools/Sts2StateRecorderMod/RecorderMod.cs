using System;
using System.Collections;
using System.Globalization;
using System.Linq.Expressions;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text.Json.Nodes;
using HarmonyLib;
using MegaCrit.Sts2.Core.Logging;
using MegaCrit.Sts2.Core.Modding;
using static Sts2StateRecorder.ReflectionAccessor;

namespace Sts2StateRecorder;

/// <summary>
/// Main entry point for the STS2 Full State & Action Recorder Mod (Track A).
/// Loaded automatically by MegaCrit.Sts2.Core.Modding.ModManager via [ModInitializer].
/// </summary>
[ModInitializer(nameof(Initialize))]
public static class RecorderMod
{
    public const string ModId = "sts2_ideal.Sts2StateRecorder";

    private static readonly object InitLock = new();
    private static bool _isInitialized;
    private static Harmony? _harmony;
    private static RecorderSession? _session;

    // Tracks objects to which we have already attached dynamic event handlers
    private static readonly ConditionalWeakTable<object, object> AttachedObjectHandlers = new();
    private static bool _globalManagersBound;

    internal static RecorderSession? Session => _session;

    public static void Initialize()
    {
        lock (InitLock)
        {
            if (_isInitialized)
            {
                return;
            }
            _isInitialized = true;

            try
            {
                _session = new RecorderSession();
                Log.Info($"[Sts2StateRecorder] Initializing full state & action recorder. Output root: {_session.OutputRootDir}");

                _harmony = new Harmony(ModId);
                ApplyHarmonyPatches(_harmony);
                TryBindGlobalSingletonEvents();
                if (Environment.GetEnvironmentVariable("STS2_RECORDER_RNG_AUDIT") == "1")
                {
                    RngAudit.Install(_harmony);
                }

                Log.Info("[Sts2StateRecorder] Initialization complete.");
            }
            catch (Exception ex)
            {
                Log.Error($"[Sts2StateRecorder] Exception during Initialize: {ex}");
            }
        }
    }

    // ========================================================================
    // Dynamic Event Subscription Engine (Zero Hard Type Coupling)
    // ========================================================================

    internal static Delegate? CreateDynamicEventHandler(Type delegateType, Action<object?[]> callback)
    {
        MethodInfo? invoke = delegateType.GetMethod("Invoke");
        if (invoke == null || invoke.ReturnType != typeof(void))
        {
            return null;
        }
        ParameterInfo[] pars = invoke.GetParameters();
        ParameterExpression[] paramExprs = new ParameterExpression[pars.Length];
        Expression[] boxedArgs = new Expression[pars.Length];
        for (int i = 0; i < pars.Length; i++)
        {
            paramExprs[i] = Expression.Parameter(pars[i].ParameterType, $"p{i}");
            boxedArgs[i] = Expression.Convert(paramExprs[i], typeof(object));
        }
        NewArrayExpression arrayExpr = Expression.NewArrayInit(typeof(object), boxedArgs);
        Expression callExpr = Expression.Invoke(Expression.Constant(callback), arrayExpr);
        return Expression.Lambda(delegateType, callExpr, paramExprs).Compile();
    }

    internal static bool SubscribeEvent(object? target, string eventName, Action<object?[]> callback)
    {
        if (target == null)
        {
            return false;
        }
        try
        {
            Type type = target.GetType();
            EventInfo? evt = type.GetEvent(eventName, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic);
            if (evt?.EventHandlerType == null)
            {
                return false;
            }
            Delegate? handler = CreateDynamicEventHandler(evt.EventHandlerType, args =>
            {
                try
                {
                    callback(args);
                }
                catch (Exception ex)
                {
                    Log.Warn($"[Sts2StateRecorder] Failed to capture {eventName}: {ex}");
                }
            });
            if (handler == null)
            {
                return false;
            }
            evt.AddEventHandler(target, handler);
            return true;
        }
        catch (Exception ex)
        {
            Log.Warn($"[Sts2StateRecorder] Failed to subscribe event '{eventName}' on {target.GetType().Name}: {ex.Message}");
            return false;
        }
    }

    internal static bool TryMarkObjectBound(object? target)
    {
        if (target == null)
        {
            return false;
        }
        return AttachedObjectHandlers.TryAdd(target, target);
    }

    // ========================================================================
    // Global & Per-Run Event Binding
    // ========================================================================

    internal static void TryBindGlobalSingletonEvents()
    {
        if (_globalManagersBound)
        {
            return;
        }

        object? runMgr = StateSnapshotExtractor.GetRunManagerInstance();
        object? combatMgr = StateSnapshotExtractor.GetCombatManagerInstance();
        if (runMgr == null || combatMgr == null)
        {
            return;
        }

        _globalManagersBound = true;

        // RunManager global events
        SubscribeEvent(runMgr, "RunStarted", args =>
        {
            object? runState = args.Length > 0 ? args[0] : StateSnapshotExtractor.GetRunState(runMgr);
            BindPerRunSynchronizers(runMgr);
            if (_session?.CurrentFilePath == null)
            {
                _session?.StartNewRunFile(runState);
            }
            _session?.RecordEvent(
                eventKind: "run_started",
                payload: RunDecisionExtractor.RunInputs(runState),
                includeFullState: true,
                includeCanonicalSave: true,
                drainHistoryFirst: false);
        });

        SubscribeEvent(runMgr, "ActEntered", _ =>
        {
            BindPerRunSynchronizers(runMgr);
            _session?.RecordEvent(
                eventKind: "act_entered",
                includeFullState: true,
                includeCanonicalSave: true);
        });

        SubscribeEvent(runMgr, "RoomEntered", _ =>
        {
            BindPerRunSynchronizers(runMgr);
            _session?.RecordEvent(
                eventKind: "room_entered",
                includeFullState: true,
                includeCanonicalSave: true);
        });

        SubscribeEvent(runMgr, "RoomExited", _ =>
        {
            _session?.RecordEvent(
                eventKind: "room_exited",
                includeFullState: true,
                includeCanonicalSave: true);
        });

        SubscribeEvent(runMgr, "MapChanged", args =>
        {
            JsonObject payload = new()
            {
                ["clear_drawings"] = args.Length > 0 && args[0] is bool b ? b : null
            };
            _session?.RecordEvent(
                eventKind: "map_changed",
                payload: payload,
                includeFullState: true,
                includeCanonicalSave: true);
        });

        // CombatManager global events
        SubscribeEvent(combatMgr, "CombatSetUp", args =>
        {
            BindPerRunSynchronizers(runMgr);
            _session?.OnCombatStarted();
            _session?.RecordEvent(
                eventKind: "combat_setup",
                payload: RunDecisionExtractor.Encounter(args[0]),
                includeFullState: true,
                includeCanonicalSave: true,
                drainHistoryFirst: false);
        });

        SubscribeEvent(combatMgr, "CombatBegan", _ =>
        {
            _session?.RecordEvent(
                eventKind: "combat_began",
                includeFullState: true,
                includeCanonicalSave: false);
        });

        SubscribeEvent(combatMgr, "CombatWon", _ =>
        {
            _session?.RecordEvent(
                eventKind: "combat_won",
                includeFullState: true,
                includeCanonicalSave: false);
        });

        SubscribeEvent(combatMgr, "CombatEnded", _ =>
        {
            _session?.RecordEvent(
                eventKind: "combat_ended",
                includeFullState: true,
                includeCanonicalSave: true);
        });

        SubscribeEvent(combatMgr, "CreaturesChanged", _ =>
        {
            _session?.RecordEvent(
                eventKind: "combat_creatures_changed",
                includeFullState: true,
                includeCanonicalSave: false);
        });

        SubscribeEvent(combatMgr, "TurnStarted", _ =>
        {
            _session?.RecordEvent(
                eventKind: "turn_started",
                includeFullState: true,
                includeCanonicalSave: false);
        });

        SubscribeEvent(combatMgr, "TurnEnded", _ =>
        {
            _session?.RecordEvent(
                eventKind: "turn_ended",
                includeFullState: true,
                includeCanonicalSave: false);
        });

        SubscribeEvent(combatMgr, "AboutToSwitchToEnemyTurn", _ =>
        {
            _session?.RecordEvent(
                eventKind: "about_to_switch_to_enemy_turn",
                includeFullState: true,
                includeCanonicalSave: false);
        });

        SubscribeEvent(combatMgr, "PlayerEndedTurn", args =>
        {
            object? player = args.Length > 0 ? args[0] : null;
            bool? canUnend = args.Length > 1 && args[1] is bool b ? b : null;
            JsonObject payload = new()
            {
                ["player_net_id"] = GetULong(player, "NetId")?.ToString(CultureInfo.InvariantCulture),
                ["character_id"] = FormatModelId(GetMember(player, "Character")),
                ["can_unend"] = canUnend
            };
            _session?.RecordEvent(
                eventKind: "player_ended_turn",
                payload: payload,
                includeFullState: true);
        });

        SubscribeEvent(combatMgr, "PlayerUnendedTurn", args =>
        {
            object? player = args.Length > 0 ? args[0] : null;
            JsonObject payload = new()
            {
                ["player_net_id"] = GetULong(player, "NetId")?.ToString(CultureInfo.InvariantCulture),
                ["character_id"] = FormatModelId(GetMember(player, "Character"))
            };
            _session?.RecordEvent(
                eventKind: "player_unended_turn",
                payload: payload,
                includeFullState: true);
        });

        // CombatHistory.Changed real-time micro-event stream
        object? history = GetMember(combatMgr, "History");
        if (TryMarkObjectBound(history))
        {
            SubscribeEvent(history, "Changed", _ =>
            {
                _session?.DrainPendingCombatHistoryEntries(includeStateSnapshotOnEach: true);
            });
        }
    }

    internal static void BindPerRunSynchronizers(object? runMgr)
    {
        runMgr ??= StateSnapshotExtractor.GetRunManagerInstance();
        if (runMgr == null)
        {
            return;
        }

        // 1. ActionQueueSet
        object? actionQueueSet = GetMember(runMgr, "ActionQueueSet");
        if (TryMarkObjectBound(actionQueueSet))
        {
            SubscribeEvent(actionQueueSet, "ActionEnqueued", args =>
            {
                object? action = args.Length > 0 ? args[0] : null;
                BindIndividualGameActionEvents(action);
                JsonObject payload = new()
                {
                    ["action"] = StateSnapshotExtractor.ExtractGameAction(action)
                };
                _session?.RecordEvent(
                    eventKind: "action_enqueued",
                    payload: payload,
                    includeFullState: true);
            });

            SubscribeEvent(actionQueueSet, "ActionResumed", args =>
            {
                uint? actionId = args.Length > 0 && args[0] is uint u ? u : null;
                JsonObject payload = new()
                {
                    ["resumed_action_id"] = actionId,
                    // ActionQueueSet raises ActionResumed immediately before allocating the new ID.
                    ["new_action_id"] = GetUInt(actionQueueSet, "NextActionId")
                };
                _session?.RecordEvent(
                    eventKind: "action_resumed_in_queue",
                    payload: payload,
                    includeFullState: true);
            });
        }

        // 2. ActionExecutor
        object? actionExecutor = GetMember(runMgr, "ActionExecutor");
        if (TryMarkObjectBound(actionExecutor))
        {
            SubscribeEvent(actionExecutor, "BeforeActionExecuted", args =>
            {
                object? action = args.Length > 0 ? args[0] : null;
                BindIndividualGameActionEvents(action);
                _session?.SetActiveAction(action);
                JsonObject payload = new()
                {
                    ["action"] = StateSnapshotExtractor.ExtractGameAction(action)
                };
                _session?.RecordEvent(
                    eventKind: "action_before_execute",
                    payload: payload,
                    includeFullState: true);
            });

            SubscribeEvent(actionExecutor, "JustBeforeActionFinishedExecuting", args =>
            {
                object? action = args.Length > 0 ? args[0] : null;
                JsonObject payload = new()
                {
                    ["action"] = StateSnapshotExtractor.ExtractGameAction(action)
                };
                _session?.RecordEvent(
                    eventKind: "action_just_before_finished",
                    payload: payload,
                    includeFullState: true);
            });

            SubscribeEvent(actionExecutor, "AfterActionExecuted", args =>
            {
                object? action = args.Length > 0 ? args[0] : null;
                JsonObject payload = new()
                {
                    ["action"] = StateSnapshotExtractor.ExtractGameAction(action)
                };
                _session?.RecordEvent(
                    eventKind: "action_after_execute",
                    payload: payload,
                    includeFullState: true);
                _session?.SetActiveAction(null);
            });
        }

        // 3. PlayerChoiceSynchronizer
        object? choiceSync = GetMember(runMgr, "PlayerChoiceSynchronizer");
        if (TryMarkObjectBound(choiceSync))
        {
            SubscribeEvent(choiceSync, "PlayerChoiceReceived", args =>
            {
                object? player = args.Length > 0 ? args[0] : null;
                uint choiceId = (uint)args[1]!;
                object? netResult = args.Length > 2 ? args[2] : null;

                JsonObject payload = StateSnapshotExtractor.ExtractPlayerChoiceResult(player, choiceId, netResult);
                _session?.RecordEvent(
                    eventKind: "player_choice_received",
                    payload: payload,
                    includeFullState: true);
            });
        }

        // 4. ChecksumTracker
        object? checksumTracker = GetMember(runMgr, "ChecksumTracker");
        if (TryMarkObjectBound(checksumTracker))
        {
            SubscribeEvent(checksumTracker, "ChecksumGenerated", args =>
            {
                object? netChecksumData = args.Length > 0 ? args[0] : null;
                string? context = args.Length > 1 ? args[1] as string : null;
                object? fullCombatState = args.Length > 2 ? args[2] : null;

                JsonObject payload = new()
                {
                    ["checksum_id"] = GetUInt(netChecksumData, "id"),
                    ["engine_checksum_u32"] = GetUInt(netChecksumData, "checksum"),
                    ["context"] = context,
                    ["net_full_combat_state"] = StateSnapshotExtractor.ExtractNetFullCombatState(fullCombatState)
                };
                _session?.RecordEvent(
                    eventKind: "checksum_generated",
                    payload: payload,
                    includeFullState: true);
            });

            SubscribeEvent(checksumTracker, "StateDiverged", args =>
            {
                ulong? remoteId = args.Length > 0 && args[0] is ulong ul ? ul : null;
                object? remoteState = args.Length > 1 ? args[1] : null;
                JsonObject payload = new()
                {
                    ["diverged_from_player_id"] = remoteId?.ToString(CultureInfo.InvariantCulture),
                    ["remote_net_full_combat_state"] = StateSnapshotExtractor.ExtractNetFullCombatState(remoteState)
                };
                _session?.RecordEvent(
                    eventKind: "state_diverged",
                    payload: payload,
                    includeFullState: true);
            });
        }

        // 5. MapSelectionSynchronizer
        object? mapSync = GetMember(runMgr, "MapSelectionSynchronizer");
        if (TryMarkObjectBound(mapSync))
        {
            SubscribeEvent(mapSync, "PlayerVoteChanged", args =>
            {
                object? player = args.Length > 0 ? args[0] : null;
                object? oldVote = args.Length > 1 ? args[1] : null;
                object? newVote = args.Length > 2 ? args[2] : null;
                JsonObject payload = new()
                {
                    ["player_net_id"] = GetULong(player, "NetId")?.ToString(CultureInfo.InvariantCulture),
                    ["old_vote"] = ConvertArbitraryValueToJson(oldVote, 2),
                    ["new_vote"] = ConvertArbitraryValueToJson(newVote, 2)
                };
                _session?.RecordEvent(
                    eventKind: "map_vote_changed",
                    payload: payload,
                    includeFullState: true);
            });
        }

        // 6. RestSiteSynchronizer
        object? restSync = GetMember(runMgr, "RestSiteSynchronizer");
        if (TryMarkObjectBound(restSync))
        {
            SubscribeEvent(restSync, "BeforePlayerOptionChosen", args =>
            {
                object? option = args.Length > 0 ? args[0] : null;
                ulong? playerId = args.Length > 1 && args[1] is ulong ul ? ul : null;
                JsonObject payload = new()
                {
                    ["player_net_id"] = playerId?.ToString(CultureInfo.InvariantCulture),
                    ["option_class"] = option?.GetType().Name,
                    ["option_id"] = GetString(option, "OptionId"),
                    ["option_summary"] = option?.ToString()
                };
                _session?.RecordEvent(
                    eventKind: "rest_site_option_before",
                    payload: payload,
                    includeFullState: true);
            });

            SubscribeEvent(restSync, "AfterPlayerOptionChosen", args =>
            {
                object? option = args.Length > 0 ? args[0] : null;
                bool? success = args.Length > 1 && args[1] is bool b ? b : null;
                ulong? playerId = args.Length > 2 && args[2] is ulong ul ? ul : null;
                JsonObject payload = new()
                {
                    ["player_net_id"] = playerId?.ToString(CultureInfo.InvariantCulture),
                    ["option_class"] = option?.GetType().Name,
                    ["option_id"] = GetString(option, "OptionId"),
                    ["success"] = success,
                    ["option_summary"] = option?.ToString()
                };
                _session?.RecordEvent(
                    eventKind: "rest_site_option_after",
                    payload: payload,
                    includeFullState: true,
                    includeCanonicalSave: true);
            });
        }

        // 7. EventSynchronizer
        object? eventSync = GetMember(runMgr, "EventSynchronizer");
        if (TryMarkObjectBound(eventSync))
        {
            SubscribeEvent(eventSync, "PlayerVoteChanged", args =>
            {
                object? player = args.Length > 0 ? args[0] : null;
                JsonObject payload = new()
                {
                    ["player_net_id"] = GetULong(player, "NetId")?.ToString(CultureInfo.InvariantCulture)
                };
                _session?.RecordEvent(
                    eventKind: "event_vote_changed",
                    payload: payload,
                    includeFullState: true);
            });
        }

        // 8. RewardsSetSynchronizer
        object? rewardsSetSync = GetMember(runMgr, "RewardsSetSynchronizer");
        if (TryMarkObjectBound(rewardsSetSync))
        {
            SubscribeEvent(rewardsSetSync, "RewardsSkippedDuringRoomExit", _ =>
            {
                _session?.RecordEvent(
                    eventKind: "rewards_skipped_during_room_exit",
                    includeFullState: true,
                    includeCanonicalSave: true);
            });
        }

        object? treasure = GetMember(runMgr, "TreasureRoomRelicSynchronizer");
        if (TryMarkObjectBound(treasure))
        {
            SubscribeEvent(treasure, "VotesChanged", _ =>
                _session?.RecordEvent("treasure_votes_changed", new JsonObject
                {
                    ["round_index"] = GetInt(treasure, "_currentRound"),
                    ["relic_ids"] = ModelIds(GetMember(treasure, "CurrentRelics")),
                    ["votes"] = ConvertArbitraryValueToJson(GetMember(treasure, "_votes")),
                    ["predicted_vote"] = ConvertArbitraryValueToJson(GetMember(treasure, "_predictedVote"))
                }));
            SubscribeEvent(treasure, "RelicsAwarded", args =>
                _session?.RecordEvent("treasure_relics_awarded", new JsonObject
                {
                    ["round_index"] = GetInt(treasure, "_currentRound"),
                    ["results"] = ConvertArbitraryValueToJson(args[0], 4),
                    ["is_last_round"] = args[1] as bool?
                }));
        }
    }

    private static void BindIndividualGameActionEvents(object? action)
    {
        if (!TryMarkObjectBound(action))
        {
            return;
        }

        SubscribeEvent(action, "BeforeReadyToResumeAfterPlayerChoice", args =>
        {
            object? act = args.Length > 0 ? args[0] : action;
            JsonObject payload = new()
            {
                ["action"] = StateSnapshotExtractor.ExtractGameAction(act)
            };
            _session?.RecordEvent(
                eventKind: "action_ready_to_resume_after_choice",
                payload: payload,
                includeFullState: true);
        });

        SubscribeEvent(action, "BeforeResumedAfterPlayerChoice", args =>
        {
            object? act = args.Length > 0 ? args[0] : action;
            _session?.SetActiveAction(act);
            JsonObject payload = new()
            {
                ["action"] = StateSnapshotExtractor.ExtractGameAction(act)
            };
            _session?.RecordEvent(
                eventKind: "action_resumed_after_choice",
                payload: payload,
                includeFullState: true);
        });

        SubscribeEvent(action, "BeforeCancelled", args =>
        {
            object? act = args.Length > 0 ? args[0] : action;
            JsonObject payload = new()
            {
                ["action"] = StateSnapshotExtractor.ExtractGameAction(act)
            };
            _session?.RecordEvent(
                eventKind: "action_cancelled",
                payload: payload,
                includeFullState: true);
        });
    }

    // ========================================================================
    // Read-only Harmony observers. Prefixes capture inputs that the game consumes or replaces.
    // ========================================================================

    private static void ApplyHarmonyPatches(Harmony harmony)
    {
        const string run = "MegaCrit.Sts2.Core.Runs.RunManager";
        const string sync = "MegaCrit.Sts2.Core.Multiplayer.Game.";
        const string actions = "MegaCrit.Sts2.Core.GameActions.Multiplayer.";
        TryPatch(harmony, run, "InitializeShared", nameof(Postfix_RunManager_InitializeShared));
        TryPatch(harmony, run, "InitializeRunLobby", nameof(Postfix_RunManager_InitializeRunLobby));
        TryPatch(harmony, run, "InitializeNewRun", nameof(Postfix_RunManager_InitializeNewRun));
        TryPatch(harmony, run, "InitializeSavedRun", nameof(Postfix_RunManager_InitializeSavedRun));
        TryPatch(harmony, run, "OnEnded", nameof(Postfix_RunManager_OnEnded));
        TryPatch(harmony, run, "CleanUp", prefix: nameof(Prefix_RunManager_CleanUp));

        TryPatch(harmony, actions + "PlayerChoiceSynchronizer", "ReserveChoiceId", nameof(Postfix_ReserveChoiceId));
        TryPatch(harmony, actions + "ActionQueueSet", "PauseActionForPlayerChoice", prefix: nameof(Prefix_PauseAction));
        TryPatch(harmony, sync + "EventSynchronizer", "BeginEvent", nameof(Postfix_EventSynchronizer_BeginEvent));
        TryPatch(harmony, sync + "EventSynchronizer", "GetChosenOption", nameof(Postfix_GetChosenOption));
        TryPatch(harmony, sync + "MerchantSynchronizer", "OnMerchantEntered", nameof(Postfix_MerchantSynchronizer_OnMerchantEntered));
        TryPatch(harmony, "MegaCrit.Sts2.Core.Entities.Merchant.MerchantEntry", "OnTryPurchaseUnsynchronized",
            nameof(Postfix_Purchase), nameof(Prefix_Purchase));
        TryPatch(harmony, sync + "MerchantSynchronizer", "OnMerchantExited", nameof(Postfix_MerchantSynchronizer_OnMerchantExited));
        TryPatch(harmony, sync + "RestSiteSynchronizer", "BeginRestSite", nameof(Postfix_RestSiteSynchronizer_BeginRestSite));

        const string rewards = sync + "RewardsSetSynchronizer";
        TryPatch(harmony, rewards, "BeginRewardsSet", prefix: nameof(Prefix_BeginRewardsSet));
        // The remote (Player, int) overload delegates to (RewardsSetState, Reward). Record once.
        TryPatch(harmony, rewards, "SelectRewardForPlayer", nameof(Postfix_SelectReward),
            nameof(Prefix_SelectReward), typeof(Task<bool>));
        TryPatch(harmony, rewards, "SkipRewardsSet", prefix: nameof(Prefix_SkipRewardsSet));
        TryPatch(harmony, "MegaCrit.Sts2.Core.Rewards.CardReward", "Reroll", nameof(Postfix_Reroll));
        TryPatch(harmony, "MegaCrit.Sts2.Core.Commands.CardSelectCmd", "LogChoice", nameof(Postfix_CardSelectCmd_LogChoice));
    }

    private static void TryPatch(Harmony harmony, string typeName, string methodName,
        string? postfix = null, string? prefix = null, Type? returnType = null)
    {
        static HarmonyMethod? Observer(string? name) => name == null ? null : new HarmonyMethod(
            typeof(RecorderMod).GetMethod(name, BindingFlags.NonPublic | BindingFlags.Static)!);

        try
        {
            Type target = FindType(typeName) ?? throw new TypeLoadException(typeName);
            int count = 0;
            foreach (MethodInfo method in target.GetMethods(BindingFlags.Instance | BindingFlags.Static |
                         BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
            {
                if (method.Name != methodName || method.IsAbstract || method.IsGenericMethodDefinition ||
                    (returnType != null && method.ReturnType != returnType))
                {
                    continue;
                }
                harmony.Patch(method, prefix: Observer(prefix), postfix: Observer(postfix));
                count++;
            }
            if (count == 0)
            {
                Log.Warn($"[Sts2StateRecorder] Missing recording hook: {typeName}.{methodName}");
            }
        }
        catch (Exception ex)
        {
            Log.Warn($"[Sts2StateRecorder] Could not patch {typeName}.{methodName}: {ex.Message}");
        }
    }

    private static void Postfix_ReserveChoiceId(object player, uint __result)
    {
        _session?.RecordEvent("player_choice_reserved", new JsonObject
        {
            ["player_net_id"] = NetIdOf(player),
            ["choice_id"] = __result
        });
    }

    private static void Prefix_PauseAction(object action, object options)
    {
        Enum flags = (Enum)options;
        _session?.RecordEvent("action_paused_for_player_choice", new JsonObject
        {
            ["action"] = StateSnapshotExtractor.ExtractGameAction(action),
            ["options"] = flags.ToString(),
            ["cancel_play_card_actions"] = flags.HasFlag((Enum)Enum.Parse(flags.GetType(), "CancelPlayCardActions"))
        });
        _session?.SetActiveAction(null);
    }

    private static void Postfix_RunManager_InitializeShared(object? __instance)
    {
        TryBindGlobalSingletonEvents();
        BindPerRunSynchronizers(__instance);
    }

    private static void Postfix_RunManager_InitializeRunLobby(object? __instance)
    {
        BindPerRunSynchronizers(__instance);
    }

    private static void Postfix_RunManager_InitializeNewRun(object? __instance)
    {
        TryBindGlobalSingletonEvents();
        BindPerRunSynchronizers(__instance);
        object? runState = StateSnapshotExtractor.GetRunState(__instance);
        _session?.StartNewRunFile(runState);
        _session?.RecordEvent(
            eventKind: "run_initialized_new",
            includeFullState: true,
            includeCanonicalSave: true,
            drainHistoryFirst: false);
    }

    private static void Postfix_RunManager_InitializeSavedRun(object? __instance)
    {
        TryBindGlobalSingletonEvents();
        BindPerRunSynchronizers(__instance);
        object? runState = StateSnapshotExtractor.GetRunState(__instance);
        _session?.StartNewRunFile(runState);
        _session?.RecordEvent(
            eventKind: "run_initialized_from_save",
            includeFullState: true,
            includeCanonicalSave: true,
            drainHistoryFirst: false);
    }

    private static void Postfix_RunManager_OnEnded(bool isVictory)
    {
        _session?.RecordEvent("run_ended", new JsonObject { ["is_victory"] = isVictory }, includeCanonicalSave: true);
    }

    private static void Prefix_RunManager_CleanUp()
    {
        // CleanUp clears State. Capture it before teardown and ignore late callbacks.
        _session?.RecordEvent("run_cleanup", includeCanonicalSave: true);
        _session?.Dispose();
    }

    private static void Postfix_EventSynchronizer_BeginEvent(object? __instance)
    {
        object? canonicalEvent = GetMember(__instance, "_canonicalEvent");
        JsonObject payload = new()
        {
            ["event_id"] = FormatModelId(canonicalEvent),
            ["is_shared"] = GetBool(canonicalEvent, "IsShared")
        };

        JsonArray playerEventsArr = new();
        if (GetMember(__instance, "Events") is IEnumerable events)
        {
            foreach (object? ev in events)
            {
                if (ev != null)
                {
                    JsonArray optsArr = new();
                    if (GetMember(ev, "CurrentOptions") is IEnumerable opts)
                    {
                        int optIdx = 0;
                        foreach (object? opt in opts)
                        {
                            if (opt != null)
                            {
                                optsArr.Add(new JsonObject
                                {
                                    ["index"] = optIdx++,
                                    ["text_key"] = GetString(opt, "TextKey"),
                                    ["relic_id"] = FormatModelId(GetMember(opt, "Relic")),
                                    ["is_locked"] = GetBool(opt, "IsLocked"),
                                    ["was_chosen"] = GetBool(opt, "WasChosen")
                                });
                            }
                        }
                    }
                    playerEventsArr.Add(new JsonObject
                    {
                        ["owner_net_id"] = GetULong(GetMember(ev, "Owner"), "NetId")?.ToString(CultureInfo.InvariantCulture),
                        ["event_id"] = FormatModelId(ev),
                        ["is_finished"] = GetBool(ev, "IsFinished"),
                        ["options"] = optsArr
                    });
                }
            }
        }
        payload["player_events"] = playerEventsArr;

        _session?.RecordEvent(
            eventKind: "event_began",
            payload: payload,
            includeFullState: true,
            includeCanonicalSave: false);
    }

    private static void Postfix_GetChosenOption(object __instance, object player, object eventModel, int optionIndex, object __result)
    {
        JsonObject payload = new()
        {
            ["event_id"] = FormatModelId(eventModel),
            ["player_net_id"] = NetIdOf(player),
            ["text_key"] = GetString(__result, "TextKey"),
            ["relic_id"] = FormatModelId(GetMember(__result, "Relic")),
            ["chosen_option_index"] = optionIndex,
            ["page_index"] = GetUInt(__instance, "_pageIndex")
        };
        _session?.RecordEvent(
            eventKind: "event_option_chosen",
            payload: payload,
            includeFullState: true,
            includeCanonicalSave: true);
    }

    private static void Postfix_MerchantSynchronizer_OnMerchantEntered(object? __instance)
    {
        JsonObject payload = new()
        {
            ["inventories"] = RunDecisionExtractor.Inventories(__instance)
        };
        _session?.RecordEvent(
            eventKind: "merchant_entered",
            payload: payload,
            includeFullState: true,
            includeCanonicalSave: false);
    }

    private static void Prefix_Purchase(object __instance, bool ignoreCost, out JsonObject __state)
    {
        __state = new JsonObject
        {
            ["player_net_id"] = NetIdOf(GetMember(__instance, "Player")),
            ["purchased_entry_id"] = GetUInt(__instance, "Id"),
            ["ignore_cost"] = ignoreCost,
            ["entry_before"] = RunDecisionExtractor.MerchantEntry(__instance)
        };
    }

    private static void Postfix_Purchase(object __instance, JsonObject __state, Task<bool> __result)
    {
        _ = ObserveResult(__result, success =>
        {
            __state["success"] = success;
            __state["entry_after"] = RunDecisionExtractor.MerchantEntry(__instance);
            _session?.RecordEvent(success ? "merchant_entry_purchased" : "merchant_purchase_failed",
                __state, includeCanonicalSave: success);
        });
    }

    private static void Postfix_MerchantSynchronizer_OnMerchantExited()
    {
        _session?.RecordEvent(
            eventKind: "merchant_exited",
            includeFullState: true,
            includeCanonicalSave: true);
    }

    private static void Postfix_RestSiteSynchronizer_BeginRestSite(object? __instance)
    {
        JsonObject payload = new()
        {
            ["rest_sites"] = RunDecisionExtractor.RestSites(__instance)
        };
        _session?.RecordEvent(
            eventKind: "rest_site_began",
            payload: payload,
            includeFullState: true);
    }

    private static void Prefix_BeginRewardsSet(object __instance, object set)
    {
        // BeginRewardsSet assigns nextId and then replays buffered remote choices synchronously.
        // Capture before any of those choices can remove cards or pop the entire set.
        JsonObject payload = RunDecisionExtractor.RewardSet(set);
        object? collection = GetMember(__instance, "_playerCollection");
        object? player = GetMember(set, "Player");
        int? slot = (GetMember(collection, "Players") as IList)?.IndexOf(player);
        payload["set_id"] = slot is >= 0 && GetMember(__instance, "_rewardStates") is IList states &&
            slot < states.Count ? GetInt(states[slot.Value], "nextId") : null;
        payload["reward_states"] = RunDecisionExtractor.RewardStates(__instance);
        _session?.RecordEvent("rewards_set_began", payload);
    }

    private static void Prefix_SelectReward(object __instance, object setState, object reward)
    {
        object? set = GetMember(setState, "set");
        _session?.RecordEvent("reward_selected", new JsonObject
        {
            ["player_net_id"] = NetIdOf(GetMember(reward, "Player")),
            ["set_id"] = GetInt(set, "Id"),
            ["set_instance_id"] = InstanceIdOf(set),
            ["reward_index"] = (GetMember(set, "Rewards") as IList)?.IndexOf(reward),
            ["reward_states"] = RunDecisionExtractor.RewardStates(__instance),
            ["reward"] = RunDecisionExtractor.Reward(reward)
        });
    }

    private static void Postfix_SelectReward(object __instance, object setState, object reward, Task<bool> __result)
    {
        _ = ObserveResult(__result, success =>
        {
            object? set = GetMember(setState, "set");
            _session?.RecordEvent("reward_resolved", new JsonObject
            {
                ["player_net_id"] = NetIdOf(GetMember(reward, "Player")),
                ["set_id"] = GetInt(set, "Id"),
                ["set_instance_id"] = InstanceIdOf(set),
                ["success"] = success,
                ["reward"] = RunDecisionExtractor.Reward(reward),
                ["reward_states"] = RunDecisionExtractor.RewardStates(__instance)
            }, includeCanonicalSave: true);
        });
    }

    // A Harmony postfix sees the Task, not the purchase/selection outcome. Observe the original
    // task on the game's context without replacing it or making the game await the recorder.
    private static async Task ObserveResult(Task<bool> task, Action<bool> record)
    {
        string? path = _session?.CurrentFilePath;
        if (path == null)
        {
            return;
        }
        try
        {
            bool success = await task;
            if (_session?.CurrentFilePath == path)
            {
                record(success);
            }
        }
        catch (Exception ex)
        {
            Log.Warn($"[Sts2StateRecorder] Could not observe decision result: {ex.Message}");
        }
    }

    private static void Prefix_SkipRewardsSet(object setState)
    {
        _session?.RecordEvent("rewards_set_skipped", RunDecisionExtractor.RewardSet(GetMember(setState, "set")),
            includeCanonicalSave: true);
    }

    private static void Postfix_Reroll(object __instance)
    {
        JsonObject payload = RunDecisionExtractor.Reward(__instance);
        payload["player_net_id"] = NetIdOf(GetMember(__instance, "Player"));
        _session?.RecordEvent("card_reward_rerolled", payload);
    }

    private static void Postfix_CardSelectCmd_LogChoice(object player, IEnumerable? cards)
    {
        JsonArray chosenArr = new();
        if (cards != null)
        {
            int idx = 0;
            foreach (object? card in cards)
            {
                if (card != null)
                {
                    chosenArr.Add(StateSnapshotExtractor.ExtractCardState(card, idx++, inCombat: true));
                }
            }
        }
        JsonObject payload = new()
        {
            ["player_net_id"] = NetIdOf(player),
            ["chosen_cards"] = chosenArr
        };
        _session?.RecordEvent(
            eventKind: "card_select_cmd_choice",
            payload: payload,
            includeFullState: true);
    }
}
