using System.Collections;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text.Json.Nodes;
using HarmonyLib;
using MegaCrit.Sts2.Core.Logging;
using static Sts2StateRecorder.ReflectionAccessor;

namespace Sts2StateRecorder;

/// <summary>Observe the Rng overloads which advance _counter, not wrappers or MegaRandom internals.</summary>
internal static class RngAudit
{
    private const string Core = "MegaCrit.Sts2.Core.";
    private static readonly ConditionalWeakTable<object, StreamInfo> Streams = new();
    private static readonly Dictionary<MethodBase, string[]> Parameters = new();
    private static int _nextStreamId;
    internal static string Status { get; private set; } = "off";

    private sealed record StreamInfo(string Scope, string Name, string? Player = null, uint? CombatId = null)
    {
        public int Id { get; } = Interlocked.Increment(ref _nextStreamId);
    }

    internal static void Install(Harmony harmony)
    {
        Status = "enabled";
        // NextItem, WeightedNextItem, Gaussian draws and the other overloads delegate to these.
        // Patching the wrappers too would double count, or require enumerating user-provided inputs.
        const string rng = "Random.Rng";
        Patch(rng, "NextBool", [], nameof(AfterDraw));
        Patch(rng, "NextInt", [typeof(int)], nameof(AfterDraw));
        Patch(rng, "NextInt", [typeof(int), typeof(int)], nameof(AfterDraw));
        Patch(rng, "NextUnsignedInt", [typeof(uint), typeof(uint)], nameof(AfterDraw));
        Patch(rng, "NextUnsignedLong", [], nameof(AfterDraw));
        Patch(rng, "NextUnsignedLong", [typeof(ulong), typeof(ulong)], nameof(AfterDraw));
        Patch(rng, "NextFloat", [typeof(float), typeof(float)], nameof(AfterDraw));
        Patch(rng, "NextDouble", [], nameof(AfterDraw));
        Patch(rng, "NextDouble", [typeof(double), typeof(double)], nameof(AfterDraw));
        Patch(rng, ".ctor", [typeof(ulong), typeof(string)], nameof(NamedStream));
        Patch(rng, ".ctor", [FindType(Core + "Entities.Players.Player")!, FindType(Core + "Models.ModelId")!, typeof(ulong)],
            nameof(PlayerModelStream));
        Patch("Runs.RunRngSet", "GetRng", null, nameof(FromSet));
        Patch("Random.PlayerRngSet", "GetRng", null, nameof(FromSet));
        Patch("Models.MonsterModel", "get_Rng", [], nameof(FromModel));
        Patch("Models.EncounterModel", "get_Rng", [], nameof(FromModel));
        Patch("Models.EventModel", "get_Rng", [], nameof(FromModel));

        static HarmonyMethod Observer(string name) => new(typeof(RngAudit).GetMethod(name,
            BindingFlags.NonPublic | BindingFlags.Static)!);

        void Patch(string owner, string name, Type[]? types, string postfix)
        {
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
            try
            {
                Type type = FindType(Core + owner) ?? throw new TypeLoadException(owner);
                MethodBase? method = name == ".ctor" ? type.GetConstructor(flags, types!) :
                    types == null ? type.GetMethod(name, flags) : type.GetMethod(name, flags, types);
                if (method == null)
                    throw new MissingMethodException(owner, name);
                HarmonyMethod? prefix = null;
                if (postfix == nameof(AfterDraw))
                {
                    Parameters.Add(method, method.GetParameters().Select(p => p.Name!).ToArray());
                    prefix = Observer(nameof(BeforeDraw));
                }
                harmony.Patch(method, prefix: prefix, postfix: Observer(postfix));
            }
            catch (Exception ex)
            {
                Status = "partial";
                Log.Warn($"[Sts2StateRecorder] Could not audit {owner}.{name}: {ex.Message}");
            }
        }
    }

    internal static void BeginRun(object? run)
    {
        // Saved games replace individual Rng objects. Bind by reference, never by seed or counter.
        // Keep weak bindings for synchronizers and map streams constructed before the file opened.
        if (GetStaticMember(Core + "Random.Rng", "<Chaotic>k__BackingField") is object chaotic)
            Streams.AddOrUpdate(chaotic, new StreamInfo("global", "Chaotic"));
        BindSet(GetMember(run, "Rng"), "run", null);
        if (GetMember(run, "Players") is IEnumerable players)
        {
            foreach (object player in players)
                BindSet(GetMember(player, "PlayerRng"), "player", NetIdOf(player));
        }

        static void BindSet(object? set, string scope, string? owner)
        {
            if (GetMember(set, "_rngs") is not IDictionary rngs) return;
            foreach (DictionaryEntry entry in rngs)
                Streams.AddOrUpdate(entry.Value!, new StreamInfo(scope, entry.Key.ToString()!, owner));
        }
    }

    private static void NamedStream(object __instance, string __1) =>
        Streams.AddOrUpdate(__instance, new StreamInfo("named", __1));

    private static void PlayerModelStream(object __instance, object __0, object __1) =>
        Streams.AddOrUpdate(__instance, new StreamInfo("player_model", __1.ToString()!, NetIdOf(__0)));

    // Also label streams acquired after the initial binding, e.g. from newly created sets.
    private static void FromSet(object __instance, object __0, object __result)
    {
        if (!Streams.TryGetValue(__result, out StreamInfo? existing) || existing.Scope == "named")
            Streams.AddOrUpdate(__result, new StreamInfo(__instance.GetType().Name == "RunRngSet" ? "run" : "player", __0.ToString()!));
    }

    private static void FromModel(object __instance, MethodBase __originalMethod, object? __result)
    {
        if (__result == null || Streams.TryGetValue(__result, out _)) return;
        string scope = __originalMethod.DeclaringType!.Name switch
        {
            "MonsterModel" => "monster",
            "EncounterModel" => "encounter",
            _ => "event"
        };
        Streams.TryAdd(__result, new StreamInfo(scope, FormatModelId(__instance) ?? __instance.GetType().Name,
            CombatId: GetUInt(GetMember(__instance, "Creature"), "CombatId")));
    }

    // Harmony injects the field named _counter by value and provides per-invocation __state.
    private static void BeforeDraw(int ____counter, out int __state) => __state = ____counter;

    private static void AfterDraw(object __instance, MethodBase __originalMethod, int ____counter,
        int __state, object[] __args, object __result)
    {
        RecorderSession? session = RecorderMod.Session;
        if (__state == ____counter || session == null || !session.CanAuditRng) return;

        StreamInfo stream = Streams.GetValue(__instance, static _ => new StreamInfo("local", "Unbound"));
        JsonObject parameters = new();
        string[] names = Parameters[__originalMethod];
        for (int i = 0; i < names.Length; i++)
            parameters[names[i]] = ConvertArbitraryValueToJson(__args[i]);
        JsonObject payload = new()
        {
            ["scope"] = stream.Scope,
            ["stream"] = stream.Name,
            ["stream_id"] = stream.Id,
            ["before"] = __state,
            ["after"] = ____counter,
            ["operation"] = __originalMethod.Name,
            ["parameters"] = parameters,
            ["result"] = ConvertArbitraryValueToJson(__result)
        };
        if (__result is float f) payload["result_f32_bits"] = BitConverter.SingleToUInt32Bits(f);
        if (stream.Player != null) payload["player_net_id"] = stream.Player;
        if (stream.CombatId != null) payload["combat_id"] = stream.CombatId;
        session.RecordEvent("rng_consumed", payload, includeFullState: false, drainHistoryFirst: false);
    }
}
