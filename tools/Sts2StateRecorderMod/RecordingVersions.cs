using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Nodes;
using MegaCrit.Sts2.Core.Logging;

namespace Sts2StateRecorder;

internal static class RecordingVersions
{
    // The game assembly is fixed for the process. Hash it once, not on every event or reload.
    private static readonly Lazy<JsonObject> Metadata = new(() => Capture(ReflectionAccessor.FindSts2Assembly()));

    internal static JsonNode ForSession() => Metadata.Value.DeepClone();

    private static JsonObject Capture(Assembly? game)
    {
        var build = typeof(RecordingVersions).Assembly.GetCustomAttributes<AssemblyMetadataAttribute>()
            .ToDictionary(a => a.Key, a => a.Value);
        JsonObject model = new()
        {
            ["version"] = build["ModelVersion"],
            ["git_commit"] = build.GetValueOrDefault("ModelCommit"),
            ["game_version"] = build["GameVersion"],
            ["game_commit"] = build["GameCommit"],
            ["assembly_mvid"] = build["GameMvid"],
            ["assembly_sha256"] = build["GameSha256"]
        };

        string? dll = game?.Location;
        string? mvid = game?.ManifestModule.ModuleVersionId.ToString("D");
        string? sha = null;
        string? version = null;
        string? commit = null;
        uint? hash = null;
        if (!string.IsNullOrEmpty(dll))
        {
            try
            {
                using FileStream stream = File.OpenRead(dll);
                sha = Convert.ToHexStringLower(SHA256.HashData(stream));
            }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
            {
                Log.Warn($"[Sts2StateRecorder] Cannot hash sts2.dll: {ex.Message}");
            }
        }

        // release_info.json lives one level above data_sts2_<platform>, not next to the mod.
        string dataDir = string.IsNullOrEmpty(dll) ? AppContext.BaseDirectory : Path.GetDirectoryName(dll)!;
        string releasePath = Path.Combine(dataDir, "..", "release_info.json");
        try
        {
            using FileStream stream = File.OpenRead(releasePath);
            using JsonDocument release = JsonDocument.Parse(stream);
            var root = release.RootElement;
            if (root.ValueKind == JsonValueKind.Object)
            {
                if (root.TryGetProperty("version", out var v) && v.ValueKind == JsonValueKind.String)
                    version = v.GetString();
                if (root.TryGetProperty("commit", out var c) && c.ValueKind == JsonValueKind.String)
                    commit = c.GetString();
                if (root.TryGetProperty("main_assembly_hash", out var h) && h.ValueKind == JsonValueKind.Number && h.TryGetUInt32(out uint value))
                    hash = value;
            }
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or JsonException)
        {
            Log.Warn($"[Sts2StateRecorder] Cannot read release_info.json: {ex.Message}");
        }

        return new JsonObject
        {
            ["recorder_version"] = build["RecorderVersion"],
            ["rng_audit"] = RngAudit.Status,
            ["model"] = model,
            ["runtime"] = new JsonObject
            {
                ["game_version"] = version,
                ["game_commit"] = commit,
                ["main_assembly_hash"] = hash,
                ["assembly_mvid"] = mvid,
                ["assembly_sha256"] = sha
            },
            ["version_match"] = version == null || commit == null ? null :
                version == build["GameVersion"] && commit == build["GameCommit"],
            ["assembly_match"] = mvid == null || sha == null ? null :
                mvid == build["GameMvid"] && sha == build["GameSha256"]
        };
    }
}
