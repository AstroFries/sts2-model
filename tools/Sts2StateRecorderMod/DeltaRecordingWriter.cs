using System.Buffers;
using System.Buffers.Binary;
using System.IO.Compression;
using System.Security.Cryptography;
using System.Text.Json;

namespace Sts2StateRecorder;

// One independent gzip member per event. Keyframes contain the original JSON line.
// Deltas are [codec, seq, byteLength, sha256, ...base64 literals or [offset,length] copies].
// Offsets refer to the preceding reconstructed UTF-8 line, including its LF.
internal sealed class DeltaRecordingWriter
{
    private const int Block = 64;
    private readonly int[] _offsets = new int[16384];
    private readonly ArrayBufferWriter<byte> _patch = new();
    private ArrayBufferWriter<byte> _previous = new(65536);

    // Sample both ends of each block. Collisions only affect compression: every copy is verified.
    private static int Bucket(ReadOnlySpan<byte> bytes)
    {
        ulong a = BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        ulong b = BinaryPrimitives.ReadUInt64LittleEndian(bytes[(Block - 8)..]);
        return (int)(unchecked((a ^ b) * 0x9e3779b97f4a7c15UL) >> 50);
    }

    internal void Write(Stream output, ref ArrayBufferWriter<byte> line, ulong seq, bool combatSetup)
    {
        ReadOnlySpan<byte> frame = line.WrittenSpan;
        if ((seq - 1) % 128 != 0 && !combatSetup && _previous.WrittenCount >= Block)
        {
            MakePatch(_previous.WrittenSpan, frame, seq);
            if (_patch.WrittenCount < frame.Length)
            {
                frame = _patch.WrittenSpan;
            }
        }
        using (var member = new GZipStream(output, CompressionLevel.Fastest, leaveOpen: true))
        {
            member.Write(frame);
        }
        output.Flush();
        (_previous, line) = (line, _previous);
    }

    private void MakePatch(ReadOnlySpan<byte> previous, ReadOnlySpan<byte> line, ulong seq)
    {
        Array.Clear(_offsets);
        for (int i = 0; i <= previous.Length - Block; i += Block)
        {
            _offsets[Bucket(previous[i..])] = i;
        }

        _patch.ResetWrittenCount();
        using var json = new Utf8JsonWriter(_patch);
        json.WriteStartArray();
        json.WriteStringValue("sts2.delta.v1");
        json.WriteNumberValue(seq);
        json.WriteNumberValue(line.Length);
        Span<byte> digest = stackalloc byte[SHA256.HashSizeInBytes];
        SHA256.HashData(line, digest);
        json.WriteStringValue(Convert.ToHexStringLower(digest));
        int literal = 0;
        for (int cursor = 0; cursor <= line.Length - Block;)
        {
            int offset = _offsets[Bucket(line[cursor..])];
            int length = line[cursor..].CommonPrefixLength(previous[offset..]);
            if (length < Block)
            {
                cursor++;
                continue;
            }
            // Extend back to the actual change, rather than spelling out a partial block.
            while (cursor > literal && offset > 0 && line[cursor - 1] == previous[offset - 1])
            {
                cursor--;
                offset--;
                length++;
            }
            if (cursor > literal)
            {
                json.WriteBase64StringValue(line[literal..cursor]);
            }
            json.WriteStartArray();
            json.WriteNumberValue(offset);
            json.WriteNumberValue(length);
            json.WriteEndArray();
            cursor += length;
            literal = cursor;
        }
        if (literal < line.Length)
        {
            json.WriteBase64StringValue(line[literal..]);
        }
        json.WriteEndArray();
        json.Flush();
        _patch.GetSpan(1)[0] = (byte)'\n';
        _patch.Advance(1);
    }
}
