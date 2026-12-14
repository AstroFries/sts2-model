/-
  Minimal Simulator CLI (`lake exe sts2sim`).
  `--inspect` and `--export-sample-trace` use wire schema v1.
  Native save audits (`--audit-run-history`, `--audit-act-map`) are read-only.
-/
import Sts2Model
import Sts2Sim.RunHistoryAudit
import Sts2Sim.ActMapAudit
import Sts2Sim.SampleTrace

open Sts2Model.Core
open Sts2Model.Model
open Sts2Model.Combat
open Sts2Model.Content
open Sts2Model.Replay

private structure InspectOpts where
  seekStep : Option Nat := none
  viewerId : Option PlayerId := none
  doVerify : Bool := false
  approximate : Bool := false

private def parseInspectOpts (args : List String) (acc : InspectOpts := {}) : Except String InspectOpts :=
  match args with
  | [] => .ok acc
  | "--verify" :: rest => parseInspectOpts rest { acc with doVerify := true }
  | "--approximate" :: rest => parseInspectOpts rest { acc with approximate := true }
  | "--seek" :: kStr :: rest =>
      match kStr.toNat? with
      | some k => parseInspectOpts rest { acc with seekStep := some k }
      | none   => .error s!"Invalid --seek step: {kStr}"
  | "--viewer" :: vStr :: rest =>
      match vStr.toNat? with
      | some v => parseInspectOpts rest { acc with viewerId := some v }
      | none   => .error s!"Invalid --viewer playerId: {vStr}"
  | flag :: _ => .error s!"Unknown --inspect option: {flag}"

private def runInspectCommand (tracePath : String) (optArgs : List String) : IO UInt32 := do
  match parseInspectOpts optArgs with
  | .error e =>
      IO.eprintln s!"Error: {e}"
      return 2
  | .ok opts =>
      if opts.approximate && opts.doVerify then
        IO.eprintln "Error: --approximate cannot be used with --verify"
        return 2
      let env := if opts.approximate then exploratoryVanillaEffectEnv else vanillaEffectEnv
      let raw ← IO.FS.readFile tracePath
      match parseTraceJson raw with
      | .error e =>
          IO.eprintln s!"Trace JSON parse error: {e}"
          return 1
      | .ok bundle =>
          match decodeArchiveBundle env bundle with
          | .error e =>
              IO.eprintln s!"Trace bundle decode error: {e}"
              return 1
          | .ok baseArch =>
              let arch := match opts.viewerId with
                | some v => switchViewer baseArch v
                | none   => baseArch
              let checkedStep := if opts.doVerify then arch.events.length
                else opts.seekStep.getD arch.events.length
              if let some err := (seek env arch checkedStep).actionError then
                IO.eprintln err
                return 1
              let mut exitCode : UInt32 := 0
              if opts.doVerify then
                let audit := verifyTraceChecksums env arch bundle.expectedChecksums
                IO.println s!"ChecksumsVerified={audit.allMatched} (checked={audit.totalChecked}, mismatches={audit.mismatches.length})"
                if !audit.allMatched then
                  for m in audit.mismatches do
                    IO.eprintln s!"  Checksum mismatch at step #{m.eventIndex}: expected={m.expected}, actual={m.actual}"
                  exitCode := 1
              match opts.seekStep with
              | some k => IO.println (inspectArchiveStep env arch k)
              | none   => IO.println (formatTimelineSummary env arch)
              return exitCode

private def auditCardPrograms : IO UInt32 := do
  let mut complete := 0
  let mut missing := 0
  for defn in allCardDefs do
    let card : CardInstance :=
      { defn.instantiate 0 0 with isCanonical := false }
    let base := (vanillaCardEffect card).isSome
    let upgraded := (vanillaCardEffect { card with upgradeLevel := 1 }).isSome
    if base && upgraded then
      complete := complete + 1
    else
      missing := missing + 1
      IO.println s!"{defn.id}\t{if !base && !upgraded then "both" else if !base then "base" else "upgraded"}"
  IO.println s!"OnPlay: {complete}/{complete + missing} with both variants; {missing} missing"
  return 0

open Lean in
private def seededStartJson (run : SeededRun) : Json :=
  let ids := fun (xs : List ModelId) => toJson (xs.map (·.entry))
  let bag := fun (b : Sts2Model.Run.RelicGrabBag) =>
    Json.mkObj [("common", ids b.common), ("uncommon", ids b.uncommon), ("rare", ids b.rare),
                ("shop", ids b.shop), ("event", ids b.event), ("ancient", ids b.ancient)]
  let act := fun (a : SeededAct) =>
    Json.mkObj [("id", toJson a.id), ("ancient", toJson a.rooms.ancient), ("boss", toJson a.rooms.boss),
                ("normal", toJson a.rooms.normalEncounters), ("elite", toJson a.rooms.eliteEncounters),
                ("events", toJson a.rooms.events)]
  Json.mkObj [("profile", "solo-a0-all-unlocked-discovered"), ("seed", toJson run.stringSeed),
              ("seed_u64", toJson (toString run.rngSet.seed)), ("upfront_counter", toJson run.rngSet.upfront.counter),
              ("character", toJson run.player.characterId.entry), ("hp", toJson run.startingHp),
              ("gold", toJson run.player.gold), ("deck", ids (run.player.deck.map (·.modelId))),
              ("relics", ids (run.player.relics.map (·.modelId))), ("shared_bag", bag run.sharedBag),
              ("personal_bag", bag run.personalBag), ("acts", toJson [act run.first, act run.second, act run.third])]

private def usage : String :=
  String.intercalate "\n"
    [ "Usage: sts2sim <command>"
    , "  --audit-card-programs"
    , "  --seeded-start <seed> <character>  (solo A0, all unlocked and discovered)"
    , "  --export-sample-trace <out.json>"
    , "  --inspect <trace.json> [--verify] [--seek N] [--viewer P] [--approximate]"
    , "  --audit-run-history <history.run>"
    , "  --audit-act-map <current_run.save>"
    , "(Run `lake test` for the Lean regression test suite.)" ]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--audit-card-programs"] => auditCardPrograms
  | ["--seeded-start", seed, character] =>
      match prepareSeededRun seed character with
      | .ok run =>
          IO.println (seededStartJson run).pretty
          return 0
      | .error message =>
          IO.eprintln message
          return 2
  | ["--export-sample-trace", outPath] =>
      IO.FS.writeFile outPath (serializeTraceJson Sts2Sim.SampleTrace.sampleTraceBundle true)
      IO.println s!"Exported sample trace bundle (schemaVersion={traceSchemaVersion}) to {outPath}"
      return 0
  | "--inspect" :: tracePath :: rest =>
      runInspectCommand tracePath rest
  | ["--audit-run-history", path] =>
      Sts2Sim.RunHistoryAudit.run path
  | ["--audit-act-map", path] =>
      Sts2Sim.ActMapAudit.run path
  | ["--help"] | ["-h"] | [] =>
      IO.println usage
      return 0
  | _ =>
      IO.eprintln usage
      return 2
