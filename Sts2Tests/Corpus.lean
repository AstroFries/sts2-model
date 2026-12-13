/-
  Pure Lean golden-vector corpus runner (`Sts2Tests/Data/*.tsv`).
  Replaces the external Python regression driver.
-/
import Std.Data.HashMap
import Sts2Tests.VectorEval

namespace Sts2Tests.Corpus

structure CorpusSpec where
  domain : String
  path : System.FilePath
  expectedTotal : Nat
  expectedFamilies : List (String × Nat)
  deriving Repr

def splitFirstTab (line : String) : Option (String × String) :=
  match line.splitOn "\t" with
  | expected :: first :: rest => some (expected, String.intercalate "\t" (first :: rest))
  | _ => none

def parseCorpusLines (content : String) : List String :=
  if content.isEmpty then []
  else
    let lines := content.splitOn "\n"
    if lines.getLast? == some "" then lines.dropLast else lines

def runCorpusSpec (spec : CorpusSpec) : IO (Bool × Nat × Nat) := do
  unless (← spec.path.pathExists) do
    IO.println s!"[FAIL] corpus_{spec.domain}: missing corpus file {spec.path}"
    return (false, 0, 0)
  let content ← IO.FS.readFile spec.path
  let lines := parseCorpusLines content
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  let mut counts : Std.HashMap String Nat := {}
  let mut idx : Nat := 0
  for line in lines do
    match splitFirstTab line with
    | none =>
        failed := failed + 1
        if failed ≤ 10 then
          IO.println s!"[FAIL] corpus_{spec.domain} #{idx}: malformed line (missing tab)"
    | some (expected, input) =>
        let fam := (input.splitOn "\t").headD ""
        counts := counts.insert fam (counts.getD fam 0 + 1)
        let actual := Sts2Tests.VectorEval.evalLine input
        if actual == expected then
          passed := passed + 1
        else
          failed := failed + 1
          if failed ≤ 10 then
            IO.println s!"[FAIL] corpus_{spec.domain} #{idx} ({fam}): expected={expected} actual={actual}"
    idx := idx + 1
  let mut countMismatch := lines.length != spec.expectedTotal
  if lines.length != spec.expectedTotal then
    IO.println s!"[FAIL] corpus_{spec.domain}: expected {spec.expectedTotal} lines, got {lines.length}"
  for (fam, expCount) in spec.expectedFamilies do
    let got := counts.getD fam 0
    if got != expCount then
      countMismatch := true
      IO.println s!"[FAIL] corpus_{spec.domain}: family {fam} expected {expCount}, got {got}"
  for (fam, _) in counts.toList do
    if !spec.expectedFamilies.any (·.1 == fam) then
      countMismatch := true
      IO.println s!"[FAIL] corpus_{spec.domain}: unexpected family {fam}"
  let ok := failed == 0 && !countMismatch
  if ok then
    IO.println s!"[PASS] corpus_{spec.domain} ({passed}/{lines.length} vectors)"
  else
    IO.println s!"[FAIL] corpus_{spec.domain} ({passed}/{lines.length} vectors, failed={failed})"
  return (ok, passed, lines.length)

def coreCorpus : CorpusSpec :=
  { domain := "core"
  , path := "Sts2Tests/Data/core.tsv"
  , expectedTotal := 310
  , expectedFamilies :=
      [ ("RNG_SEQ", 60), ("RNG_SHUFFLE", 65), ("RARITY_ODDS", 80), ("MOD_SORT", 45), ("QUEUE_SET", 60) ] }

def combatCorpus : CorpusSpec :=
  { domain := "combat"
  , path := "Sts2Tests/Data/combat.tsv"
  , expectedTotal := 1049
  , expectedFamilies :=
      [ ("DMG_PIPE", 100), ("BLK_PIPE", 60), ("CREATURE_DMG", 100), ("POWER_STACK", 80)
      , ("CARD_COST", 80), ("TURN_LIFECYCLE", 144), ("HAND_DRAW", 71), ("ATTACK_TRACE", 39)
      , ("ARROW_TRACE", 375) ] }

def cardsCorpus : CorpusSpec :=
  { domain := "cards"
  , path := "Sts2Tests/Data/cards.tsv"
  , expectedTotal := 834
  , expectedFamilies := [("TIER2_EFFECTS", 86), ("TIER2_CARD", 748)] }

def replayCorpus : CorpusSpec :=
  { domain := "replay"
  , path := "Sts2Tests/Data/replay.tsv"
  , expectedTotal := 151
  , expectedFamilies := [("TIMELINE_SEEK", 60), ("TRACE_JSON", 91)] }

def runCorpus : CorpusSpec :=
  { domain := "run"
  , path := "Sts2Tests/Data/run.tsv"
  , expectedTotal := 117
  , expectedFamilies := [("EXPEDITION", 117)] }

def allCorpora : List CorpusSpec :=
  [coreCorpus, combatCorpus, cardsCorpus, replayCorpus, runCorpus]

end Sts2Tests.Corpus
