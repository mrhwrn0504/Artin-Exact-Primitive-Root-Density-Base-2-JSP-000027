/-
Kernel replay of a complete dependency closure, bound to exact SHA-256 source stamps.
-/
import ArtinTools.Hash
import ArtinTools.Graph
import Std.Data.HashMap
import Std.Data.HashSet

open System ArtinTools

private structure ReplayOpts where
  checkOnly : Bool := false
  cachedOnly : Bool := false
  roots : Array String := #[]

private def parseReplayArgs (args : List String) : Except String ReplayOpts := do
  let clean := match args with | "--" :: rest => rest | _ => args
  let rec go (xs : List String) (acc : ReplayOpts) : Except String ReplayOpts :=
    match xs with
    | [] =>
      if acc.checkOnly && (acc.cachedOnly || !acc.roots.isEmpty) then
        throw "--check-only always checks the full default closure and takes no other arguments"
      else
        return acc
    | "--help" :: _ | "-h" :: _ =>
      throw "Usage: replay_local [--check-only | --cached-only] [roots...]"
    | "--check-only" :: rest => go rest { acc with checkOnly := true }
    | "--cached-only" :: rest => go rest { acc with cachedOnly := true }
    | arg :: rest =>
      if arg.startsWith "-" then
        throw s!"Unrecognized flag: {arg}"
      else
        go rest { acc with roots := acc.roots.push arg }
  go clean {}

private def requiredAxiomChecks : Array (String × Array String) := #[
  ("ArtinFormalVerification", #["ArtinFormalVerification.universal_erh_implies_hooley_hypothesis_two"]),
  ("ArtinTwo.FromERH", #[
    "OAI.NumberTheory.ERH.extended_riemann_hypothesis",
    "ArtinTwo.hooley_hypothesis"
  ]),
  ("ArtinTwo", #["ArtinTwo.artin_two_explicit"]),
  ("ArtinAllBases", #[
    "ArtinAllBases.artin_all_valid_bases",
    "ArtinAllBases.artin_all_integers",
    "ArtinAllBases.artin_all_valid_bases_explicit",
    "ArtinAllBases.artin_infinite_of_valid",
    "ArtinAllBases.artin_infinite_iff",
    "ArtinAllBases.artin_exists_ge_primitive_root"
  ]),
  ("ArtinAllBases.Examples", #[
    "ArtinAllBases.Examples.density_base_2",
    "ArtinAllBases.Examples.density_base_neg_3",
    "ArtinAllBases.Examples.density_base_neg_8",
    "ArtinAllBases.Examples.density_base_125",
    "ArtinAllBases.Examples.density_base_neg_27",
    "ArtinAllBases.Examples.density_base_neg_1"
  ])
]

private def expectedDeclByModule (m : String) : Option String :=
  match m with
  | "ArtinFormalVerification" => some "universal_erh_implies_hooley_hypothesis_two"
  | "ArtinTwo.Assembly" => some "ArtinTwo.explicit_from_inputs"
  | "ArtinTwo" => some "ArtinTwo.artin_two_explicit"
  | "ArtinAllBases" => some "ArtinAllBases.artin_all_valid_bases"
  | _ => none

private structure CheckerResult where
  moduleName : String
  exitCode : UInt32
  report : String

private def replayOne (env : BuildEnv) (moduleName : String) : IO CheckerResult := do
  let checkerBin := env.base / "lean" / "bin" / exeSuffix "leanchecker"
  let proc ← IO.Process.output {
    cmd := checkerBin.toString
    args := #["-v", moduleName]
    cwd := some env.src
    env := env.childEnv
  }
  return {
    moduleName := moduleName
    exitCode := proc.exitCode
    report := proc.stdout ++ proc.stderr
  }

private def runReplay (args : List String) : IO UInt32 := do
  let opts ← IO.ofExcept (parseReplayArgs args)
  let env ← initBuildEnv (createOutputDirs := !opts.checkOnly) (singleThread := true)
  let erh ← loadErhManifest (env.src / "erh-deps.json")
  let roots := if opts.roots.isEmpty then defaultRoots else opts.roots
  let closure ← loadClosure roots env.src env.leanCommit erh.modules
  let mut activeOrder := closure.order
  let mut digests := closure.digests
  if opts.cachedOnly then
    let mut ready : Std.HashSet String := {}
    for m in closure.order do
      let expected := digests.getD m ""
      let marker := moduleMarkerPath env.logs m
      let olean := moduleOleanPath env.dest m
      if (← marker.pathExists) && (← olean.pathExists) then
        let actual := (← IO.FS.readFile marker).trimAscii.toString
        if actual == expected then
          ready := ready.insert m
    for m in ready.toList do
      for dep in closure.parents.getD m #[] do
        if !ready.contains dep then
          throw <| IO.userError s!"cached module has unavailable dependency: ({m}, {dep})"
    let mut filtered : Std.HashMap String String := {}
    let mut filteredOrder : Array String := #[]
    for m in closure.order do
      if ready.contains m then
        filtered := filtered.insert m (digests.getD m "")
        filteredOrder := filteredOrder.push m
    IO.println s!"Cached-only replay requested {filtered.size} of {digests.size}"
    digests := filtered
    activeOrder := filteredOrder
  IO.println s!"Checking exact source/dependency stamps for {digests.size} modules"
  for m in activeOrder do
    let expected := digests.getD m ""
    let marker := moduleMarkerPath env.logs m
    if !(← marker.pathExists) then
      throw <| IO.userError s!"no successful compile marker: {m}"
    let actual := (← IO.FS.readFile marker).trimAscii.toString
    if actual != expected then
      throw <| IO.userError s!"stale compile marker for {m}: expected {expected}, got {actual}"
    if !(← (moduleOleanPath env.dest m).pathExists) then
      throw <| IO.userError s!"missing olean: {m}"
    let logFile := moduleLogPath env.logs m
    if !(← logFile.pathExists) then
      throw <| IO.userError s!"missing successful-build log: {m}"
    let report := ← IO.FS.readFile logFile
    if containsSubstr report "sorryAx" || containsSubstr report "declaration uses 'sorry'" then
      throw <| IO.userError s!"{m}: sorry axiom found in successful-build log"
    for block in extractAxiomBlocks report do
      let extra := block.filter fun name => !standardAxioms.contains name
      if !extra.isEmpty then
        let extraSorted := extra.qsort (· < ·)
        throw <| IO.userError s!"{m}: nonstandard axioms: {extraSorted.toList}"
    if let some expectedDecl := expectedDeclByModule m then
      if !containsSubstr report expectedDecl then
        throw <| IO.userError s!"missing axiom report for {expectedDecl}"
      if !containsSubstr report "depends on axioms:" then
        throw <| IO.userError s!"missing #print axioms output: {m}"
  let jobsEnv := (← IO.getEnv "ARTIN_REPLAY_JOBS").getD "1"
  let jobs ←
    match jobsEnv.toNat? with
    | some n =>
      if n < 1 then throw <| IO.userError "ARTIN_REPLAY_JOBS must be at least 1"
      else pure n
    | none => throw <| IO.userError s!"Invalid ARTIN_REPLAY_JOBS: {jobsEnv}"
  if !opts.checkOnly then
    IO.println s!"Replaying complete dependency closure {digests.size} with {jobs} checker process(es)"
  let statePath := env.logs / "kernel-replay-passed.tsv"
  let failurePath := env.logs / "kernel-replay-failures.log"
  let mut previouslyPassed : Std.HashSet String := {}
  if ← statePath.pathExists then
    let stateText ← IO.FS.readFile statePath
    for rawLine in stateText.splitOn "\n" do
      let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
      match line.splitOn "\t" with
      | m :: d :: _ =>
        if digests.get? m == some d then
          previouslyPassed := previouslyPassed.insert m
      | _ => pure ()
  let pending := activeOrder.filter fun m => !previouslyPassed.contains m
  IO.println s!"Resuming with {previouslyPassed.size} source-matched prior passes; {pending.size} modules remain"
  if opts.checkOnly then
    if digests.size != 1102 then
      IO.eprintln s!"Unexpected closure size for this snapshot: {digests.size}"
      return 1
    if !pending.isEmpty then
      let sample := String.intercalate ", " (pending[:Nat.min pending.size 10]).toArray.toList
      IO.eprintln s!"Missing or stale replay checkpoints: {sample}"
      return 1
    if ← failurePath.pathExists then
      let failMeta ← failurePath.metadata
      if failMeta.byteSize > 0 then
        IO.eprintln s!"Review the previous failure log: {failurePath}"
        return 1
    for (m, names) in requiredAxiomChecks do
      let report ← IO.FS.readFile (moduleLogPath env.logs m)
      for name in names do
        if !hasAxiomReportFor report name then
          IO.eprintln s!"No axiom report for {name}"
          return 1
    IO.println "Checkpoint preflight passed. No module was compiled or replayed."
    return 0
  let mut completed := previouslyPassed.size
  let mut nextIdx := 0
  let mut running : List (Task (Except IO.Error CheckerResult)) := []
  while nextIdx < pending.size || !running.isEmpty do
    while nextIdx < pending.size && running.length < jobs do
      let m := pending[nextIdx]!
      nextIdx := nextIdx + 1
      let task ← IO.asTask (replayOne env m) Task.Priority.dedicated
      running := running ++ [task]
    match h : running with
    | [] => break
    | _ :: _ =>
      let (resEx, remaining) ← IO.waitAny' running (by simp [h])
      running := remaining
      let res ← IO.ofExcept resEx
      let m := res.moduleName
      if res.exitCode != 0 then
        let fh ← IO.FS.Handle.mk failurePath IO.FS.Mode.append
        fh.putStr s!"{m}\treturncode={res.exitCode}\n{res.report}\n"
        fh.flush
        IO.eprintln s!"FAIL {m}: leanchecker exit {res.exitCode}"
        IO.eprintln res.report
        return res.exitCode
      let sh ← IO.FS.Handle.mk statePath IO.FS.Mode.append
      sh.putStr s!"{m}\t{digests.getD m ""}\n"
      sh.flush
      completed := completed + 1
      IO.println s!"PASS {completed} / {digests.size} {m}"
  IO.println s!"Replay complete {digests.size} modules"
  return 0

def main (args : List String) : IO UInt32 := do
  try
    runReplay args
  catch e =>
    IO.eprintln s!"replay failed: {e}"
    return 1
