/-
Memory-bounded, dependency-ordered Lean 4 compiler runner with SHA-256 stamp caching.
-/
import ArtinTools.Hash
import ArtinTools.Graph
import Std.Data.HashMap
import Std.Data.HashSet

open System ArtinTools

private structure CliOpts where
  modules : Array String := #[]
  jobs : Nat := 1
  threads : Nat := 2
  force : Bool := false
  failFast : Bool := false

private def parseCliArgs (args : List String) : Except String CliOpts := do
  let clean := match args with | "--" :: rest => rest | _ => args
  let rec go (xs : List String) (acc : CliOpts) : Except String CliOpts :=
    match xs with
    | [] =>
      if acc.modules.isEmpty then
        throw "Usage: build_proofs <module...> [--jobs N] [--threads N] [--force] [--fail-fast]"
      else
        return acc
    | "--help" :: _ | "-h" :: _ =>
      throw "Usage: build_proofs <module...> [--jobs N] [--threads N] [--force] [--fail-fast]"
    | "--force" :: rest => go rest { acc with force := true }
    | "--fail-fast" :: rest => go rest { acc with failFast := true }
    | "--jobs" :: nStr :: rest =>
      match nStr.toNat? with
      | some n =>
        if n == 0 then throw "--jobs must be at least 1"
        else go rest { acc with jobs := n }
      | none => throw s!"Invalid --jobs integer: {nStr}"
    | "--threads" :: nStr :: rest =>
      match nStr.toNat? with
      | some n =>
        if n == 0 then throw "--threads must be at least 1"
        else go rest { acc with threads := n }
      | none => throw s!"Invalid --threads integer: {nStr}"
    | arg :: rest =>
      if arg.startsWith "--jobs=" then
        let nStr := (arg.drop 7).toString
        match nStr.toNat? with
        | some n => if n == 0 then throw "--jobs must be at least 1" else go rest { acc with jobs := n }
        | none => throw s!"Invalid --jobs integer: {nStr}"
      else if arg.startsWith "--threads=" then
        let nStr := (arg.drop 10).toString
        match nStr.toNat? with
        | some n => if n == 0 then throw "--threads must be at least 1" else go rest { acc with threads := n }
        | none => throw s!"Invalid --threads integer: {nStr}"
      else if arg.startsWith "-" then
        throw s!"Unrecognized flag: {arg}"
      else
        go rest { acc with modules := acc.modules.push arg }
  go clean {}

private def isCached
    (env : BuildEnv)
    (digests : Std.HashMap String String)
    (rootsSet : Std.HashSet String)
    (force : Bool)
    (m : String) : IO Bool := do
  if force && rootsSet.contains m then
    return false
  let outFile := moduleOleanPath env.dest m
  let markerFile := moduleMarkerPath env.logs m
  if !(← outFile.pathExists) || !(← markerFile.pathExists) then
    return false
  let expected := digests.getD m ""
  let actual := (← IO.FS.readFile markerFile).trimAscii.toString
  return actual == expected

private def hasBadReport (report : String) : Bool :=
  containsSubstr report "declaration uses 'sorry'" ||
  containsSubstr report "declaration uses `sorry`" ||
  containsSubstr report "sorryAx" ||
  containsSubstr report "(kernel) application type mismatch" ||
  containsSubstr report "PANIC at"

private structure CompileResult where
  moduleName : String
  ok : Bool
  exitCode : UInt32
  elapsedMs : Nat
  report : String

private def compileOne
    (env : BuildEnv)
    (threads : Nat)
    (digest : String)
    (m : String) : IO CompileResult := do
  let t0 ← IO.monoMsNow
  let outFile := moduleOleanPath env.dest m
  if let some parent := outFile.parent then
    IO.FS.createDirAll parent
  let relLean := (m.replace "." "/") ++ ".lean"
  let mut cmdArgs : Array String := #[s!"-j{threads}"]
  if m.startsWith "OAI." then
    cmdArgs := cmdArgs.push "-DautoImplicit=false"
  cmdArgs := cmdArgs ++ #[relLean, "-o", outFile.toString]
  let markerFile := moduleMarkerPath env.logs m
  if ← markerFile.pathExists then
    IO.FS.removeFile markerFile
  let proc ← IO.Process.output {
    cmd := env.leanBin.toString
    args := cmdArgs
    cwd := some env.src
    env := env.childEnv
  }
  let report := proc.stdout ++ proc.stderr
  IO.FS.writeFile (moduleLogPath env.logs m) report
  let outExists ← outFile.pathExists
  let ok := proc.exitCode == 0 && outExists && !hasBadReport report
  if ok then
    IO.FS.writeFile markerFile digest
  let t1 ← IO.monoMsNow
  return {
    moduleName := m
    ok := ok
    exitCode := proc.exitCode
    elapsedMs := t1 - t0
    report := report
  }

private def formatSecs (ms : Nat) : String :=
  let tenths := (ms + 50) / 100
  s!"{tenths / 10}.{tenths % 10}"

private def runBuild (args : List String) : IO UInt32 := do
  let opts ← IO.ofExcept (parseCliArgs args)
  let env ← initBuildEnv true
  let erh ← loadErhManifest (env.src / "erh-deps.json")
  let roots := opts.modules.map fun x => if x == "ERH" then erh.root else x
  let rootsSet := Std.HashSet.ofArray roots
  let closure ← loadClosure roots env.src env.leanCommit erh.modules
  let total := closure.order.size
  let mut rank : Std.HashMap String Nat := {}
  let mut dependents : Std.HashMap String (Array String) := {}
  let mut remDeps : Std.HashMap String Nat := {}
  let mut newlyReady : Array String := #[]
  for i in [:total] do
    let m := closure.order[i]!
    rank := rank.insert m i
    let ps := closure.parents.getD m #[]
    remDeps := remDeps.insert m ps.size
    if ps.isEmpty then
      newlyReady := newlyReady.push m
    for p in ps do
      dependents := dependents.insert p ((dependents.getD p #[]).push m)
  let startMs ← IO.monoMsNow
  IO.println s!"Lean {env.leanCommit} modules {total} jobs {opts.jobs} threads {opts.threads}"
  let mut queue : Array String := #[]
  let mut running : List (Task (Except IO.Error CompileResult)) := []
  let mut failed : Std.HashSet String := {}
  let mut skipped : Std.HashSet String := {}
  let mut passedCount : Nat := 0
  let mut oldCount : Nat := 0
  let mut doneCount : Nat := 0
  let rec processReady (pendingRdy : Array String)
      (rem : Std.HashMap String Nat)
      (q : Array String)
      (failSet skipSet : Std.HashSet String)
      (oldCnt doneCnt : Nat)
      : IO (Std.HashMap String Nat × Array String × Std.HashSet String × Nat × Nat) := do
    let mut r := rem
    let mut outQ := q
    let mut sSet := skipSet
    let mut oCnt := oldCnt
    let mut dCnt := doneCnt
    let mut work := pendingRdy.toList
    while !work.isEmpty do
      match work with
      | [] => break
      | m :: rest =>
        work := rest
        let ps := closure.parents.getD m #[]
        if ps.any (fun d => failSet.contains d || sSet.contains d) then
          sSet := sSet.insert m
          dCnt := dCnt + 1
          for ch in dependents.getD m #[] do
            let c := (r.getD ch 1) - 1
            r := r.insert ch c
            if c == 0 then work := ch :: work
        else if ← isCached env closure.digests rootsSet opts.force m then
          oCnt := oCnt + 1
          dCnt := dCnt + 1
          for ch in dependents.getD m #[] do
            let c := (r.getD ch 1) - 1
            r := r.insert ch c
            if c == 0 then work := ch :: work
        else
          outQ := outQ.push m
    return (r, outQ, sSet, oCnt, dCnt)
  (remDeps, queue, skipped, oldCount, doneCount) ←
    processReady newlyReady remDeps queue failed skipped oldCount doneCount
  while doneCount < total do
    queue := queue.qsort fun a b => rank.getD a 0 < rank.getD b 0
    while !queue.isEmpty && running.length < opts.jobs do
      let m := queue[0]!
      queue := queue.extract 1 queue.size
      IO.println s!"start {m}"
      let digest := closure.digests.getD m ""
      let task ← IO.asTask (compileOne env opts.threads digest m) Task.Priority.dedicated
      running := running ++ [task]
    match h : running with
    | [] =>
      if doneCount < total then
        throw <| IO.userError s!"Internal scheduler deadlock at {doneCount}/{total}"
    | _ :: _ =>
      let (resEx, remainingTasks) ← IO.waitAny' running (by simp [h])
      running := remainingTasks
      let res ← IO.ofExcept resEx
      let m := res.moduleName
      if res.ok then
        passedCount := passedCount + 1
      else
        failed := failed.insert m
      doneCount := doneCount + 1
      let status := if res.ok then "ok" else "FAIL"
      IO.println s!"{status} {passedCount + oldCount}/{total} {m} {formatSecs res.elapsedMs} s exit {res.exitCode}"
      if !res.ok then
        let preview :=
          if res.report.length > 1800 then (res.report.take 1800).toString else res.report
        IO.println preview
        if opts.failFast then
          return 1
      else if rootsSet.contains m && res.report.length < 3200 && !res.report.trimAscii.isEmpty then
        IO.println res.report
      let mut unlocked : Array String := #[]
      for ch in dependents.getD m #[] do
        let c := (remDeps.getD ch 1) - 1
        remDeps := remDeps.insert ch c
        if c == 0 then
          unlocked := unlocked.push ch
      (remDeps, queue, skipped, oldCount, doneCount) ←
        processReady unlocked remDeps queue failed skipped oldCount doneCount
  let totalMs := (← IO.monoMsNow) - startMs
  IO.println s!"elapsed {formatSecs totalMs} previous {oldCount} checked {passedCount} failed {failed.size} blocked {skipped.size}"
  if !failed.isEmpty then
    let failedSorted := failed.toArray.qsort (· < ·)
    IO.println s!"Failed modules: {String.intercalate " " failedSorted.toList}"
  return if failed.isEmpty && skipped.isEmpty then 0 else 1

def main (args : List String) : IO UInt32 := do
  try
    runBuild args
  catch e =>
    IO.eprintln s!"build failed: {e}"
    return 1
