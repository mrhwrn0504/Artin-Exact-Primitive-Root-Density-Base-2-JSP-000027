/-
Verify staged Mathlib and Lake dependency Lean sources against pinned Git trees.

Only CRLF-to-LF normalization is applied before Git-blob hashing. This permits
Windows checkouts while still detecting source edits. Generated `.lake` trees
are excluded. The known Mathlib cache helper `CacheNames.lean` is reported as an
allowed local extra; it is not part of the pinned source tree.
-/
import ArtinTools.Hash
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet

open System ArtinTools

private def mathlibPinnedRev : String := "d13f23b723b8a846827a245b89c10fc7d3f11612"
private def userAgentHeader : String := "User-Agent: ArtinLeanSourceAudit/1.0"

private def allowedMathlibExtras : Std.HashSet String :=
  Std.HashSet.ofList ["CacheNames.lean"]

private def githubRepoFromUrl (url : String) : Except String String := do
  let afterScheme :=
    match url.splitOn "://" with
    | [_, rest] => rest
    | _ => url
  let slashParts := afterScheme.splitOn "/"
  if slashParts.length < 2 then
    throw s!"Unsupported Git URL in lake-manifest.json: {url}"
  let mut path := String.intercalate "/" slashParts.tail!
  while path.startsWith "/" do
    path := (path.drop 1).toString
  while path.endsWith "/" do
    path := (path.dropEnd 1).toString
  if path.endsWith ".git" then
    path := (path.dropEnd 4).toString
  if path.isEmpty then
    throw s!"Empty repository path parsed from URL: {url}"
  return path

private def fetchPinnedTree (repo revision : String) : IO (Std.HashMap String String) := do
  let url := s!"https://api.github.com/repos/{repo}/git/trees/{revision}?recursive=1"
  let out ← IO.Process.output {
    cmd := "curl"
    args := #["-fsSL", "--max-time", "60", "-H", userAgentHeader, url]
  }
  if out.exitCode != 0 then
    throw <| IO.userError s!"curl failed ({out.exitCode}) for {url}: {out.stderr.trimAscii}"
  let json ← IO.ofExcept (Lean.Json.parse out.stdout)
  match json.getObjValAs? Bool "truncated" with
  | .ok true => throw <| IO.userError s!"GitHub returned a truncated tree for {repo}@{revision}"
  | _ => pure ()
  let treeArr ← IO.ofExcept (json.getObjValAs? (Array Lean.Json) "tree")
  let mut expected : Std.HashMap String String := {}
  for entry in treeArr do
    let typ := (entry.getObjValAs? String "type").toOption.getD ""
    let path ← IO.ofExcept (entry.getObjValAs? String "path")
    if typ == "blob" && path.endsWith ".lean" then
      let sha ← IO.ofExcept (entry.getObjValAs? String "sha")
      expected := expected.insert path sha
  return expected

private partial def collectLeanFilesAux
    (dir : FilePath)
    (relPrefix : String)
    (acc : Std.HashMap String FilePath)
    : IO (Std.HashMap String FilePath) := do
  let mut map := acc
  for ent in (← dir.readDir) do
    let name := ent.fileName
    let relPath := if relPrefix.isEmpty then name else s!"{relPrefix}/{name}"
    let fullPath := dir / name
    let isDirectory ←
      match (← fullPath.metadata.toBaseIO) with
      | .ok { type := .dir, .. } => pure true
      | .ok { type := .symlink, .. } => (← IO.FS.realPath fullPath).isDir
      | .ok _ => pure false
      | .error _ => pure false
    if isDirectory then
      if name != ".lake" then
        map ← collectLeanFilesAux fullPath relPath map
    else if name.endsWith ".lean" then
      map := map.insert relPath fullPath
  return map

private def collectLeanFiles (root : FilePath) : IO (Std.HashMap String FilePath) := do
  if !(← root.isDir) then
    throw <| IO.userError s!"Expected directory does not exist: {root}"
  collectLeanFilesAux root "" {}

private def printSample (tag : String) (items : Array String) : IO Unit := do
  for item in items[:Nat.min items.size 10] do
    IO.println s!"  {tag}: {item}"

private def auditTree
    (label : String)
    (localRoot : FilePath)
    (repo revision : String)
    (allowedExtras : Std.HashSet String := {})
    : IO (Bool × Nat) := do
  let expected ← fetchPinnedTree repo revision
  let actualPaths ← collectLeanFiles localRoot
  let mut missing : Array String := #[]
  let mut mismatches : Array String := #[]
  for (path, expectedSha) in expected.toList do
    match actualPaths.get? path with
    | none => missing := missing.push path
    | some fullPath =>
      let raw ← IO.FS.readBinFile fullPath
      let actualSha := gitBlobShaHex raw true
      if actualSha != expectedSha then
        mismatches := mismatches.push path
  let mut extras : Array String := #[]
  for (path, _) in actualPaths.toList do
    if !expected.contains path then
      extras := extras.push path
  let unexpectedExtras := extras.filter fun p => !allowedExtras.contains p
  let missingSorted := missing.qsort (· < ·)
  let mismatchesSorted := mismatches.qsort (· < ·)
  let extrasSorted := extras.qsort (· < ·)
  let unexpectedSorted := unexpectedExtras.qsort (· < ·)
  let ok := missingSorted.isEmpty && mismatchesSorted.isEmpty && unexpectedSorted.isEmpty
  IO.println <|
    s!"{label}: revision={revision} remoteLean={expected.size} " ++
    s!"localLean={actualPaths.size} missing={missingSorted.size} " ++
    s!"hashMismatches={mismatchesSorted.size} extras={extrasSorted.size} " ++
    s!"unexpectedExtras={unexpectedSorted.size}"
  printSample "missing" missingSorted
  printSample "hash mismatch" mismatchesSorted
  printSample "extra" extrasSorted
  return (ok, expected.size)

private def parseRootArg (args : List String) : Except String FilePath := do
  let clean := match args with | "--" :: rest => rest | _ => args
  let rec go : List String → Option FilePath → Except String FilePath
    | [], acc => return acc.getD (FilePath.mk "/root/artin-4341/mathlib")
    | "--help" :: _, _ | "-h" :: _, _ =>
      throw "Usage: audit_lean_sources [--root <staged-mathlib-or-formalization-dir>]"
    | "--root" :: val :: rest, _ => go rest (some (FilePath.mk val))
    | ["--root"], _ => throw "Missing path value after --root"
    | arg :: rest, _ =>
      if arg.startsWith "--root=" then
        go rest (some (FilePath.mk (arg.drop 7).toString))
      else
        throw s!"Unrecognized argument: {arg}"
  go clean none

private def runAudit (args : List String) : IO UInt32 := do
  let rawRoot ← IO.ofExcept (parseRootArg args)
  let root ← IO.FS.realPath rawRoot
  let manifestRaw ← IO.FS.readFile (root / "lake-manifest.json")
  let manifest ← IO.ofExcept (Lean.Json.parse manifestRaw)
  let packagesDir := root / ".lake" / "packages"
  let stagedLakeMathlib := packagesDir / "mathlib"
  let (mathlibRoot, extraAllowed) ←
    if ← stagedLakeMathlib.isDir then
      pure (stagedLakeMathlib, ({} : Std.HashSet String))
    else
      pure (root, allowedMathlibExtras)
  let (ok0, _) ← auditTree
    "mathlib4"
    mathlibRoot
    "leanprover-community/mathlib4"
    mathlibPinnedRev
    extraAllowed
  let mut allOk := ok0
  let pkgs ← IO.ofExcept (manifest.getObjValAs? (Array Lean.Json) "packages")
  for pkg in pkgs do
    let name ← IO.ofExcept (pkg.getObjValAs? String "name")
    if name == "mathlib" then
      continue
    let url ← IO.ofExcept (pkg.getObjValAs? String "url")
    let rev ← IO.ofExcept (pkg.getObjValAs? String "rev")
    let repo ← IO.ofExcept (githubRepoFromUrl url)
    let pkgRoot := packagesDir / name
    let (pkgOk, _) ← auditTree name pkgRoot repo rev
    allOk := pkgOk && allOk
  return if allOk then 0 else 1

def main (args : List String) : IO UInt32 := do
  try
    runAudit args
  catch e =>
    IO.eprintln s!"source audit failed: {e}"
    return 1
