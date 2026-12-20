/-
Shared dependency closure, source-stamp digest, environment setup, and axiom-log
audit helpers for `build_proofs.lean` and `replay_local.lean`.
-/
import ArtinTools.Hash
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet

namespace ArtinTools

open System

def expectedLeanCommit : String := "5045d0056413266e57c625dcd7c365b10e377c52"
def mathlibRev : String := "d13f23b723b8a846827a245b89c10fc7d3f11612"

def standardAxioms : Std.HashSet String :=
  Std.HashSet.ofList ["propext", "Classical.choice", "Quot.sound"]

def defaultRoots : Array String := #[
  "ArtinFormalVerification",
  "ArtinTwo.Assembly",
  "ArtinTwo",
  "ArtinAllBases",
  "ArtinAllBases.Examples"
]

structure ErhEntry where
  blob : String
  imports : Array String
  deriving Inhabited

structure ErhManifest where
  root : String
  modules : Std.HashMap String ErhEntry

structure ClosureData where
  order : Array String
  parents : Std.HashMap String (Array String)
  digests : Std.HashMap String String

structure BuildEnv where
  base : FilePath
  src : FilePath
  dest : FilePath
  logs : FilePath
  leanBin : FilePath
  leanCommit : String
  childEnv : Array (String × Option String)

def exeSuffix (name : String) : String :=
  if System.Platform.isWindows then name ++ ".exe" else name

def pathEnvSep : String :=
  if System.Platform.isWindows then ";" else ":"

def moduleSourcePath (src : FilePath) (m : String) : FilePath :=
  src / ((m.replace "." "/") ++ ".lean")

def moduleOleanPath (dest : FilePath) (m : String) : FilePath :=
  dest / ((m.replace "." "/") ++ ".olean")

def moduleLogPath (logs : FilePath) (m : String) : FilePath :=
  logs / (m ++ ".log")

def moduleMarkerPath (logs : FilePath) (m : String) : FilePath :=
  logs / (m ++ ".ok")

def isTrackedModule (dep : String) : Bool :=
  dep.startsWith "OAI." ||
  dep.startsWith "ArtinTwo." ||
  dep.startsWith "ArtinAllBases." ||
  dep.startsWith "ArtinFormalVerification" ||
  dep == "ArtinTwo" ||
  dep == "ArtinAllBases"

def containsSubstr (haystack needle : String) : Bool :=
  if needle.isEmpty then true
  else (haystack.splitOn needle).length > 1

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def skipWs (chars : Array Char) (idx : Nat) : Nat := Id.run do
  let mut i := idx
  while i < chars.size && isWs chars[i]! do
    i := i + 1
  return i

private def startsWithAt (chars : Array Char) (idx : Nat) (word : String) : Bool := Id.run do
  let wc := word.toList.toArray
  if idx + wc.size > chars.size then return false
  for j in [:wc.size] do
    if chars[idx + j]! != wc[j]! then return false
  return true

/--
Parse top-level imports matching `import` (optionally prefixed with `public`/`meta`/`private`
and `all`), extracting the module token before whitespace, `/`, or `-`.
-/
def parseImports (text : String) : Array String := Id.run do
  let mut out : Array String := #[]
  for rawLine in text.splitOn "\n" do
    let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
    let chars := line.toList.toArray
    let n := chars.size
    let mut i := 0
    -- Match `(?:(?:public|meta|private)\s+)*`
    let mut cont := true
    while cont do
      let kw? :=
        if startsWithAt chars i "public" then some 6
        else if startsWithAt chars i "meta" then some 4
        else if startsWithAt chars i "private" then some 7
        else none
      match kw? with
      | some len =>
        let j := i + len
        if j < n && isWs chars[j]! then
          i := skipWs chars j
        else
          cont := false
      | none => cont := false
    if startsWithAt chars i "import" then
      let j := i + 6
      if j < n && isWs chars[j]! then
        i := skipWs chars j
        if startsWithAt chars i "all" then
          let k := i + 3
          if k < n && isWs chars[k]! then
            i := skipWs chars k
        let start := i
        while i < n do
          let c := chars[i]!
          if isWs c || c == '/' || c == '-' then break
          i := i + 1
        if i > start then
          let mut tok := ""
          for idx in [start:i] do
            tok := tok.push chars[idx]!
          out := out.push tok
  return out

def loadErhManifest (path : FilePath) : IO ErhManifest := do
  let raw ← IO.FS.readFile path
  let json ← IO.ofExcept (Lean.Json.parse raw)
  let root ← IO.ofExcept (json.getObjValAs? String "root")
  let modsJson ← IO.ofExcept (json.getObjVal? "modules")
  let modsMap ← IO.ofExcept modsJson.getObj?
  let mut out : Std.HashMap String ErhEntry := {}
  for (name, val) in modsMap.toList do
    let blob ← IO.ofExcept (val.getObjValAs? String "blob")
    let imps ← IO.ofExcept (val.getObjValAs? (Array String) "imports")
    out := out.insert name { blob := blob, imports := imps }
  return { root := root, modules := out }

private partial def visitModule
    (m : String)
    (src : FilePath)
    (leanCommit : String)
    (erhModules : Std.HashMap String ErhEntry)
    (order : Array String)
    (parentsMap : Std.HashMap String (Array String))
    (digests : Std.HashMap String String)
    : IO (Array String × Std.HashMap String (Array String) × Std.HashMap String String) := do
  if digests.contains m then
    return (order, parentsMap, digests)
  let path := moduleSourcePath src m
  let raw ← IO.FS.readBinFile path
  let imports ←
    if m.startsWith "OAI." then
      match erhModules.get? m with
      | none => throw <| IO.userError s!"Missing OAI manifest entry for {m}"
      | some desc =>
        let actualBlob := gitBlobShaHex raw false
        if actualBlob != desc.blob then
          throw <| IO.userError s!"pinned source changed: {m}"
        pure desc.imports
    else
      match String.fromUTF8? raw with
      | none => throw <| IO.userError s!"Invalid UTF-8 in source: {path}"
      | some txt => pure (parseImports txt)
  let parents := imports.filter isTrackedModule
  let mut ord := order
  let mut pMap := parentsMap
  let mut dMap := digests
  for dep in parents do
    (ord, pMap, dMap) ← visitModule dep src leanCommit erhModules ord pMap dMap
  let mut digestInput := (leanCommit ++ mathlibRev).toUTF8 ++ raw
  for dep in parents do
    match dMap.get? dep with
    | none => throw <| IO.userError s!"Internal error: missing dependency digest {dep}"
    | some dHex => digestInput := digestInput ++ dHex.toUTF8
  let digest := sha256Hex digestInput
  pMap := pMap.insert m parents
  dMap := dMap.insert m digest
  ord := ord.push m
  return (ord, pMap, dMap)

def loadClosure
    (roots : Array String)
    (src : FilePath)
    (leanCommit : String)
    (erhModules : Std.HashMap String ErhEntry) : IO ClosureData := do
  let mut ord : Array String := #[]
  let mut pMap : Std.HashMap String (Array String) := {}
  let mut dMap : Std.HashMap String String := {}
  for r in roots do
    (ord, pMap, dMap) ← visitModule r src leanCommit erhModules ord pMap dMap
  return { order := ord, parents := pMap, digests := dMap }

def initBuildEnv (createOutputDirs : Bool) (singleThread : Bool := false) : IO BuildEnv := do
  let rawBase := (← IO.getEnv "ARTIN_BUILD_ROOT").getD "/root/artin-4341"
  let base ← IO.FS.realPath (FilePath.mk rawBase)
  let src := base / "src"
  let dest := base / "build"
  let logs := base / "logs"
  if createOutputDirs then
    IO.FS.createDirAll dest
    IO.FS.createDirAll logs
  let leanBinDir := base / "lean" / "bin"
  let leanBin := leanBinDir / exeSuffix "lean"
  let libsTxt := (← IO.FS.readFile (base / "libs.txt")).trimAscii.toString
  let oldPath := (← IO.getEnv "PATH").getD ""
  let newPath :=
    if oldPath.isEmpty then leanBinDir.toString
    else leanBinDir.toString ++ pathEnvSep ++ oldPath
  let newLeanPath :=
    if libsTxt.isEmpty then dest.toString
    else dest.toString ++ pathEnvSep ++ libsTxt
  let mut envVars : Array (String × Option String) := #[
    ("PATH", some newPath),
    ("LEAN_PATH", some newLeanPath)
  ]
  if singleThread then
    envVars := envVars.push ("LEAN_NUM_THREADS", some "1")
  let verOut ← IO.Process.output {
    cmd := leanBin.toString
    args := #["-g"]
    cwd := some src
    env := envVars
  }
  if verOut.exitCode != 0 then
    throw <| IO.userError s!"Failed to invoke {leanBin} -g (exit {verOut.exitCode}): {verOut.stderr}"
  let commit := verOut.stdout.trimAscii.toString
  if commit != expectedLeanCommit then
    throw <| IO.userError s!"Unexpected Lean commit: expected {expectedLeanCommit}, got {commit}"
  return {
    base := base
    src := src
    dest := dest
    logs := logs
    leanBin := leanBin
    leanCommit := commit
    childEnv := envVars
  }

/-- Extract all `[ax1, ax2, ...]` blocks following `depends on axioms:`. -/
def extractAxiomBlocks (report : String) : Array (Array String) := Id.run do
  let parts := report.splitOn "depends on axioms:"
  let mut blocks : Array (Array String) := #[]
  for part in parts.drop 1 do
    let s := part.trimAsciiStart.toString
    if s.startsWith "[" then
      let body := (s.drop 1).toString
      match body.splitOn "]" with
      | inner :: _ :: _ =>
        let names := (inner.splitOn ",").toArray
          |>.map (fun x => x.trimAscii.toString)
          |>.filter (fun x => !x.isEmpty)
        blocks := blocks.push names
      | _ => pure ()
  return blocks

/-- Check for `'<name>' depends on axioms: [...]` allowing arbitrary whitespace. -/
def hasAxiomReportFor (report declName : String) : Bool := Id.run do
  let needle := s!"'{declName}'"
  let parts := report.splitOn needle
  for part in parts.drop 1 do
    let s := part.trimAsciiStart.toString
    if s.startsWith "depends" then
      let s1 := (s.drop 7).trimAsciiStart.toString
      if s1.startsWith "on" then
        let s2 := (s1.drop 2).trimAsciiStart.toString
        if s2.startsWith "axioms:" then
          let s3 := (s2.drop 7).trimAsciiStart.toString
          if s3.startsWith "[" && containsSubstr (s3.drop 1).toString "]" then
            return true
  return false

end ArtinTools
