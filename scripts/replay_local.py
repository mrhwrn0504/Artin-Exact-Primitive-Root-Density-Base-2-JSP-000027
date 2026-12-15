"""Kernel replay of a complete dependency closure, bound to exact source stamps."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from threading import Lock

BASE = Path(os.getenv("ARTIN_BUILD_ROOT", "/root/artin-4341")).resolve()
SRC = BASE / "src"
DEST = BASE / "build"
LOGS = BASE / "logs"
MATHLIB_REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_BLOCK = re.compile(r"depends on axioms:\s*\[([^\]]*)\]", re.S)
IMPORT = re.compile(
    r"^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([^\s/-]+)", re.M
)

if not __debug__:
    raise RuntimeError("Replay validation requires Python assertions enabled")

os.chdir(SRC)
os.environ["PATH"] = str(BASE / "lean/bin") + ":" + os.environ["PATH"]
os.environ["LEAN_PATH"] = str(DEST) + ":" + (BASE / "libs.txt").read_text().strip()
os.environ["LEAN_NUM_THREADS"] = "1"

proof = json.loads((SRC / "erh-deps.json").read_text())
lean = str(BASE / "lean/bin/lean")
commit = sp.check_output([lean, "-g"], text=True).strip()
assert commit == "5045d0056413266e57c625dcd7c365b10e377c52", commit

digests = {}
parents_by_module = {}


def module_path(module: str) -> Path:
    return SRC / (module.replace(".", "/") + ".lean")


def output_path(module: str) -> Path:
    return DEST / (module.replace(".", "/") + ".olean")


def marker_path(module: str) -> Path:
    return LOGS / (module + ".ok")


def load(module: str) -> None:
    if module in digests:
        return
    path = module_path(module)
    raw = path.read_bytes()
    if module.startswith("OAI."):
        desc = proof["modules"][module]
        blob = hashlib.sha1(
            b"blob " + str(len(raw)).encode() + b"\0" + raw
        ).hexdigest()
        assert blob == desc["blob"], f"pinned source changed: {module}"
        imports = desc["imports"]
    else:
        imports = IMPORT.findall(raw.decode())
    parents = tuple(
        dep for dep in imports
        if dep.startswith(("OAI.", "ArtinTwo.", "ArtinAllBases.", "ArtinFormalVerification"))
        or dep in ("ArtinTwo", "ArtinAllBases")
    )
    parents_by_module[module] = parents
    for dep in parents:
        load(dep)
    digests[module] = hashlib.sha256(
        commit.encode()
        + MATHLIB_REV.encode()
        + raw
        + b"".join(digests[dep].encode() for dep in parents)
    ).hexdigest()


check_only = "--check-only" in sys.argv
if check_only:
    if sys.argv[1:] != ["--check-only"]:
        sys.exit("--check-only always checks the full default closure and takes no other arguments")
    sys.argv.pop()
cached_only = "--cached-only" in sys.argv
if cached_only:
    sys.argv.remove("--cached-only")

roots = sys.argv[1:] or [
    "ArtinFormalVerification",
    "ArtinTwo.Assembly",
    "ArtinTwo",
    "ArtinAllBases",
    "ArtinAllBases.Examples",
]
for root in roots:
    load(root)

if cached_only:
    all_digests = digests.copy()
    ready = {
        module for module, expected in all_digests.items()
        if marker_path(module).is_file()
        and marker_path(module).read_text().strip() == expected
        and output_path(module).is_file()
    }
    missing_parent = [
        (module, dep) for module in ready for dep in parents_by_module[module]
        if dep not in ready
    ]
    assert not missing_parent, f"cached module has unavailable dependency: {missing_parent[:5]}"
    digests = {module: expected for module, expected in all_digests.items()
               if module in ready}
    print("Cached-only replay requested", len(digests), "of", len(all_digests), flush=True)

print("Checking exact source/dependency stamps for", len(digests), "modules", flush=True)
for module, expected in digests.items():
    marker = marker_path(module)
    assert marker.is_file(), f"no successful compile marker: {module}"
    actual = marker.read_text().strip()
    assert actual == expected, (
        f"stale compile marker for {module}: expected {expected}, got {actual}"
    )
    assert output_path(module).is_file(), f"missing olean: {module}"

    report_path = LOGS / (module + ".log")
    assert report_path.is_file(), f"missing successful-build log: {module}"
    report = report_path.read_text(errors="replace")
    if "sorryAx" in report or "declaration uses 'sorry'" in report:
        raise RuntimeError(f"{module}: sorry axiom found in successful-build log")
    for block in AXIOM_BLOCK.findall(report):
        names = {name.strip() for name in block.split(",") if name.strip()}
        extra = names - STANDARD_AXIOMS
        if extra:
            raise RuntimeError(f"{module}: nonstandard axioms: {sorted(extra)}")

for module in digests:
    report = (LOGS / (module + ".log")).read_text(errors="replace")
    expected_decl = {
        "ArtinFormalVerification":
            "universal_erh_implies_hooley_hypothesis_two",
        "ArtinTwo.Assembly": "ArtinTwo.explicit_from_inputs",
        "ArtinTwo": "ArtinTwo.artin_two_explicit",
        "ArtinAllBases": "ArtinAllBases.artin_all_valid_bases",
    }.get(module)
    if expected_decl is not None:
        assert expected_decl in report, f"missing axiom report for {expected_decl}"
        assert "depends on axioms:" in report, f"missing #print axioms output: {module}"

jobs = int(os.getenv("ARTIN_REPLAY_JOBS", "1"))
if jobs < 1:
    raise ValueError("ARTIN_REPLAY_JOBS must be at least 1")

if not check_only:
    print("Replaying complete dependency closure", len(digests), "with", jobs,
          "checker process(es)", flush=True)

state_path = LOGS / "kernel-replay-passed.tsv"
failure_path = LOGS / "kernel-replay-failures.log"
previously_passed: set[str] = set()
if state_path.is_file():
    for line in state_path.read_text(errors="replace").splitlines():
        module, sep, digest = line.partition("\t")
        if sep and module in digests and digest == digests[module]:
            previously_passed.add(module)
pending = [module for module in digests if module not in previously_passed]
print("Resuming with", len(previously_passed), "source-matched prior passes;",
      len(pending), "modules remain", flush=True)
if check_only:
    if len(digests) != 1102:
        sys.exit(f"Unexpected closure size for this snapshot: {len(digests)}")
    if pending:
        sys.exit("Missing or stale replay checkpoints: " + ", ".join(pending[:10]))
    if failure_path.exists() and failure_path.stat().st_size:
        sys.exit(f"Review the previous failure log: {failure_path}")
    required = {
        "ArtinFormalVerification": [
            "ArtinFormalVerification.universal_erh_implies_hooley_hypothesis_two",
        ],
        "ArtinTwo.FromERH": [
            "OAI.NumberTheory.ERH.extended_riemann_hypothesis",
            "ArtinTwo.hooley_hypothesis",
        ],
        "ArtinTwo": ["ArtinTwo.artin_two_explicit"],
        "ArtinAllBases": [
            "ArtinAllBases.artin_all_valid_bases",
            "ArtinAllBases.artin_all_integers",
            "ArtinAllBases.artin_all_valid_bases_explicit",
            "ArtinAllBases.artin_infinite_of_valid",
            "ArtinAllBases.artin_infinite_iff",
            "ArtinAllBases.artin_exists_ge_primitive_root",
        ],
        "ArtinAllBases.Examples": ["ArtinAllBases.Examples.density_base_" + n
                                   for n in ("2", "neg_3", "neg_8", "125", "neg_27", "neg_1")],
    }
    for module, names in required.items():
        report = (LOGS / (module + ".log")).read_text()
        for name in names:
            if not re.search(r"'" + re.escape(name) + r"'\s+depends on axioms:\s*\[[^\]]*\]", report):
                sys.exit(f"No axiom report for {name}")
    print("Checkpoint preflight passed. No module was compiled or replayed.")
    sys.exit(0)

state_lock = Lock()

def replay_one(module: str) -> tuple[str, int, str]:
    proc = sp.run(["leanchecker", "-v", module], capture_output=True, text=True)
    return module, proc.returncode, proc.stdout + proc.stderr

completed = len(previously_passed)
with ThreadPoolExecutor(max_workers=jobs) as pool:
    futures = [pool.submit(replay_one, module) for module in pending]
    for future in as_completed(futures):
        module, returncode, report = future.result()
        if returncode != 0:
            with state_lock, failure_path.open("a", encoding="utf-8") as failure_log:
                failure_log.write(f"{module}\treturncode={returncode}\n{report}\n")
                failure_log.flush()
                os.fsync(failure_log.fileno())
            print(f"FAIL {module}: leanchecker exit {returncode}", file=sys.stderr, flush=True)
            print(report, file=sys.stderr, flush=True)
            raise sp.CalledProcessError(returncode, ["leanchecker", "-v", module])
        with state_lock, state_path.open("a", encoding="utf-8") as state_log:
            state_log.write(f"{module}\t{digests[module]}\n")
            state_log.flush()
            os.fsync(state_log.fileno())
        completed += 1
        print("PASS", completed, "/", len(digests), module, flush=True)

print("Replay complete", len(digests), "modules", flush=True)
