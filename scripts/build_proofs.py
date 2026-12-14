"""Memory-bounded, dependency-ordered invocation of the stock Lean compiler on Linux."""
from pathlib import Path
import os, sys, json, time, re, subprocess as sp, argparse, hashlib, concurrent.futures as cf
import resource
from graphlib import TopologicalSorter
base=Path(os.getenv("ARTIN_BUILD_ROOT","/root/artin-4341")).resolve()
src=base/"src"
dest=base/"build"
logs=base/"logs"
for p in [dest,logs]: p.mkdir(exist_ok=True)
lean=base/"lean/bin/lean"
os.chdir(src)
os.environ["PATH"]=str(lean.parent)+":"+os.environ["PATH"]
os.environ["LEAN_PATH"]=str(dest)+":"+(base/"libs.txt").read_text().strip()
commit=sp.check_output([lean,"-g"],text=True).strip()
assert commit=="5045d0056413266e57c625dcd7c365b10e377c52",commit
proof=json.loads((src/"erh-deps.json").read_text())
parser=argparse.ArgumentParser()
parser.add_argument("modules",nargs="+")
parser.add_argument("--jobs",default=1,type=int)
parser.add_argument("--threads",default=2,type=int)
parser.add_argument("--force",action="store_true")
parser.add_argument("--fail-fast",action="store_true")
args=parser.parse_args()
roots=[proof["root"] if x=="ERH" else x for x in args.modules]
graph={}
digests={}
def rel(m): return m.replace(".","/")
def out(m): return dest/(rel(m)+".olean")
def log(m): return logs/(m+".log")
def marker(m): return logs/(m+".ok")
def load(m):
    if m in graph: return
    path=src/(rel(m)+".lean")
    raw=path.read_bytes()
    if m.startswith("OAI."):
        desc=proof["modules"][m]
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==desc["blob"],m
        imports=desc["imports"]
    else:
        imports=re.findall(r"^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([^\s/-]+)",raw.decode(),re.M)
    parents=tuple(d for d in imports if d.startswith(("OAI.","ArtinTwo.","ArtinAllBases.","ArtinFormalVerification")) or d in ("ArtinTwo", "ArtinAllBases"))
    for d in parents: load(d)
    graph[m]=parents
    digests[m]=hashlib.sha256(commit.encode()+b"d13f23b723b8a846827a245b89c10fc7d3f11612"+raw+
        b"".join(digests[d].encode() for d in parents)).hexdigest()
for m in roots: load(m)
def cached(m):
    return not (args.force and m in roots) and out(m).is_file() and marker(m).is_file() and marker(m).read_text().strip()==digests[m]
def compile_one(m):
    start=time.monotonic()
    out(m).parent.mkdir(parents=True,exist_ok=True)
    opts=["-DautoImplicit=false"] if m.startswith("OAI.") else []
    cmd=[str(lean),"-j"+str(args.threads),*opts,rel(m)+".lean","-o",str(out(m))]
    marker(m).unlink(missing_ok=True)
    with log(m).open("wb") as f:
        proc=sp.run(cmd,stdout=f,stderr=sp.STDOUT)
    report=log(m).read_text(errors="replace")
    ok=proc.returncode==0 and out(m).is_file() and not any(key in report for key in
        ["declaration uses 'sorry'","declaration uses \x60sorry\x60","sorryAx","(kernel) application type mismatch","PANIC at"])
    if ok:
        for artifact in out(m).parent.glob(out(m).stem+".*"):
            if artifact.is_file():
                with artifact.open("rb") as f: os.fsync(f.fileno())
        with marker(m).open("w") as f:
            f.write(digests[m])
            f.flush()
            os.fsync(f.fileno())
    return ok,proc.returncode,time.monotonic()-start,report
def message(*xs):
    print(time.strftime("%H:%M:%S"),*xs,flush=True)
def main():
    toposort=TopologicalSorter(graph)
    toposort.prepare()
    started=time.monotonic()
    # load() has postorder insertion order. Favour the same import tree while it is resident.
    rank={m:i for i,m in enumerate(graph)}
    queue=[]
    running={}
    failed=set()
    skipped=set()
    passed=set()
    old=set()
    message("Lean",commit,"modules",len(graph),"jobs",args.jobs,"threads",args.threads)
    with cf.ThreadPoolExecutor(args.jobs) as pool:
        while toposort.is_active():
            for m in toposort.get_ready():
                if any(d in failed or d in skipped for d in graph[m]):
                    skipped.add(m)
                    toposort.done(m)
                elif cached(m):
                    old.add(m)
                    toposort.done(m)
                else:
                    queue.append(m)
            queue.sort(key=rank.get)
            while queue and len(running)<args.jobs:
                m=queue.pop(0)
                message("start",m)
                running[pool.submit(compile_one,m)]=m
            if not running: continue
            for task in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
                m=running.pop(task)
                ok,code,secs,report=task.result()
                if ok: passed.add(m)
                else: failed.add(m)
                toposort.done(m)
                message("ok" if ok else "FAIL",str(len(passed)+len(old))+"/"+str(len(graph)),m,
                        round(secs,2),"s exit",code,"peakMiB",
                        round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024))
                if not ok:
                    print(report[:1800],flush=True)
                    if args.fail_fast: return 1
                elif m in roots and len(report)<3200:
                    print(report,flush=True)
    message("elapsed",round(time.monotonic()-started,1),"previous",len(old),"checked",len(passed),
        "failed",len(failed),"blocked",len(skipped))
    if failed: print("Failed modules:",*sorted(failed),flush=True)
    return int(bool(failed or skipped))
if __name__=="__main__": sys.exit(main())
