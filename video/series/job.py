"""Optional local runner with a restart record and a per-command log."""
import datetime, hashlib, json, os, subprocess, sys
from pathlib import Path
from time import perf_counter
root = Path(__file__).resolve().parent
b = root.parents[1]/"build"/"series"
b.mkdir(exist_ok=True,parents=True)
key, cmd, *args = sys.argv[1:]
command = [sys.executable,"-B",cmd,*args]
stamp = lambda: datetime.datetime.now().astimezone().isoformat(timespec="seconds")
logfile = b/(key+".txt")
def event(**record):
    with (b/"jobs.jsonl").open("a",encoding="utf8") as f:
        print(json.dumps(dict(time=stamp(),job=key,**record), ensure_ascii=False),file=f)
start = perf_counter()
with logfile.open("w",encoding="utf8") as f:
    proc = subprocess.Popen(command,stdout=f,stderr=subprocess.STDOUT,cwd=root,
                            env=dict(os.environ,PYTHONUNBUFFERED="1",PYTHONUTF8="1",
                                     OPENBLAS_NUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1"))
    src = {p.name:hashlib.sha256(p.read_bytes()).hexdigest()
           for p in sorted(root.iterdir()) if p.suffix in (".py",".txt",".json",".flac")}
    event(pid=proc.pid,command=command,inputs=src,log=logfile.name,
          resume="Re-run command. Add --episode NN to rebuild the interrupted film.",
          outputs="video/series and build/series",exit="Wait for normal exit or interrupt this invocation.")
    print(key, "pid",proc.pid,stamp(),flush=True)
    code = proc.wait()
event(exitCode=code,pid=proc.pid,elapsed=round(perf_counter()-start,1))
print(logfile.read_text(encoding="utf8")[-640:])
sys.exit(code)
