"""Share a fresh verification run by checking unstarted modules from the other end.

Use only on the same machine and in the same uninterrupted build as verify.py.
The two pools write separate logs. No compiler or kernel cache is imported.
"""
from ast import literal_eval
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
from threading import Lock
import time

from bench import BASE, FORMAL, Bench, checksum
from compare_runs import dependencies, totals


def attach(out, logs):
    ctx = object.__new__(Bench)
    ctx.out = logs.resolve()
    ctx.src = out / "src/Problem5/Work"
    ctx.lib = out / "lib/Problem5/Work"
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=FORMAL, text=True).strip())
    ctx.lean, ctx.kernel = prefix / "bin/lean", prefix / "bin/leanchecker"
    ctx.env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(out / "lib"),
                   PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"])
    ctx.version = subprocess.check_output([ctx.lean, "--version"], text=True).strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in ctx.version:
        raise ValueError(ctx.version)
    return ctx


def load(path):
    return json.loads(path.read_text())


def run(out, logs, jobs):
    logs.mkdir()
    ctx = attach(out, logs)
    names = sum(load(out / "plan.json"), [])
    if len(set(names)) != 120 or len(names) != 120 or not any(out.glob("*.kernel.log")):
        raise ValueError("expected a running stream replay after all 120 compilations")
    records = {}
    for name in names:
        record = load(out / (name + ".json"))
        obj = ctx.lib / (name + ".olean")
        if record["source"] != checksum(ctx.src / (name + ".lean")) or not record["compile"]:
            raise ValueError(name)
        record.update(object=checksum(obj), object_bytes=obj.stat().st_size)
        records[name] = record
    (logs / "initial.json").write_text(json.dumps(records))
    pending = sorted(names, key=lambda n: -records[n]["compile"]["seconds"])
    lock = Lock()

    def work():
        while True:
            with lock:
                if not pending:
                    return
                name = pending.pop()
                if (out / (name + ".kernel.log")).exists():
                    return
            started = time.time()
            metrics = ctx.measure(name, "kernel", [ctx.kernel, BASE + name], out)
            result = dict(records[name], kernel=metrics, started=started, finished=time.time())
            if result["object"] != checksum(ctx.lib / (name + ".olean")):
                raise ValueError("changed object " + name)
            (logs / (name + ".json")).write_text(json.dumps(result, indent=2) + "\n")
            print("kernel", name, metrics, flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(work) for _ in range(jobs)]
        for f in futures:
            f.result()


def report(out, logs, driver):
    """Read back the first successful kernel check for every compiled object."""
    ctx = attach(out, logs)
    lines = driver.read_text().splitlines()
    plan, = [literal_eval(line) for line in lines if line.startswith("{'mode':") and "status" not in line]
    compile_wall, = [float(line.split()[-1]) for line in lines if line.startswith("Compile PASS ")]
    if (plan["mode"] != "stream" or plan["lean"] != ctx.version or
            plan["sha256"] != "9f41aa182e296ad116fe8f52d787b2c64f145647b1fb94fd232d6d6754bc8f01"):
        raise ValueError("different source or version")
    initial = load(logs / "initial.json")
    names = sum(load(out / "plan.json"), [])
    if len(names) != len(initial) or set(names) != set(initial):
        raise ValueError("different replay plan")
    receipts, starts, ends = {}, [], []
    for name in names:
        hits = []
        for folder in (out, logs):
            path = folder / (name + ".json")
            if not path.exists():
                continue
            record = load(path)
            if "kernel" not in record:
                continue
            if any(record[key] != initial[name][key] for key in ("compile", "source", "object")):
                raise ValueError("different build " + name)
            hits.append((path.stat().st_mtime, folder))
        if not hits:
            raise ValueError("no successful kernel check for " + name)
        end, folder = min(hits)
        receipts[name] = folder
        ends.append(end)
        # The macOS time log is created immediately before the process starts.
        starts.append((folder / (name + ".kernel.log")).stat().st_birthtime)
    plan.update(compile_wall=compile_wall, kernel_wall=round(max(ends) - min(starts), 3),
                primary_checks=sum(d == out for d in receipts.values()),
                additional_checks=sum(d == logs for d in receipts.values()))
    info = totals(out, dependencies(), (plan, receipts))
    ctx.audit()
    info["status"] = "PASS"
    (logs / "combined.json").write_text(json.dumps(info, indent=2) + "\n")
    print(info, flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "report":
        report(*(Path(x).resolve() for x in sys.argv[2:]))
    else:
        run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3]))
