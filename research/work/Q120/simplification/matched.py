"""Compare complete bundles represented in the interrupted baseline compilation."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import sys

from bench import BASE, checksum
from compare_runs import dependencies, load
from partition import read
from tailcheck import attach

# All complete bundles with every old block and proof compiled at the stop.
# Selection by availability favours large certificates. No claim of random sampling.
IDS = """0029 0030 0061 0062 0063 0064 0065 0068 0069 0074 0103 0124 0127 0134
0135 0136 0139 0140 0141 0142 0145 0146 0147 0148 0204 0230 0231 0235 0236
0240 0241 0242 0245 0246 0247 0248 0252 0253 0254 0255 0256""".split()
OLD = [f"Q120{tag}{i}" for i in IDS for tag in ("Block", "Proof")]


def verify_subset(old, out, jobs):
    """Check just the specified old modules, retaining the original compile times."""
    out.mkdir()
    ctx = attach(old, out)
    for name, digest in dependencies().items():
        if checksum(old / "lib" / name) != digest:
            raise ValueError(name)

    def check(name):
        path = ctx.src / (name + ".lean")
        obj = ctx.lib / (name + ".olean")
        before = checksum(obj)
        data = load(old / (name + ".json"))
        if data["source"] != checksum(path) or not data["compile"]:
            raise ValueError(name)
        data["kernel"] = ctx.measure(name, "kernel", [ctx.kernel, BASE + name], old)
        if checksum(obj) != before:
            raise ValueError(name)
        data["object"] = before
        (out / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")
        print(name, data["kernel"], flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(check, sorted(OLD, key=lambda n: -load(old / (n + ".json"))["compile"]["seconds"])))


def costs(tree, modules, logs):
    result = Counter(modules=len(modules))
    for name in modules:
        folder = min((d for d in logs if (d / (name + ".json")).exists() and
                      "kernel" in load(d / (name + ".json"))),
                     key=lambda d: (d / (name + ".json")).stat().st_mtime)
        data = load(folder / (name + ".json"))
        src = tree / "src/Problem5/Work" / (name + ".lean")
        obj = tree / "lib/Problem5/Work" / (name + ".olean")
        if (checksum(src), checksum(obj)) != (data["source"], data["object"]):
            raise ValueError(name)
        result["source_bytes"] += src.stat().st_size
        result["object_bytes"] += obj.stat().st_size
        for phase, directory in [("compile", tree), ("kernel", folder)]:
            log = (directory / f"{name}.{phase}.log").read_text()
            m = re.search(r"([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys", log)
            result[phase + "_cpu"] += float(m[2]) + float(m[3])
            result[phase + "_instructions"] += int(re.search(r"(\d+)\s+instructions retired", log)[1])
            result[phase + "_sum"] += data[phase]["seconds"]
            result["peak_rss"] = max(result["peak_rss"], data[phase]["peak_rss_bytes"])
    for key in ("cpu", "instructions", "sum"):
        result["combined_" + key] = result["compile_" + key] + result["kernel_" + key]
    return {k: round(v, 4) for k, v in result.items()}


def report(export, old, out, new, *additional):
    _, blocks = read(export)
    chosen = [blocks[int(i)] for i in IDS]
    rows = [row for b in chosen for batch in b.batches for row in batch]
    print("Shapes, assignment estimate, words", len(rows), sum(r[1] for r in rows),
          sum(len(r[2]) for r in rows))
    names, covered = ["Q120Stream", "Q120Data"], []
    for p in sorted((new / "src/Problem5/Work").glob("Q120Batch*.lean")):
        ids = re.findall(r"^namespace Problem5.Work.Q120Proof(\d+)$", p.read_text(), re.M)
        if ids and set(ids) <= set(IDS):
            names.append(p.stem)
            covered.extend(ids)
    if covered != IDS or len(names) != 35:
        raise ValueError(covered)
    a, b = costs(old, OLD, [out]), costs(new, names, [new, *additional])
    print(json.dumps(dict(baseline=a, stream=b, reduction_percent={
        k: round(100 * (1 - b[k] / a[k]), 2) for k in a}), indent=2))


if __name__ == "__main__":
    if sys.argv[1] == "report":
        report(*[Path(x).resolve() for x in sys.argv[2:]])
    else:
        verify_subset(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3]))
