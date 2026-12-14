"""Read back two complete runs and compare costs under the same toolchain and library."""
from collections import Counter
from hashlib import sha256
from itertools import chain
import json
from pathlib import Path
import platform
import re
import sys

from bench import FORMAL, Q, checksum
from partition import EXPORT
from verify import BASELINE


def load(path):
    return json.loads(path.read_text())


def totals(out, base, split=None):
    if split is None:
        info, receipts = load(out / "report.json"), {}
    else:
        info, receipts = split
    stages = load(out / "plan.json")
    names = list(chain.from_iterable(stages))
    if (split is None and info["status"] != "PASS") or len(set(names)) != len(names) or len(names) != info["modules"]:
        raise ValueError("incomplete replay")
    src = out / "src/Problem5/Work"
    lib = out / "lib"
    if (src / "Q120Complete.lean").read_bytes() != (Q / "Q120Complete.lean").read_bytes():
        raise ValueError("changed public module")
    for name, digest in base.items():
        if checksum(lib / name) != digest:
            raise ValueError(f"changed dependency {name}")
    digest = sha256()
    sums, cpu, peak = Counter(), Counter(), Counter()
    for name in names:
        path = src / (name + ".lean")
        obj = lib / "Problem5/Work" / (name + ".olean")
        checked = receipts.get(name, out)
        record = load(checked / (name + ".json"))
        if (checksum(path), checksum(obj)) != (record["source"], record["object"]):
            raise ValueError(name)
        digest.update(path.name.encode() + b"\x00" + path.read_bytes())
        sums["source_bytes"] += path.stat().st_size
        sums["object_bytes"] += obj.stat().st_size
        sums["decisions"] += path.read_text().count("decide +kernel")
        for phase in ("compile", "kernel"):
            sums[phase + "_sum"] += record[phase]["seconds"]
            peak[phase + "_peak_rss"] = max(peak[phase + "_peak_rss"], record[phase]["peak_rss_bytes"])
            folder = out if phase == "compile" else checked
            text = (folder / f"{name}.{phase}.log").read_text()
            # Darwin /usr/bin/time -l has per-command CPU times rounded to hundredths.
            m = re.search(r"([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys", text)
            inst = re.search(r"(\d+)\s+instructions retired", text)
            if platform.system() == "Darwin":
                if not m or not inst:
                    raise ValueError(f"missing timing data for {name} {phase}")
                cpu[phase] += float(m[2]) + float(m[3])
                cpu[phase + "_instructions"] += int(inst[1])
    if digest.hexdigest() != info["sha256"] or info["export"] != EXPORT:
        raise ValueError("input or source hash")
    for k, v in (sums | peak).items():
        if split is not None:
            info[k] = round(v, 3)
        elif abs(info[k] - v) > 0.001:
            raise ValueError((k, info[k], v))
    info["combined_wall"] = round(info["compile_wall"] + info["kernel_wall"], 3)
    info["combined_sum"] = round(info["compile_sum"] + info["kernel_sum"], 3)
    if cpu:
        info.update({"cpu_" + k: round(v, 2) for k, v in cpu.items()})
        info["cpu_total"] = round(cpu["compile"] + cpu["kernel"], 2)
    return info


def dependencies():
    root = FORMAL / ".lake/build/lib/lean"
    base = {p.relative_to(root): checksum(p) for p in sorted(root.rglob("*.olean"))}
    if len(base) != 160:
        raise ValueError("use the clean Q120-only library described in RESUME.md")
    return base


def compare(old, new):
    base = dependencies()
    if (new / "axioms.log").read_bytes() != (old / "axioms.log").read_bytes():
        raise ValueError("different statement or axiom readback")
    a, b = totals(old, base), totals(new, base)
    if (a["mode"], b["mode"]) != ("baseline", "stream") or a["sha256"] != BASELINE:
        raise ValueError("unexpected replay")
    if a["lean"] != b["lean"] or a["workers"] != b["workers"]:
        raise ValueError("unmatched conditions")
    delta = {k: round(100 * (1 - b[k] / a[k]), 2) for k in a
             if isinstance(a[k], (int, float)) and a[k] and k != "workers" and k in b}
    print(json.dumps(dict(shared_objects=len(base), baseline=a, stream=b, reduction_percent=delta),
                     indent=2))


if __name__ == "__main__":
    compare(*map(Path, sys.argv[1:]))
