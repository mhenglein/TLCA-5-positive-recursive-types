"""Compute residual lists only. No computational count proves a bound."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[3] / "formal"
sys.path.insert(0, str(HERE.parent / "sixteen"))
sys.path.insert(0, str(HERE.parent / "spine"))
from restricted import levels, accepts, removable, classify, term_graph
from combined import apps
from compare import conflicts, HASHES


def size(t):
    return 1 if isinstance(t, int) else 1 + sum(size(v) for v in t[1:])


def canonical(t):
    return json.dumps(t, separators=(",", ":")) + "\n"


def control(path):
    ordered = []
    hashes = {k: hashlib.sha256() for k in HASHES}
    for line in path.read_text().splitlines():
        if not line.startswith("{"):
            continue
        row = json.loads(line)
        m = row["term"]
        hashes[row["verdict"]].update(canonical(m).encode())
        if not set(conflicts(m)):
            ordered.append(canonical(m))
    if {k: h.hexdigest() for k, h in hashes.items()} != HASHES:
        raise ValueError("Expected the C167 size-16 export")
    return ordered


def check(n, raw_path, out, reference):
    totals = [0] * 5
    counts = Counter()
    hashes = {k: hashlib.sha256() for k in HASHES}
    expected = n - 1
    seen = set()
    ordered = []
    this_row = 0
    with raw_path.open() as stream, out.open("x") as output:
        for line in stream:
            if line.startswith("row "):
                k, total, early, ordinary, cuts, spine = map(int, line.split()[1:])
                if k != expected or total != apps(n-k, k) or total != early+ordinary+cuts+spine+this_row:
                    raise ValueError((line, expected, this_row))
                totals = [x+y for x, y in zip(totals, [total, early, ordinary, cuts, spine], strict=True)]
                this_row = 0
                expected -= 1
                continue
            m = json.loads(line)
            core = m
            for _ in range(expected):
                if isinstance(core, int) or core[0] != "lam":
                    raise ValueError("short prefix")
                core = core[1]
            if isinstance(core, int) or core[0] != "app":
                raise ValueError("expected first application")
            if size(m) != n or not accepts(levels(m, 0)) or removable(m) or set(conflicts(m)):
                raise ValueError("unexpected survivor")
            if line != canonical(m) or line in seen:
                raise ValueError("duplicate or noncanonical term")
            seen.add(line)
            ordered.append(line)
            this_row += 1
            graph, _, _, _ = term_graph(m)
            verdict, walk = classify(graph)
            if verdict == "negative_cycle":
                if not walk or sum(side == "input" for _, side, _ in walk) % 2 != 1:
                    raise ValueError("missing odd walk")
                for idx, (start, side, end) in enumerate(walk):
                    if side not in ("input", "output") or start != walk[idx-1][2] or graph[start][side == "output"] != end:
                        raise ValueError("invalid walk")
            elif verdict != "positive_recursive":
                raise ValueError("unknown verdict")
            counts[verdict] += 1
            hashes[verdict].update(line.encode())
            output.write(json.dumps(dict(term=m, graph=graph, verdict=verdict, walk=walk)) + "\n")
    if expected != -1 or this_row or sum(totals[1:]) + len(seen) != totals[0]:
        raise ValueError("incomplete scan")
    if n == 16 and (ordered != reference or totals != [1372734, 1301261, 8316, 34727, 21884]):
        raise ValueError("size-16 comparison failed")
    print(n, "counts", totals, dict(counts), flush=True)
    print(n, "hashes", {k: h.hexdigest() for k, h in hashes.items()}, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size16", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.exists() or out.is_relative_to(FORMAL.parent):
        parser.error("choose a new output directory outside the repository")
    out.mkdir(parents=True)
    os.environ["LEAN_NUM_THREADS"] = "1"
    soft, hard = resource.getrlimit(resource.RLIMIT_CPU)
    resource.setrlimit(resource.RLIMIT_CPU, (600 if soft < 0 else min(soft, 600), hard))
    names = ["Q110SixteenCuts", "Q110Spine", "Q110OrdinaryEleven"]
    subprocess.run(["lake", "build", *["Problem5.Work."+m for m in names]], cwd=FORMAL, check=True)
    reference = control(args.size16)
    for n in [16, 17]:
        raw_path = out / f"raw{n}"
        with raw_path.open("x") as log:
            subprocess.run(["lake", "env", "lean", "--run", HERE / "scan.lean", str(n)],
                           cwd=FORMAL, check=True, stdout=log)
        check(n, raw_path, out / f"size{n}.jsonl", reference)
    print("PASS computational comparison only")


if __name__ == "__main__":
    main()
