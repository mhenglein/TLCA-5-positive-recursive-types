"""Check the size-15 control or size-16 run. This script supplies no proof of a bound."""
import argparse
from collections import Counter
import hashlib
import json
import os
import resource
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FORMAL = ROOT / "formal"
sys.path.insert(0, str(HERE.parent / "head"))
from combined import accepts, survivors
sys.path.insert(0, str(ROOT / "research/work/Q118"))
from scout import classify, term_graph, measure, quotient, raw
sys.path.insert(0, str(ROOT / "research/work/Q118/negative-replay"))
from certify_fifteen import read_export


def levels(t, depth):
    if isinstance(t, int):
        if not 0 <= t < depth:
            raise ValueError("bad scope")
        return depth - 1 - t
    if t[0] == "lam":
        return (levels(t[1], depth + 1),)
    if t[0] == "app":
        return levels(t[1], depth), levels(t[2], depth)
    raise ValueError(t)


def occurrences(t, index=0):
    if isinstance(t, int):
        return int(t == index)
    if t[0] == "lam":
        return occurrences(t[1], index + 1)
    return occurrences(t[1], index) + occurrences(t[2], index)


def closed(t, depth=0):
    if isinstance(t, int):
        return t < depth
    if t[0] == "lam":
        return closed(t[1], depth + 1)
    return closed(t[1], depth) and closed(t[2], depth)


def removable(t):
    if isinstance(t, int):
        return False
    if t[0] == "lam":
        return removable(t[1])
    _, f, u = t
    if not isinstance(f, int) and f[0] == "lam":
        uses = occurrences(f[1])
        if isinstance(u, int) or uses == 1 or (uses == 0 and closed(u)):
            return True
    return removable(f) or removable(u)


def summarize(n, lines, control=None, emit=False):
    seen = set()
    counts, heads, kept = Counter(), Counter(), Counter()
    digest = hashlib.sha256()
    expected_row = n - 1
    for line in lines:
        if line.startswith("row "):
            k, total, early, ordinary = map(int, line.split()[1:])
            if k != expected_row or total != early + ordinary + len(seen):
                raise ValueError(line)
            expected_row -= 1
            continue
        flag, line = line.split(" ", 1)
        t = json.loads(line)
        cut = removable(t)
        if flag != ("cut" if cut else "keep"):
            raise ValueError("redex predicate disagreement")
        key = levels(t, 0)
        if not accepts(key) or key in seen:
            raise ValueError("duplicate or rejected residual")
        seen.add(key)
        digest.update((line + "\n").encode())
        graph, _, _, _ = term_graph(t)
        verdict, walk = classify(graph)
        if verdict == "negative_cycle":
            for i, (start, side, end) in enumerate(walk):
                if start != walk[i-1][2] or graph[start][0 if side == "input" else 1] != end:
                    raise ValueError("bad cycle")
            if sum(side == "input" for _, side, _ in walk) % 2 != 1:
                raise ValueError("even input parity")
        elif verdict == "positive_recursive":
            _, size, producers, calls, triples = raw(t)
            classes = quotient(size, producers, triples)
            if not cut:
                heads[len(measure(classes, producers, calls, triples)["conflicts"])] += 1
        else:
            raise ValueError(f"Unexpected graph classification {verdict}. Census incomplete.")
        counts[verdict] += 1
        if cut:
            continue
        kept[verdict] += 1
        if emit:
            print(json.dumps(dict(term=t, graph=graph, verdict=verdict, walk=walk)))
    if expected_row != -1 or total != survivors(n):
        raise ValueError("incomplete enumeration or wrong count")
    if control:
        read_export(control)
        all_terms = (levels(json.loads(line)["term"], 0) for line in control.read_bytes().splitlines()
                     if line.startswith(b"{"))
        if seen != {m for m in all_terms if accepts(m)}:
            raise ValueError("disagreement with the original size-15 residual subjects")
        print("Size-15 subject comparison PASS")
    print(n, total, early, ordinary, dict(counts))
    print("After redex cuts", dict(kept), "positive by conflicts", dict(sorted(heads.items())))
    print("Residual term SHA-256", digest.hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=[15, 16])
    parser.add_argument("--control", type=Path, help="canonical C160 JSONL for size 15")
    parser.add_argument("--show-terms", action="store_true")
    args = parser.parse_args()
    if args.control and args.size != 15:
        parser.error("the C160 comparison applies only at size 15")
    os.environ["LEAN_NUM_THREADS"] = "1"
    soft, hard = resource.getrlimit(resource.RLIMIT_CPU)
    resource.setrlimit(resource.RLIMIT_CPU, (600 if soft == resource.RLIM_INFINITY else min(soft, 600), hard))
    subprocess.run(["lake", "build", "Problem5.Work.Q110SixteenCuts",
                    "Problem5.Work.Q110OrdinaryEleven"], cwd=FORMAL, check=True, stdout=sys.stderr)
    code = (HERE / "scan.lean").read_text() + f"#eval scan {args.size}\n"
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=FORMAL,
                            input=code, text=True, check=True, stdout=subprocess.PIPE)
    summarize(args.size, result.stdout.splitlines(), args.control, args.show_terms)
