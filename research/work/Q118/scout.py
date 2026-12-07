"""Enumerate exact-size residuals by binder depth and compare the count to a separate recurrence."""
import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
FORMAL = ROOT / "formal"
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "research/work/Q110/finite-typing"))
from residual_graphs import classify, term_graph

sys.path.insert(0, str(ROOT / "research/work/Q071"))
from graph import measure, quotient, raw


@cache
def count(n, depth):
    if n == 0:
        return 0
    if n == 1:
        return depth
    return count(n-1, depth+1) + sum(count(left, depth)*count(n-left-1, depth)
                                    for left in range(1, n-1))


def summarize(size, lines, show):
    kinds, heads = Counter(), Counter()
    seen = set()
    totals = None
    for line in lines:
        if line.startswith("row "):
            continue
        if line.startswith("total "):
            match = re.fullmatch(r"total \((\d+), \((\d+), (\d+)\)\)", line)
            if match is None:
                raise ValueError(f"Bad census totals: {line}")
            totals = tuple(map(int, match.groups()))
            continue
        if not line:
            continue
        term = json.loads(line)
        key = json.dumps(term, separators=(",", ":"))
        if key in seen:
            raise ValueError("A residual subject occurred twice")
        seen.add(key)
        graph, _, _, _ = term_graph(term)
        verdict, walk = classify(graph)
        if verdict == "negative_cycle":
            for i, (start, side, end) in enumerate(walk):
                if start != walk[i-1][2] or graph[start][0 if side == "input" else 1] != end:
                    raise ValueError("The reported walk does not follow the signed graph")
            if sum(side == "input" for _, side, _ in walk) % 2 != 1:
                raise ValueError("The reported walk has even input parity")
        elif verdict == "positive_recursive":
            _, n, producers, calls, triples = raw(term)
            classes = quotient(n, producers, triples)
            heads[len(measure(classes, producers, calls, triples)["conflicts"])] += 1
        kinds[verdict] += 1
        if show:
            print(json.dumps(dict(term=term, graph=graph, verdict=verdict, walk=walk)))
    if totals is None:
        raise ValueError("Enumeration did not finish")
    total, covered, ordinary = totals
    if total != count(size, 0) or total != covered + ordinary + len(seen):
        raise ValueError(f"Inconsistent census {totals}")
    print(f"Closed terms: {total}. First typing test: {covered}.")
    print(f"Graph-positive subjects by conflicting heads: {dict(sorted(heads.items()))}")
    print(f"Size {size}, {total-covered} residual terms")
    kinds["ordinary typing"] = ordinary
    for key, n in sorted(kinds.items()):
        print(f"{key}: {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    parser.add_argument("--show-terms", action="store_true", help="print raw subjects and signed graphs as JSONL")
    args = parser.parse_args()
    if args.size < 1:
        parser.error("size must be positive")
    subprocess.run(["lake", "build", "Problem5.Work.Q110FiniteTyping", "Problem5.Work.Q110OrdinaryEleven"],
                   cwd=FORMAL, check=True, stdout=sys.stderr)
    program = (HERE / "scan.lean").read_text().rstrip() + f"\n#eval scan {args.size}\n"
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=FORMAL, input=program,
                         text=True, stdout=subprocess.PIPE, check=True)
    summarize(args.size, run.stdout.splitlines(), args.show_terms)


if __name__ == "__main__":
    main()
