"""List the finite Lean residual terms and inspect their positive constraint graphs."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research/work/Q004"))
from signed_graph import classify, term_graph


def run(size, show):
    # The term list and ordinary typings are computed by the same functions
    # whose completeness and soundness statements are checked in Lean.
    program = r'''import Problem5.Work.Q110FiniteTyping
import Problem5.Work.Q110OrdinaryEleven
open Problem5 Problem5.Work.Q110FiniteTyping Problem5.Work.Q110OrdinaryEleven
private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\"lam\"," ++ serial b ++ "]"
  | .app f u => "[\"app\"," ++ serial f ++ "," ++ serial u ++ "]"
#eval do
  for m in unresolvedAt SIZE do
    IO.println ("[" ++ serial m ++ "," ++ toString (ordinary m) ++ "]")
'''.replace("SIZE", str(size))
    formal = ROOT / "formal"
    subprocess.run(["lake", "build", "Problem5.Work.Q110FiniteTyping", "Problem5.Work.Q110OrdinaryEleven"],
                   cwd=formal, check=True, stdout=sys.stderr)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=formal, input=program,
                            check=True, capture_output=True, text=True)
    counter = Counter()
    for row in result.stdout.splitlines():
        term, typed = json.loads(row)
        if typed:
            counter["ordinary typing"] += 1
            continue
        graph, _, _, _ = term_graph(term)
        verdict, walk = classify(graph)
        if verdict == "negative_cycle":
            for i, (start, side, end) in enumerate(walk):
                assert start == walk[i - 1][2]
                assert graph[start][0 if side == "input" else 1] == end
            assert sum(side == "input" for _, side, _ in walk) % 2 == 1
        counter[verdict] += 1
        if show:
            print(json.dumps(dict(term=term, graph=graph, verdict=verdict, walk=walk)))
    print(f"Size {size}, {sum(counter.values())} residual terms")
    for name, n in sorted(counter.items()):
        print(f"{name}: {n}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    parser.add_argument("--show-terms", action="store_true", help="include each remaining term and its graph")
    args = parser.parse_args()
    if args.size < 0:
        parser.error("size must be nonnegative")
    run(args.size, args.show_terms)
