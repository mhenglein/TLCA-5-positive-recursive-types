"""Check the mixed candidates against the repository's existing target cover.

This script sends the exact raw subjects to Lean over stdin, so no generated
source file or global table is changed.  ``covered`` and ``ordinary`` are the
two sound bounded target tests from Q110; a residual is only an unresolved
search row, never a negative result.
"""

import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
FORMAL = ROOT / "formal"
sys.path.insert(0, str(ROOT / "research/work/Q110/finite-typing"))
from residual_graphs import lean_term


def main():
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/tmp/q112-combined-large.json")
    terms = json.loads(source.read_text())
    rows = []
    for term in terms:
        # The graph-positive rows are the only possible source candidates.
        # Recompute this classification here rather than trusting a private file.
        from signed_graph import classify, term_graph
        if classify(term_graph(term)[0])[0] == "positive_recursive":
            rows.append(term)
    program = """import Problem5.Work.Q110FiniteTyping
import Problem5.Work.Q110OrdinaryEleven
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
open Problem5 Problem5.Work
open Q110FiniteTyping (covered)
open Q110OrdinaryEleven (ordinary)
private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\\\"lam\\\"," ++ serial b ++ "]"
  | .app f u => "[\\\"app\\\"," ++ serial f ++ "," ++ serial u ++ "]"
#eval do
"""
    for term in rows:
        program += (
            f'  let m : Term := {lean_term(term)}\n'
            f'  IO.println ((if covered m then "covered" else if ordinary m then "ordinary" else "residual") ++ " " ++ serial m)\n'
        )
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=FORMAL,
                            input=program, text=True, capture_output=True)
    if result.returncode:
        print(result.stdout)
        print(result.stderr, file=sys.stderr)
        raise SystemExit(result.returncode)
    statuses = [line.split(" ", 1)[0] for line in result.stdout.splitlines()
                if line.startswith(("covered ", "ordinary ", "residual "))]
    if len(statuses) != len(rows):
        raise AssertionError((len(rows), len(statuses), result.stdout[-1000:]))
    counts = Counter(statuses)
    print("graph-positive rows", len(rows))
    print("existing target checks", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
