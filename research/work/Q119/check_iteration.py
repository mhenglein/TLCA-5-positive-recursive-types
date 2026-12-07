"""Match the higher-kinded client proofs to independently enumerated mixed edits."""
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
FORMAL = ROOT / "formal"
sys.path.insert(0, str(ROOT / "research/work/Q116"))
sys.path.insert(0, str(ROOT / "research/work/Q117"))
from check_prunings import immutable, one_step
from check_rebinding import name_binders, remove
from residual_graphs import classify, lean_term, term_graph


def size(term):
    return 1 if isinstance(term, int) else 1 + sum(size(part) for part in term[1:])


def mixed_edits(start):
    seen = {start}
    pending = [start]
    while pending:
        subject = pending.pop()
        sites = []
        named = name_binders(subject, (), (), sites)
        edits = set(one_step(subject))
        for site in sites:
            edits.update(remove(named, site, ()))
        fresh = edits - seen
        seen.update(fresh)
        pending.extend(fresh)
    return seen


def lean(source):
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=FORMAL, input=source,
                            text=True, capture_output=True)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    return result.stdout


HEADER = """import Problem5.Work.Q110Identity
import Problem5.Work.Q119Iteration
import Problem5.Work.Q119Captured
open Problem5 Problem5.Work
set_option maxRecDepth 10000
"""


def graph_positive_candidates():
    output = lean(HEADER + r'''
private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\"lam\"," ++ serial b ++ "]"
  | .app f u => "[\"app\"," ++ serial f ++ "," ++ serial u ++ "]"
#eval IO.println (serial Q110Identity.witness)
''')
    original = json.loads(output)
    family = mixed_edits(immutable(original))
    included = sorted((t for t in family if 15 <= size(t) < 24), key=lambda t: (size(t), str(t)))
    candidates = [t for t in included if classify(term_graph(t)[0])[0] == "positive_recursive"]
    if (len(family), len(included), len(candidates)) != (18780, 12985, 342):
        raise ValueError("The mixed-edit census differs from the expected family")
    return candidates


def main():
    subprocess.run(["lake", "build", "+Problem5.Work.Q110Identity", "+Problem5.Work.Q119Iteration",
                    "+Problem5.Work.Q119Captured"],
                   cwd=FORMAL, check=True)
    candidates = graph_positive_candidates()
    indices = json.loads(lean(HEADER + "#eval IO.println (toString Q119Iteration.mixedRows)\n"))
    if len(indices) != 34 or sorted(set(indices)) != indices or indices[-1] >= len(candidates):
        raise ValueError("The higher-kinded row indices are out of range or duplicated")
    raw = ",\n".join(lean_term(candidates[i]) for i in indices)
    lean(HEADER + f"example : Q119Iteration.mixedTerms = [{raw}] := rfl\n")
    captured = ",\n".join(lean_term(candidates[i]) for i in (151, 266, 267))
    lean(HEADER + "open Q119Captured in\n"
         + f"example : [subject .single, subject .double, subject .feed] = [{captured}] := rfl\n")
    print("34 iteration proofs and three captured-callback proofs match their mixed-edit subjects.")


if __name__ == "__main__":
    main()
