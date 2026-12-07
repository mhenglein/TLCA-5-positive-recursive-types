"""Replay the search over repeated application deletions from the 24-node witness."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
FORMAL = ROOT / "formal"
EMITTER = ROOT / "research/work/Q110/finite-typing"
sys.path.insert(0, str(EMITTER))
from residual_graphs import classify, lean_term, term_graph


def immutable(term):
    return term if isinstance(term, int) else (term[0], *(immutable(c) for c in term[1:]))


def one_step(term):
    if isinstance(term, int):
        return
    if term[0] == "lam":
        for body in one_step(term[1]):
            yield ("lam", body)
    else:
        _, fn, arg = term
        yield fn
        yield arg
        for next_fn in one_step(fn):
            yield ("app", next_fn, arg)
        for next_arg in one_step(arg):
            yield ("app", fn, next_arg)


def reachable(start):
    seen = {start}
    pending = [start]
    while pending:
        fresh = set(one_step(pending.pop())).difference(seen)
        seen.update(fresh)
        pending.extend(fresh)
    return seen


PROGRAM = r'''import Problem5.Work.Q116Pruning
import Problem5.Work.Q110FiniteTyping
import Problem5.Work.Q110OrdinaryEleven
import Problem5.Work.Q110Shorter
open Problem5 Problem5.Work

private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\"lam\"," ++ serial b ++ "]"
  | .app f u => "[\"app\"," ++ serial f ++ "," ++ serial u ++ "]"

#eval do
  IO.println (serial Q110Identity.witness)
  IO.println (serial Q110Shorter.shortWitness)
  for t in Q116Pruning.proper do
    let typed := Q110FiniteTyping.covered t || Q110OrdinaryEleven.ordinary t
    IO.println ("[" ++ serial t ++ "," ++ toString typed ++ "]")
'''


def main():
    result_modules = ["Problem5.Work.Q116PruningResult", "Problem5.Work.Q116PruningNegative"]
    subprocess.run(["lake", "build", *result_modules], cwd=FORMAL, check=True)
    out = subprocess.run(["lake", "env", "lean", "--stdin"], input=PROGRAM, text=True,
                         cwd=FORMAL, capture_output=True, check=True)
    source, one_gap, *rows = map(json.loads, out.stdout.splitlines())
    original = immutable(source)
    proper = {immutable(term) for term, _ in rows}
    if len(rows) != 381 or len(proper) != 381 or len(set(one_step(original))) != 15:
        raise ValueError("Expected 381 distinct proper prunings and 15 immediate prunings")
    if original in proper or reachable(original) != proper | {original}:
        raise ValueError("Lean and the independent one-step closure differ")

    negative, positive = [], []
    ordinary = 0
    for term, typed in rows:
        if typed:
            ordinary += 1
        else:
            verdict, _ = classify(term_graph(term)[0])
            if verdict == "negative_cycle":
                negative.append(term)
            elif verdict == "positive_recursive":
                positive.append(term)
            else:
                raise ValueError(f"Unexpected graph class {verdict}")
    if (ordinary, len(negative), len(positive), positive.count(one_gap)) != (314, 40, 27, 1):
        raise ValueError("Unexpected split of the 381 proper prunings")
    annotated = [t for t in positive if t != one_gap]
    checks = ["import Problem5.Work.Q116PruningResult", "open Problem5.Work",
              "set_option maxRecDepth 20000"]
    for name, terms in (("Q116PruningNegative.terms", negative),
                        ("Q116PruningPositive.terms", annotated)):
        raw = ",\n".join(lean_term(term) for term in terms)
        checks.append(f"example : {name} = [{raw}] := rfl")
    subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(checks)+"\n",
                   cwd=FORMAL, text=True, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "negative.json"
        path.write_text(json.dumps(negative))
        subprocess.run([sys.executable, "-B", str(Path(__file__).parent / "negative/certify_pruning.py"),
                        "--input", str(path)], cwd=ROOT, check=True)
    print("381 distinct proper prunings, including 15 direct deletions.")
    print("314 existing typing checks; 26 strict F certificates; one known Fω typing; 40 source exclusions.")


if __name__ == "__main__":
    main()
