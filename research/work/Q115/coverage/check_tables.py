"""Check both size-fourteen proof tables against a fresh raw residual export."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
EMITTER = ROOT / "research/work/Q110/finite-typing/residual_graphs.py"
sys.path.insert(0, str(EMITTER.parent))
from residual_graphs import lean_term

sys.path.insert(0, str(ROOT / "research/work/Q071"))
from graph import measure, quotient, raw


def conflict_count(term):
    _, n, producers, calls, triples = raw(term)
    classes = quotient(n, producers, triples)
    return len(measure(classes, producers, calls, triples)["conflicts"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="use a saved size-fourteen --show-terms export")
    args = parser.parse_args()
    output = (args.export.read_text() if args.export else
              subprocess.check_output([sys.executable, "-B", str(EMITTER), "14", "--show-terms"],
                                      text=True, cwd=ROOT))
    rows = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
    counts = Counter(row["verdict"] for row in rows)
    if counts != {"negative_cycle": 4897, "positive_recursive": 98}:
        raise ValueError(f"Unexpected exceptional subjects: {counts}")
    if len({json.dumps(row["term"]) for row in rows}) != len(rows):
        raise ValueError("Repeated exceptional subject")
    tails = output.splitlines()[-4:]
    expected = ["Size 14, 12706 residual terms", "negative_cycle: 4897", "ordinary typing: 7711",
                "positive_recursive: 98"]
    if tails != expected:
        raise ValueError(f"Unexpected residual summary: {tails}")
    negative = "Problem5.Work.Q115NegativeFourteen"
    positive = "Problem5.Work.Q115Positive"
    four = "Problem5.Work.Q115Four"
    program = [f"import {negative}", f"import {positive}", f"import {four}", "set_option maxRecDepth 100000",
               "set_option maxHeartbeats 100000000"]
    for verdict, table in (("negative_cycle", negative + ".negativeCases"),
                           ("positive_recursive", positive + ".terms")):
        terms = ",\n".join(lean_term(row["term"]) for row in rows if row["verdict"] == verdict)
        program.append(f"example : {table} = [{terms}] := rfl")
    positives = [r["term"] for r in rows if r["verdict"] == "positive_recursive"]
    indices = [i for i, term in enumerate(positives) if conflict_count(term) == 4]
    if len(indices) != 19:
        raise ValueError(f"Unexpected four-head indices: {indices}")
    program.append(f"example : {four}.fourHeadIndices = {indices} := rfl")
    for i in (66, 67, 96, 97):
        program.append(f"example : {four}.candidate{i} = {lean_term(positives[i])} := rfl")
    program.append(f"example : Problem5.Term.app Problem5.Term.two {four}.c69 = {lean_term(positives[69])} := rfl")
    formal = ROOT / "formal"
    subprocess.run(["lake", "build", negative, positive, four], cwd=formal, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=formal,
                   input="\n".join(program) + "\n", text=True, check=True)
    print("Both Lean tables match all 4,995 distinct subjects in export order.")
    print("The 19 four-head indices and five independent target typings match their raw terms.")
    print("\n".join(expected))


if __name__ == "__main__":
    main()
