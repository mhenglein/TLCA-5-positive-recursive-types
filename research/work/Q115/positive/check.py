"""Compare the proved strict F subjects with the exact size-fourteen graph-positive export."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
EMITTER = ROOT / "research/work/Q110/finite-typing/residual_graphs.py"
sys.path.insert(0, str(EMITTER.parent))
from residual_graphs import lean_term

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="read a saved size-fourteen --show-terms export")
    args = parser.parse_args()
    output = (args.export.read_text() if args.export else
              subprocess.check_output([sys.executable, "-B", str(EMITTER), "14", "--show-terms"],
                                      text=True, cwd=ROOT))
    rows = (json.loads(s) for s in output.splitlines() if s.startswith("{"))
    terms = [r["term"] for r in rows if r["verdict"] == "positive_recursive"]
    if len({json.dumps(m) for m in terms}) != len(terms) or len(terms) != 98:
        raise ValueError("Expected 98 different raw terms")
    expressions = ",\n".join(lean_term(m) for m in terms)
    program = ("import Problem5.Work.Q115Positive\n"
               "open Problem5.Work.Q115Positive\nset_option maxRecDepth 10000\n"
               f"example : terms = [{expressions}] := rfl\n")
    formal = ROOT / "formal"
    subprocess.run(["lake", "build", "Problem5.Work.Q115Positive"], cwd=formal, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=formal, input=program, text=True, check=True)
    print("The strict F certificate subjects match all 98 raw terms in order.")

if __name__ == "__main__":
    main()
