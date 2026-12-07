"""Compare all 642 strict System F subjects with the complete size-15 graph-positive export."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "research/work/Q110/finite-typing"))
from residual_graphs import lean_term


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="read a saved size-15 scout.py --show-terms export")
    args = parser.parse_args()
    output = (args.export.read_text() if args.export else subprocess.check_output(
        [sys.executable, "-B", str(HERE/"scout.py"), "15", "--show-terms"], cwd=ROOT, text=True))
    terms = [row["term"] for line in output.splitlines() if line.startswith("{")
             for row in [json.loads(line)] if row["verdict"] == "positive_recursive"]
    if len(terms) != 642 or len({json.dumps(t) for t in terms}) != 642:
        raise ValueError("Expected 642 distinct graph-positive subjects")
    if output.splitlines()[-4:] != ["Size 15, 72044 residual terms", "negative_cycle: 27724",
                                    "ordinary typing: 43678", "positive_recursive: 642"]:
        raise ValueError("Unexpected size-15 census")
    module = "Problem5.Work.Q118Positive"
    raw = ",\n".join(lean_term(t) for t in terms)
    program = (f"import {module}\nset_option maxRecDepth 30000\n"
               f"example : {module}.terms = [{raw}] := rfl\n")
    subprocess.run(["lake", "build", module], cwd=ROOT/"formal", check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT/"formal", input=program, text=True, check=True)
    print("All 642 distinct size-15 subjects match the strict F proofs in order.")


if __name__ == "__main__":
    main()
