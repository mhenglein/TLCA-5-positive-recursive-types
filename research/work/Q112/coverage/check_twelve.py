"""Check the exact size-twelve proof list against the independent graph export."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
EXPORT = ROOT / "research/work/Q110/finite-typing/residual_graphs.py"
sys.path.insert(0, str(EXPORT.parent))
from residual_graphs import lean_term


def main():
    output = subprocess.check_output(
        [sys.executable, "-B", str(EXPORT), "12", "--show-terms"], cwd=ROOT, text=True
    )
    rows = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
    assert len(rows) == 101 and all(row["verdict"] == "negative_cycle" for row in rows)
    assert len({json.dumps(row["term"]) for row in rows}) == len(rows)
    syntax = ",\n".join(lean_term(row["term"]) for row in rows)
    program = (
        "import Problem5.Work.Q112NegativeTwelve\n"
        "open Problem5 Problem5.Work.Q112NegativeTwelve\n"
        "set_option maxRecDepth 10000\n"
        f"example : negativeCases = [{syntax}] := rfl\n"
        "example : negativeCases.length = 101 := rfl\n"
    )
    formal = ROOT / "formal"
    subprocess.run(["lake", "build", "Problem5.Work.Q112NegativeTwelve"], cwd=formal, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=formal, input=program,
                   text=True, check=True)
    for line in output.splitlines():
        if not line.startswith("{"):
            print(line)
    print("All 101 distinct proof subjects match the Lean residual export in order.")


if __name__ == "__main__":
    main()
