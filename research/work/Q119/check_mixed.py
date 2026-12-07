"""Check every mixed-edit target certificate against its original subject."""
import json
import subprocess

from check_iteration import FORMAL, graph_positive_candidates, lean, lean_term


def main():
    subprocess.run(["lake", "build", "+Problem5.Work.Q119MixedResult", "+Problem5.Work.Q110Identity"],
                   cwd=FORMAL, check=True)
    rows = graph_positive_candidates()
    header = """import Problem5.Work.Q119MixedResult
open Problem5 Problem5.Work
set_option maxRecDepth 20000
"""
    order = json.loads(lean(header + "#eval IO.println (toString Q119MixedResult.indices)\n"))
    if sorted(order) != list(range(len(rows))):
        raise ValueError("The checked indices omit or repeat a graph-positive mixed-edit subject")
    raw = ",\n".join(lean_term(rows[i]) for i in order)
    lean(header + f"example : Q119MixedResult.candidates = [{raw}] := rfl\n")
    print("All 342 graph-positive mixed-edit subjects have checked Fω typings.")


if __name__ == "__main__":
    main()
