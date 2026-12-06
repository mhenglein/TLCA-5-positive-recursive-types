"""Check the principal source graph of the exact closed Lean witness."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research/work/Q055"))
from graph import app, classify, lam, returns_to, term_graph


def lean_syntax(m):
    if isinstance(m, int):
        return f"(.var {m})"
    if m[0] == "lam":
        return f"(.lam {lean_syntax(m[1])})"
    return f"(.app {lean_syntax(m[1])} {lean_syntax(m[2])})"


def main():
    push = lam(lam(1))
    sharing = app(app(0, lam(app(0, 3))), app(app(0, push), 1))
    callback = lam(lam(app(1, lam(app(2, app(2, 1))))))
    term = lam(lam(app(lam(sharing), callback)))
    # Lean checks that the term sent to the graph constructor is exactly M.
    formal = ROOT / "formal"
    subprocess.run(["lake", "build", "Problem5.Work.Q109Witness"], cwd=formal, check=True)
    source = ("import Problem5.Work.Q109Witness\n"
              f"example : Problem5.Work.Q109Witness.witness = {lean_syntax(term)} := rfl\n")
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=formal, input=source, text=True, check=True)

    nodes, root, lambdas, calls = term_graph(term)
    assert nodes == [(2, 5), (0, 4), (4, 4), None, (3, 4), (4, 4), (4, 4), (3, 6)]
    cyclic = [v for v in range(len(nodes)) if returns_to(nodes, v)]
    assert root == 7 and cyclic == [4]
    assert nodes[4] == (3, 4) and nodes[3] is None
    assert 4 in lambdas & calls
    assert classify(nodes) == ("positive_recursive", [])
    print("8 vertices. Only vertex 4 is cyclic. Its input 3 is a leaf. "
          "Its output is 4. It is both a lambda result and a call head.")


if __name__ == "__main__":
    main()
