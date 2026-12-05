"""Check the literal universal observer controls and their positive signed graphs."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "research/work/Q004"))
from replay_target import raw_lean
from signed_graph import classify, term_graph

I = ("lam", 0)
K = ("lam", ("lam", 1))
W = ("lam", ("lam", ("app", 1, 1)))


def encode(m, lam, app):
    if isinstance(m, int):
        return m
    if m[0] == "lam":
        return ("app", lam, ("lam", encode(m[1], lam + 1, app + 1)))
    return ("app", ("app", app, encode(m[1], lam, app)), encode(m[2], lam, app))


def subject(m):
    h = ("lam", ("lam", encode(m, 1, 0)))
    v = ("lam", ("app", ("app", ("app", 0, h), I), I))
    return ("app", ("lam", ("app", 0, I)), v)


def main():
    code = ["import Problem5.Work.Q037UniversalObserver", "open Problem5 Problem5.Work"]
    for name, lean_name, m, expected in [
        ("I", "Term.identity", I, ("simple", [])),
        ("K", "Term.kestrel", K, ("negative_cycle", [[5, "input", 5]])),
        ("W W", "Q028PrefixObstruction.pair", ("app", W, W), ("negative_cycle", [[5, "input", 5]])),
    ]:
        t = subject(m)
        code.append(f"example : Q037UniversalObserver.subject {lean_name} = {raw_lean(t)} := rfl")
        graph, _, _, _ = term_graph(t)
        outcome = classify(graph)
        if outcome != expected:
            raise ValueError((name, expected, outcome))
        print(name, *outcome)
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT / "formal",
                   input="\n".join(code) + "\n", text=True, check=True)


if __name__ == "__main__":
    main()
