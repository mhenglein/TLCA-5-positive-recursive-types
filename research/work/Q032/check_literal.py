"""Check the named issue term against Lean's literal and the signed source graph."""

from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
sys.path.insert(0, str(root / "research/work/Q022/callbacks"))
from check_graphs import app, bind, compose, cyclic_nodes, identity, lam, literal, seed, witness
from signed_graph import certificate, classify, omega_filter, term_graph, verify


def both(y, v):
    return app(compose, app(y, v), app(v, y))


def lean(t):
    if isinstance(t, int):
        return f"(.var {t})"
    if t[0] == "lam":
        return f"(.lam {lean(t[1])})"
    return f"(.app {lean(t[1])} {lean(t[2])})"


def main():
    c = lam("p", both("p", "b"))
    t = lam("y", app("c", lam("z", both("z", "y"))))
    w = lam("y", both("y", "c"))
    v = lam("k", app(compose, app("k", "t"), app("w", "k")))
    joined = bind("b", seed, bind("c", c, bind("t", t, bind("w", w, v))))
    callback = lam("y", app("h", app("y", "v"), app("v", "y")))
    body = bind("s", lam("r", app("r", witness)), app("s", app("s", app("u", callback))))
    subject = literal(app(lam("u h", bind("v", joined, body)), identity))
    proof = ("import Problem5.Work.Q032JoinedCallback\n"
             f"example : Problem5.Work.Q032JoinedCallback.subject = {lean(subject)} := rfl\n")
    subprocess.run(["lake", "env", "lean", "--stdin"], input=proof, text=True,
                   cwd=root / "formal", check=True)
    nodes, output, producers, consumers = term_graph(subject)
    assert classify(nodes)[0] == "positive_recursive"
    assert omega_filter(nodes, producers, consumers) == "unresolved"
    verify(nodes, certificate(nodes))
    cyclic = cyclic_nodes(nodes)
    print(f"Literal equality and source certificate passed. {len(nodes)} nodes, root {output}.")
    print("Cyclic arrows", [(i, nodes[i]) for i in sorted(cyclic)])
    print("Cyclic nodes used as both lambda results and functions", sorted(cyclic & producers & consumers))


if __name__ == "__main__":
    main()
