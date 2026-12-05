"""Classify actual binder sites and replay every accepted ring in Curry System F."""
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys

from graph_test import HERE, least_set, ring
sys.path.insert(0, str(HERE / "Q035"))
from replay import positive_term_check, raw_lean


@dataclass
class Site:
    raw: object
    label: int
    children: tuple = ()
    binder: int | None = None


def incidence(term):
    # Only a variable and its declaration share a site. The abstraction and
    # application outputs are fresh. This test does not unify arrow equations.
    nodes = []
    functions, producers, free = set(), set(), {}

    def fresh():
        nodes.append(None)
        return len(nodes) - 1

    def visit(m, ctx):
        if isinstance(m, int):
            if m < len(ctx):
                return Site(m, ctx[m])
            index = m - len(ctx)
            if index not in free:
                free[index] = fresh()
            return Site(m, free[index])
        out = fresh()
        if m[0] == "lam":
            binder = fresh()
            body = visit(m[1], (binder,) + ctx)
            nodes[out] = (binder, body.label)
            producers.add(out)
            return Site(m, out, (body,), binder)
        fn, arg = visit(m[1], ctx), visit(m[2], ctx)
        functions.add(fn.label)
        return Site(m, out, (fn, arg))

    root = visit(term, ())
    return root, nodes, producers, functions, free


def case(n):
    term = ring(n)
    root, nodes, producers, functions, free = incidence(term)
    selected, conflicts = least_set(nodes, producers, functions)
    if free or conflicts:
        raise ValueError((n, free, conflicts))

    def bit(i):
        return "true" if i in selected else "false"

    def derivation(s):
        if isinstance(s.raw, int):
            return f"(.var (a := {bit(s.label)}) rfl)"
        if s.binder is not None:
            body, = s.children
            return (f"(.lam (a := {bit(s.binder)}) (b := {bit(body.label)}) (c := {bit(s.label)}) "
                    f"(by decide) {derivation(body)})")
        fn, arg = s.children
        return (f"(.app (a := {bit(arg.label)}) (b := {bit(s.label)}) (c := {bit(fn.label)}) "
                f"rfl {derivation(fn)} {derivation(arg)})")

    literal = raw_lean(term)
    name = f"ring{n}"
    out = [f"private def {name} : Term := {literal}",
           f"private theorem colored{n} : Colored (fun x : Bool => x = true) [] {name} {bit(root.label)} :=",
           derivation(root),
           f"example : ∃ t, Proper [] t ∧ SystemF [] [] {name} t := systemFTyping colored{n}"]
    if n <= 2:
        out.append(positive_term_check(f"Ring{n}", term, name))
    return "\n".join(out)


def main():
    header = ("import Problem5.Work.Q043ConsumerSets\n"
              "open Problem5 Problem5.Work Problem5.Work.Q043ConsumerSets\n"
              "set_option maxRecDepth 3200\n")
    for n in range(1, 13):
        subprocess.run(["lake", "env", "lean", "--stdin"], cwd=Path(HERE).parents[1] / "formal",
                       input=header + case(n) + "\n", text=True, check=True)
    print("Lean checked 12 literal Curry System F judgments and two positive source judgments.")


if __name__ == "__main__":
    main()
