"""Produce Lean kernel checks for the literal S/K trees in a binder-witness JSONL file."""

import argparse
import json
from pathlib import Path

from bottom_binders import type_with_bottom
from sk_frontier import expand


def as_tree(t):
    if isinstance(t, (str, int)):
        return t
    return tuple(as_tree(x) for x in t)


def raw_lean(t):
    if isinstance(t, int):
        return f"(.var {t})"
    if t[0] == "lam":
        return f"(.lam {raw_lean(t[1])})"
    return f"(.app {raw_lean(t[1])} {raw_lean(t[2])})"


def lean_checks(witnesses):
    lines = [
        "import Problem5.Work.Q004",
        "open Problem5 Problem5.Work.Q004",
        "namespace Problem5.Work.FrontierReplay",
        "private def s : Term := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))",
        "private def k : Term := .lam (.lam (.var 1))",
    ]
    types = {}

    def ref(t):
        if t not in types:
            rhs = ".bot" if t == "bot" else f".arr {ref(t[0])} {ref(t[1])}"
            name = f"t{len(types)}"
            types[t] = name
            lines.append(f"private def {name} : FType := {rhs}")
        return types[t]

    def sk(t):
        return t.lower() if isinstance(t, str) else f"(.app {sk(t[0])} {sk(t[1])})"

    for n, witness in enumerate(witnesses):
        if witness["marked"] is None:
            raise ValueError("unresolved tree has no target certificate")
        if "term" in witness:
            raw = as_tree(witness["term"])
            literal = raw_lean(raw)
        else:
            tree = as_tree(witness["tree"])
            raw = expand(tree)
            literal = sk(tree)
        cert = type_with_bottom(raw, [tuple(p) for p in witness["marked"]])
        if cert is None:
            raise ValueError("recorded binder marking failed")

        def ann(t, path):
            if isinstance(t, int):
                return f"(.var {t} {ref(cert['types'][path])})"
            if t[0] == "lam":
                return f"(.lam {ref(cert['inputs'][path])} {ann(t[1], path + (0,))})"
            return f"(.app {ref(cert['types'][path])} {ann(t[1], path + (0,))} {ann(t[2], path + (1,))})"

        lines.append(f"private def cert{n} : Certificate := {ann(raw, ())}")
        lines.append(
            f"example : Omega.Typable {literal} := closedCertificate cert{n} rfl (by decide)"
        )
    lines.append("end Problem5.Work.FrontierReplay")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", nargs="+", type=Path)
    args = parser.parse_args()
    inputs = [
        json.loads(line) for p in args.witnesses for line in p.read_text().splitlines()
    ]
    print(lean_checks(inputs), end="")
