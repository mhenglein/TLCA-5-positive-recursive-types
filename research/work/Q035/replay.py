"""Kernel-check the 160 direct target witnesses and 35 positive source judgments."""
from functools import cache
import json
from pathlib import Path
import subprocess
import sys

from inputs import SITES, operands

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "research/work/Q004"))
from replay_target import as_tree, lean_checks, raw_lean
from signed_graph import certificate, term_graph

OBSERVER = ("lam", ("app", 0, ("lam", 0)))


def positive_check(key, operand):
    """Construct a derivation against the literal term and graph types."""
    operand = as_tree(operand)
    term = ("app", OBSERVER, operand)
    subject = f"(.app Q031FixedObserver.observer {raw_lean(operand)})"
    return positive_term_check(key, term, subject)


def positive_term_check(key, term, subject):
    """Check a positive derivation of the supplied literal Lean subject."""
    nodes, root, _, _ = term_graph(term)
    types = certificate(nodes)
    lines = [f"namespace Case{key.replace('-', '_')}"]
    names = {}

    def type_name(expr, bound=()):
        tag = expr[0]
        if tag == "atom":
            rhs = f".var {len(bound) + expr[1]}"
        elif tag == "ref":
            rhs = f".var {bound.index(expr[1])}"
        elif tag == "arr":
            rhs = f".arr {type_name(expr[1], bound)} {type_name(expr[2], bound)}"
        else:
            rhs = f".mu {type_name(expr[2], (expr[1],) + bound)}"
        if rhs not in names:
            name = f"t{len(names)}"
            names[rhs] = name
            lines.append(f"private def {name} : Positive.Ty := {rhs}")
        return names[rhs]

    def body_type(v):
        _, name, body = types[v]
        return type_name(body, (name,))

    @cache
    def proof(t, expected, ctx):
        if isinstance(t, int):
            return "(.var rfl rfl)" if ctx[t] == expected else None
        if t[0] == "lam":
            if nodes[expected] is None:
                return None
            domain, result = nodes[expected]
            child = proof(t[1], result, (domain,) + ctx)
            if child is not None:
                return f"(.fold (b := {body_type(expected)}) rfl (.lam rfl {child}))"
            return None
        # Reconstruct middle types by matching the two subterms, independently
        # of how the graph builder associated occurrences with equivalence classes.
        for function, edge in enumerate(nodes):
            if edge is None or edge[1] != expected:
                continue
            fn = proof(t[1], function, ctx)
            arg = proof(t[2], edge[0], ctx)
            if fn is not None and arg is not None:
                return f"(.app (.unfold (b := {body_type(function)}) {fn}) {arg})"
        return None

    derivation = proof(term, root, ())
    if derivation is None:
        raise ValueError(f"{key}: no source derivation for literal term")
    result = type_name(types[root])
    lines += [f"example : Positive.HasType [] {subject} {result} := {derivation}",
              f"end Case{key.replace('-', '_')}"]
    return "\n".join(lines)


def check(program):
    subprocess.run(["lake", "env", "lean", "--stdin"], input=program, text=True,
                   cwd=ROOT / "formal", check=True)


def main():
    rows = list(map(json.loads, SITES.read_text().splitlines()))
    targets = [{"term": ("app", OBSERVER, term), "marked": marked}
               for row in rows for term, marked in row["bottom_witnesses"]]
    sources = list(operands())
    if (len(targets), len(sources)) != (160, 35):
        raise ValueError("The saved census does not match the two replay sets.")
    for start in range(0, len(targets), 32):
        check(lean_checks(targets[start:start + 32]))
    header = "import Problem5.Work.Q031FixedObserver\nopen Problem5 Problem5.Work\n"
    check(header + "example : Q031FixedObserver.observer = " + raw_lean(OBSERVER) + " := rfl\n")
    for start in range(0, len(sources), 7):
        check(header + "\n".join(positive_check(k, v) for k, v in sources[start:start + 7]))
    print(f"Kernel checked {len(targets)} literal Fω judgments and {len(sources)} positive source judgments.")


if __name__ == "__main__":
    main()
