"""Enumerate all closed binary S/K application trees through a leaf bound."""

import argparse
from collections import Counter
from contextlib import nullcontext
from functools import lru_cache
import json
from math import comb

from bottom_binders import find_typing
from signed_graph import Equations, omega_filter, term_graph
from spine_schemes import synth

S = ("lam", ("lam", ("lam", ("app", ("app", 2, 0), ("app", 1, 0)))))
K = ("lam", ("lam", 1))


@lru_cache(None)
def trees(n):
    return tuple(at_size(n))


def at_size(n):
    if n == 1:
        yield from ("S", "K")
        return
    for k in range(1, n):
        for f in trees(k):
            for u in trees(n - k):
                yield f, u


def display(t):
    if isinstance(t, str):
        return t
    f, u = t
    return display(f) + (u if isinstance(u, str) else "(" + display(u) + ")")


def expand(t):
    if isinstance(t, str):
        return S if t == "S" else K
    return "app", expand(t[0]), expand(t[1])


def graph(t):
    eq = Equations()

    def arr(a, b):
        return eq.node((a, b))

    def visit(t):
        if t == "K":
            a, b = eq.node(), eq.node()
            inner = arr(b, a)
            outer = arr(a, inner)
            eq.lambdas.update((outer, inner))
            return outer
        if t == "S":
            a, b, c = eq.node(), eq.node(), eq.node()
            fx = arr(b, c)
            f, g = arr(a, fx), arr(a, b)
            third = arr(a, c)
            second = arr(g, third)
            first = arr(f, second)
            eq.lambdas.update((first, second, third))
            eq.calls.update((f, fx, g))
            return first
        f, u = t
        fn, arg = visit(f), visit(u)
        result = eq.node()
        eq.equations.append((fn, arr(arg, result)))
        eq.calls.add(fn)
        return result

    return eq.graph(visit(t))


def replay_class(t, marked):
    """Route a graph survivor to an explicit System F proof or leave it unresolved."""
    if marked is not None:
        return "system_f_certificate"
    return "polymorphic_spine" if synth(t) else "unresolved"


def scan(n, literal=False, bottom_binders=2, out=None):
    totals = Counter()
    examples = []
    for t in at_size(n):
        nodes, _, lams, calls = graph(t)
        status = omega_filter(nodes, lams, calls)
        if literal:
            raw, _, ls, cs = term_graph(expand(t))
            if omega_filter(raw, ls, cs) != status:
                raise ValueError(f"literal graph mismatch for {display(t)}")
        if status == "unresolved":
            cert = find_typing(expand(t), bottom_binders)
            marked = cert["marked"] if cert is not None else None
            status = replay_class(t, marked)
            if out is not None:
                record = {
                    "tree": t,
                    "display": display(t),
                    "marked": marked,
                    "method": status,
                }
                print(json.dumps(record), file=out, flush=True)
        totals[status] += 1
        if status == "unresolved":
            examples.append(display(t))
    total = sum(totals.values())
    if total != 2**n * comb(2 * n - 2, n - 1) // n:
        raise ValueError(
            "enumeration does not match the number of labelled binary trees"
        )
    return {"leaves": n, "total": total, "counts": dict(totals), "examples": examples}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument(
        "--start", type=int, default=1, help="first leaf count to report"
    )
    parser.add_argument(
        "--literal",
        action="store_true",
        help="compare every classification with the literal lambda syntax",
    )
    parser.add_argument(
        "--bottom-binders",
        type=int,
        default=2,
        help="maximum number of ∀X.X binder assignments to try",
    )
    parser.add_argument(
        "--witnesses",
        help="write graph survivors with their target result and any binder marks",
    )
    args = parser.parse_args()
    if args.start < 1 or args.limit < args.start or args.bottom_binders < 0:
        parser.error("require 1 ≤ start ≤ limit and a nonnegative binder budget")
    stream = (
        open(args.witnesses, "w", encoding="utf-8") if args.witnesses else nullcontext()
    )
    with stream as out:
        for n in range(args.start, args.limit + 1):
            print(
                json.dumps(scan(n, args.literal, args.bottom_binders, out)), flush=True
            )


if __name__ == "__main__":
    main()
