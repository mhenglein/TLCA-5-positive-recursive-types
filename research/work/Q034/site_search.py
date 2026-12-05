"""Enumerate only the necessary syntactic site from Q034; sizes count raw syntax nodes."""
import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Q004"))
from signed_graph import certificate, has_cycle_inside, omega_filter, term_graph
from bottom_binders import binder_paths, find_typing


def apply(head, args):
    for arg in args:
        head = ("app", head, arg)
    return head


# The distinguished outer binder has index depth-1. Pure subterms omit it.
@cache
def pure_args(cost, depth):
    if cost == 0:
        return ((),)
    return tuple(
        (arg,) + rest
        for size in range(1, cost)
        for arg in pure(size, depth)
        for rest in pure_args(cost - 1 - size, depth)
    )


@cache
def pure(size, depth):
    if size < 1:
        return ()
    terms = [("lam", b) for b in pure(size - 1, depth + 1)]
    for args in pure_args(size - 1, depth):
        terms.extend(apply(i, args) for i in range(depth - 1))
    return tuple(terms)


def marked_args(cost, depth):
    # Exactly one argument contains the site. All earlier and later ones are pure.
    for before_cost in range(cost):
        for size in range(1, cost - before_cost):
            after_cost = cost - before_cost - size - 1
            for marked in bodies(size, depth):
                for before in pure_args(before_cost, depth):
                    for after in pure_args(after_cost, depth):
                        yield before + (marked,) + after


@cache
def bodies(size, depth):
    # z (lambda x.e) u requires at least six nodes in the body.
    if size < 6:
        return ()
    terms = [("lam", b) for b in bodies(size - 1, depth + 1)]
    # The unique site lies in an argument of an ordinary variable head.
    if depth > 1:
        for args in marked_args(size - 1, depth):
            terms.extend(apply(i, args) for i in range(depth - 1))
    # Or the marker itself is the neutral head. Its first argument is a lambda,
    # and there is at least one further argument. The variable head costs one.
    for first_size in range(2, size - 3 + 1):
        rest_cost = size - 2 - first_size
        for body in pure(first_size - 1, depth + 1):
            first = ("lam", body)
            for rest in pure_args(rest_cost, depth):
                if rest:
                    terms.append(apply(depth - 1, (first,) + rest))
    return tuple(terms)


IDENTITY = ("lam", 0)
OBSERVER = ("lam", ("app", 0, IDENTITY))


def run(size, mark_budget):
    counts = Counter()
    examples = {}
    bottom_found = []
    remaining = []
    for b in bodies(size - 1, 1):
        counts["site_bodies"] += 1
        operand = ("lam", b)
        nodes, _, _, _ = term_graph(operand)
        if has_cycle_inside(nodes, range(len(nodes))):
            continue
        counts["simple_operands"] += 1
        term = ("app", OBSERVER, operand)
        nodes, _, lambdas, calls = term_graph(term)
        category = omega_filter(nodes, lambdas, calls)
        counts[category] += 1
        if category == "unresolved":
            cert = find_typing(term, mark_budget)
            if cert is None:
                cert = find_typing(term, len(binder_paths(term)))
            if cert is None:
                # The constructor checks positivity and every local unfold equation.
                certificate(nodes)
                remaining.append(operand)
                counts["target_unknown"] += 1
            else:
                counts["checked_bottom_assignment"] += 1
                bottom_found.append([operand, cert["marked"]])
        if category in {"unfold_only", "fold_only", "indexed_mixed", "unresolved"}:
            examples.setdefault(category, operand)
    return {"size": size, "counts": dict(sorted(counts.items())), "examples": examples,
            "bottom_witnesses": bottom_found, "remaining": remaining}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min", type=int, default=2)
    parser.add_argument("--max", type=int, default=17)
    parser.add_argument("--marks", type=int, default=2)
    args = parser.parse_args()
    for n in range(args.min, args.max + 1):
        print(json.dumps(run(n, args.marks), separators=(",", ":")), flush=True)
