"""Check the four-producer control and enumerate all closed terms through a given size."""
import argparse
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Q071"))
from graph import app, check, compare, lam, literal, measure, quotient, raw, raw_lean
from signed_graph import classify, term_graph


def control():
    const = lam("x", "p")
    uses = app("k", app("f", "g"), app("g", "f"))
    return literal(lam("p k", app(lam("f", app(lam("g", uses), const)), const)))


def mutual(links):
    pairs = {(a,b) for a,b,_ in links}
    return {(a,b) for a,b in pairs if a < b and (b,a) in pairs}


@cache
def terms(n, depth):
    if n == 1:
        return tuple(range(depth))
    result = [("lam", t) for t in terms(n - 1, depth + 1)]
    for size_fn in range(1, n - 1):
        for fn in terms(size_fn, depth):
            result.extend(("app", fn, arg) for arg in terms(n - size_fn - 1, depth))
    return tuple(result)


@cache
def term_count(n, depth):
    if n == 1:
        return depth
    return term_count(n - 1, depth + 1) + sum(
        term_count(i, depth) * term_count(n - 1 - i, depth) for i in range(1, n - 1))


def census(limit):
    totals = Counter()
    for n in range(1, limit + 1):
        row = Counter()
        for t in terms(n, 0):
            row["terms"] += 1
            nodes, _, _, _ = term_graph(t)
            status, _ = classify(nodes)
            row[status] += 1
            if status == "negative_cycle":
                continue
            _, size, producers, uses, triples = raw(t)
            if len(producers) < 2 or not uses:
                continue
            graph = measure(quotient(size, producers, triples), producers, uses, triples)
            if mutual(graph["producer_links"]):
                row["reciprocal"] += 1
                if len(graph["conflicts"]) == 2:
                    row["two"] += 1
        assert row["terms"] == term_count(n, 0)
        totals.update(row)
        print(n, dict(row))
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, metavar="SIZE", help="enumerate all closed terms of at most SIZE raw nodes")
    parser.add_argument("--lean", action="store_true", help="match the literal to the checked source and target term")
    args = parser.parse_args()
    t = control()
    graph = compare(t)
    assert graph["source"] == "positive_recursive"
    assert (graph["relational"]["classes"], graph["relational"]["conflicts"]) == (10, [5, 6, 8, 9])
    assert graph["relational"]["producer_links"] == [(5,6,0),(6,9,0),(8,9,0),(9,6,0)]
    assert mutual(graph["relational"]["producer_links"]) == {(6,9)}
    print("Positive recursive control: ten classes, four conflicting heads, reciprocal links 6↔9.")
    if args.lean:
        check("import Problem5.Work.Q075Reciprocal\nopen Problem5 Problem5.Work\n"
              f"example : Q075Reciprocal.subject = {raw_lean(t)} := rfl\n")
    if args.through is not None:
        if args.through < 1:
            parser.error("SIZE must be positive.")
        totals = census(args.through)
        print("Totals", dict(totals))
        if args.through == 12:
            assert totals["terms"] == 173442 and totals["reciprocal"] == 0


if __name__ == "__main__":
    main()
