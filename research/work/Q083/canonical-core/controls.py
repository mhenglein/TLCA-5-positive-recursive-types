"""Replay the wrapper and test for a second link on four distinct endpoints."""
import sys
from itertools import combinations
from pathlib import Path

WORK = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(WORK / "Q071"))
from graph import app, compare, lam, literal, quotient, raw

IDENTITY = lam("u", "u")
KESTREL = lam("u v", "u")
TWO = lam("f x", app("f", app("f", "x")))


def measure_case(n, head):
    subject = literal(app(lam("k", app("k", head, *([IDENTITY] * (n + 1)))), KESTREL))
    root, size, producers, _, triples = raw(subject)
    labels = quotient(size, producers, triples)
    outer, supplied = (labels[t.label] for t in root.children)
    report = compare(subject)
    relation = report["relational"]
    pairs = {(i, j) for i, j, _ in relation["producer_links"]}
    wrapper = (outer, supplied)
    assert outer != supplied and wrapper in pairs
    interior = {p for p in pairs if set(p).isdisjoint(wrapper)}
    matching = any(len(set(a + b)) == 4 for a, b in combinations(pairs, 2))
    return report["source"], len(relation["conflicts"]), len(pairs), interior, matching


def run():
    # Each formal is used as a function. The outer wrapper can link to many
    # conflicts while there is no link disjoint from its two special endpoints.
    for k in range(1, 13):
        names = [f"x{i}" for i in range(k)]
        head = lam(" ".join([*names, "sink"]), app("sink", *(app(x, IDENTITY) for x in names)))
        source, conflicts, pairs, interior, _ = measure_case(0, head)
        assert (source, conflicts, pairs, interior) == ("simple", k + 3, 2 * k + 3, set())
    print("Twelve simple examples: 4 through 15 conflicts; every link touches the wrapper.")

    for n, wanted in ((0, (3, 3, set(), False)), (1, (4, 6, {(4, 0)}, True))):
        source, conflicts, pairs, interior, matching = measure_case(n, IDENTITY)
        assert source == "simple" and (conflicts, pairs, interior, matching) == wanted
    print("Identity feeds of length 0 and 1: only the latter has a disjoint interior link.")

    source, conflicts, _, interior, matching = measure_case(1, lam("z", app("z", TWO, TWO, KESTREL)))
    assert source == "positive_recursive" and conflicts == 8 and matching
    assert {(4, 7), (10, 12)} <= interior
    print("The positive-recursive numeral control has eight conflicts and a surviving interior link.")


if __name__ == "__main__":
    run()
