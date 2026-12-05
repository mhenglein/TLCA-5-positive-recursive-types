"""Compare raw conflicts with quotient conflicts and kernel-replay two positive controls."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORK / "Q043"))
from graph_test import app, certificate, cyclic_nodes, lam, least_set, literal, omega_filter, term_graph
from replay_rings import incidence
from bottom_binders import find_typing
from inputs import operands
from replay import OBSERVER, check, lean_checks, positive_term_check, raw_lean
from sk_frontier import expand


def controls():
    g, x, h, k, j = "g x h k j".split()
    twice = lam("u", app(j, app("u", x), app("u", x)))
    single = literal(lam("g x h k j", app(k, app(h, g), app(h, app(g, x)),
        app(h, lam("b", g)), app(h, app(twice, g)))))
    f, q = "f", "q"
    wraps = app(lam("w u", app(q, app("u", "w"), app("u", "w"))), x)
    linked = literal(lam("f g x h j k q", app(k, app(h, f), app(h, app(f, g)),
        app(h, wraps), app(j, g), app(j, app(g, x)), app(j, lam("b", g)))))
    return (("OutsideCycle", single, False), ("OnCycle", linked, True))


def profile(term):
    nodes, _, producers, calls = term_graph(term)
    _, quotient = least_set(nodes, producers, calls)
    _, sites, lambdas, functions, _ = incidence(term)
    _, raw = least_set(sites, lambdas, functions)
    return len(quotient), len(raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    for name, term, on_cycle in controls():
        nodes, _, producers, calls = term_graph(term)
        _, conflicts = least_set(nodes, producers, calls)
        assert profile(term) == (1, 1)
        assert omega_filter(nodes, producers, calls) == "unresolved"
        assert (conflicts[0] in cyclic_nodes(nodes)) == on_cycle
        certificate(nodes)
        target = find_typing(term, budget=2)
        if target is None:
            raise ValueError(f"{name} has no target certificate with two marked binders")
        if args.lean:
            check("import Problem5.Work.Q031FixedObserver\nopen Problem5 Problem5.Work\n" +
                  positive_term_check(name, term, raw_lean(term)))
            check(lean_checks([{"term": term, "marked": target["marked"]}]))
        print(f"{name}: one raw and one graph conflict, cyclic={on_cycle}, target binders={target['marked']}")
    fixed = Counter(profile(("app", OBSERVER, v)) for _, v in operands())
    trees = WORK.parents[1] / "results/sk-witnesses.jsonl"
    sk = Counter(profile(expand(row["tree"])) for row in map(json.loads, trees.read_text().splitlines()))
    assert fixed == {(6, 1): 35}
    assert sum(sk.values()) == 224 and (min(n for n, _ in sk), max(n for n, _ in sk)) == (19, 27)
    print("The 35 fixed inputs have six quotient conflicts each. The 224 S/K inputs have 19 to 27.")
    print("PASS")


if __name__ == "__main__":
    main()
