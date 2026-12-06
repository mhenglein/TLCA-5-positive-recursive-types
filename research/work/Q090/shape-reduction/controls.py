"""Check arithmetic, raw beta normal forms, and the positive graph on small numeral trees."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q089" / "rechoose"))
from controls import app, lam, step, term_graph, certificate


def church(n):
    body = 0
    for _ in range(n):
        body = app(1, body)
    return lam(lam(body))


def normal(t):
    for _ in range(2000):
        nxt = step(t)
        if nxt is None:
            return t
        t = nxt
    raise AssertionError("normalizer exhausted the control budget")


def main():
    trees = {1: [(church(i), i) for i in range(4)]}
    for leaves in (2, 3):
        trees[leaves] = [
            (app(f, a), y**x)
            for split in range(1, leaves)
            for f, x in trees[split]
            for a, y in trees[leaves - split]
        ]
    checked = skipped = short = 0
    for layer in trees.values():
        for tree, value in layer:
            if value > 16:
                skipped += 1
                continue
            result = normal(tree)
            if result == lam(0):
                assert value == 1
                short += 1
            else:
                assert result == church(value), (tree, value, result)
            k, p = lam(lam(1)), lam(app(0, 2))
            term = lam(app(lam(app(lam(app(1, k)), app(0, p))), tree))
            graph, *_ = term_graph(term)
            certificate(graph)
            checked += 1
    print(f"{checked} positive observer trees and beta normal forms; {short} short identities; {skipped} values above 16 omitted")


if __name__ == "__main__":
    main()
