"""Check the three dependent suppliers on the graph used by Q073Reduction.AtMostTwo."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, compare, lam, literal, quotient, raw


def run():
    identity = lam("v", "v")
    argument = app(lam("z", app("h", "p")), "p")
    examples = [
        ("identity wrapper", lam("h", app("h", app(identity, app("h", identity)))),
         [3, 4, 10], [(3, 4, 0)]),
        ("head first", lam("h p", app("h", argument)), [3, 4], [(3, 4, 0)]),
        ("head second", lam("p h", app("h", argument)), [2, 3], [(3, 2, 1)]),
    ]
    for name, supplier, conflicts, links in examples:
        term = literal(lam("a", app(lam("x", app("x", "a")), supplier)))
        row = compare(term)
        root, size, producers, _, triples = raw(term)
        labels = quotient(size, producers, triples)
        operand = root.children[0].children[1]
        graph = row["relational"]
        assert row["source"] == "simple", (name, row["source"])
        assert labels[operand.label] in graph["selected"], name
        assert graph["conflicts"] == conflicts, (name, graph["conflicts"])
        assert graph["producer_links"] == links, (name, graph["producer_links"])
        assert row["full"]["conflicts"] == [0, 1, 3, 5], name
        print(f"{name}: selected, conflicts {conflicts}, links {links}")


if __name__ == "__main__":
    run()
