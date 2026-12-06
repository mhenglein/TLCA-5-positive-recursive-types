"""Independently rebuild both literal graphs around each moved pending argument."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, lam, literal, measure, quotient, raw
from signed_graph import classify, term_graph


def capacity(term):
    if isinstance(term, int):
        return 0
    if term[0] == "lam":
        return 1 + capacity(term[1])
    return max(0, capacity(term[1]) - 1)


def inspect(term):
    _, size, made, calls, edges = raw(term)
    graph = measure(quotient(size, made, edges), made, calls, edges)
    return len(graph["conflicts"]), len(graph["producer_links"]), classify(term_graph(term)[0])[0]


def shared_result():
    """The two calls to f force r to share a producer with the identity."""
    i = lam("i", "i")
    for value, before, after in [
        (lam("t", "k"), (1, 0), (4, 3)),
        (lam("t s", app("s", i)), (2, 1), (5, 4)),
    ]:
        def around(term):
            client = lam("f", app("a", app("f", "r"), app("f", i)))
            return literal(lam("y a k", app(lam("r", app(client, value)), term)))

        old = inspect(around(app(lam("z", "y"), i, i)))
        moved = inspect(around(app(lam("z", app("y", i)), i)))
        assert old == (*before, "simple") and moved == (*after, "simple")
        print(f"shared result, old {before}, moved {after}; (heads, links)")


def run():
    i = lam("i", "i")
    two = lam("f x", app("f", app("f", "x")))
    mut = lam("f g r", app("r", app("f", "g"), app("g", "f")))
    heads = ["y", "z", app("y", "z"), app("z", i), app(lam("t", "t"), "z"),
             lam("x", app("x", "a")), lam("x", app("a", app("x", "y"), "x")),
             lam("x", app("y", app("z", "x"))), app(lam("t x", app("x", "t")), "a"),
             app(lam("t", i), "z"), i, two, mut]
    operands = [i, "y", app("a", "y"), lam("p", app(lam("w", "y"), app("p", mut))), two, mut]
    contexts = [lambda x: x, lambda x: app("a", x), lambda x: app(x, i),
                lambda x: app(lam("q", app("a", "q", app("q", i))), x),
                lambda x: app(lam("q", app("q", "a")), x),
                lambda x: app(lam("k", x), i)]
    counts = Counter()
    for h in heads:
        exposed = capacity(literal(lam("a y z", h))[1][1][1]) > 0
        for u in operands:
            for v in operands:
                for ctx in contexts:
                    old = literal(lam("a y", ctx(app(lam("z", h), u, v))))
                    new = literal(lam("a y", ctx(app(lam("z", app(h, v)), u))))
                    oh, ol, os = inspect(old)
                    nh, nl, ns = inspect(new)
                    assert os == ns
                    counts["pairs"] += 1
                    if os == "negative_cycle":
                        continue
                    counts["positive"] += 1
                    counts["exposed" if exposed else "other"] += 1
                    counts["two_linked"] += int(oh == 2 and ol > 0)
                    counts["simple_to_two"] += int(oh <= 1 < nh)
                    counts["gain"] += int(nh > oh)
                    counts["loss"] += int(nh < oh)
                    counts["exposed_gain"] += int(exposed and nh > oh)
                    counts["exposed_loss"] += int(exposed and nh < oh)
                    counts["link_change"] += int(nl != ol)
                    if (oh != nh or ol != nl) and counts["reported"] < 3:
                        counts["reported"] += 1
                        print("change", exposed, (oh, ol), (nh, nl), old, new)
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    run()
    shared_result()
