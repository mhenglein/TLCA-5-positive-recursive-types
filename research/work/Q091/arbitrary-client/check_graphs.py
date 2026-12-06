"""Rebuild each literal graph and delete each conflicting producer with demand fixed."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, lam, literal, measure, quotient, raw
from signed_graph import classify, term_graph


def inspect(body, side):
    supplier = lam("p", app(lam("z", "y"), side))
    term = literal(lam("y a", app(lam("x", body), supplier)))
    status = classify(term_graph(term)[0])[0]
    root, size, made, calls, arrows = raw(term)
    labels = quotient(size, made, arrows)
    graph = measure(labels, made, calls, arrows)
    arg = root.children[0].children[0].children[1]
    chosen = graph["selected"]
    heads = graph["conflicts"]
    if status in {"simple", "positive_recursive"} and len(heads) <= 2:
        for head in heads:
            keep = [v for v in made if labels[v] != head]
            forced = [v for v in range(size) if labels[v] in chosen]
            after = measure(labels, keep, forced, arrows)
            assert after["selected"] == chosen
            assert set(after["conflicts"]) == set(heads) - {head}
            assert not after["producer_links"]
    return status, len(heads), len(graph["producer_links"]), labels[arg.label] in chosen, labels[arg.binder] in chosen


def run():
    mutual = lam("f g r", app("r", app("f", "g"), app("g", "f")))
    bodies = [
        app("a", app("x", "y"), "x"),            # Bare x and an application.
        app("a", app("x", "y"), app("x", "y")),  # Two retained call results.
        app("x", app("a", app("x", "y"))),      # Intervening call of a.
        app("a", app("x", "y"), "y"),
        app("x", "a", "a"),                     # Two arguments on one occurrence.
    ]
    count = 0
    for value in [mutual, lam("k", app("k", mutual))]:
        for body in bodies:
            for side in [app("p", value), app("a", value)]:
                assert inspect(body, side) == ("positive_recursive", 2, 1, True, True)
                count += 1
        inside_lambda = lam("h", app("x", app("h", "a")))
        assert inspect(inside_lambda, app("a", value)) == ("positive_recursive", 2, 0, True, False)
        bare = lam("h", app("h", "x"))
        assert not inspect(bare, app("p", value))[3]
        both_orders = lam("h", app("h", app("x", "a", "y"), app("x", "y", "a")))
        assert inspect(both_orders, app("p", value))[0] == "negative_cycle"
    print(f"{count} two-head one-way terms pass with non-iterator clients. Six boundary controls passed.")


if __name__ == "__main__":
    run()
