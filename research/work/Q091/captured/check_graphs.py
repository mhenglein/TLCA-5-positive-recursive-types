"""Independent signed and producer-graph checks for the captured iteration theorem."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, lam, literal, measure, quotient, raw
from signed_graph import classify, term_graph


def iteration(uses, supplier):
    body = "a"
    for _ in range(uses):
        body = app("x", body)
    return literal(lam("y a", app(lam("x", body), supplier)))


def inspect(term):
    status = classify(term_graph(term)[0])[0]
    _, size, made, use, arrows = raw(term)
    graph = measure(quotient(size, made, arrows), made, use, arrows)
    return status, graph["conflicts"], graph["producer_links"]


def run():
    mutual = lam("f g r", app("r", app("f", "g"), app("g", "f")))
    count = 0
    for value in [mutual, lam("k", app("k", mutual))]:
        for side in [
            app("p", value),
            app("a", value),
            lam("h", app("h", app("p", value), app("a", value), app("y", value))),
            lam("h", app("h", app("p", value), "a", "y")),
        ]:
            for uses in range(1, 9):
                status, heads, links = inspect(iteration(uses, lam("p", app(lam("z", "y"), side))))
                assert status == "positive_recursive" and len(heads) == 2, (uses, side, status, heads)
                assert len(links) == 1 and set(links[0][:2]) == set(heads), links
                count += 1

    supplier = lam("p", app(lam("z", "y"), app("p", "y")))
    status, heads, links = inspect(iteration(1, supplier))
    assert status == "simple" and len(heads) == 2 and len(links) == 1
    assert inspect(iteration(2, supplier))[0] == "negative_cycle"
    off_path = lam("p", app("p", app(lam("z", "y"), "p")))
    status, heads, links = inspect(iteration(1, off_path))
    assert status == "simple" and len(heads) == 3 and links
    print(f"{count} non-simple positive terms have two conflicting heads and one link. Three boundary controls passed.")


if __name__ == "__main__":
    run()
