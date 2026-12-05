"""Check the literal one-way programs against Q071's existing graph implementation."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, check, compare, lam, literal, raw_lean


def subjects():
    identity = lam("v", "v")
    kestrel = lam("u v", "u")
    yield "identity collector", literal(lam("a c", app(lam("x", app("c", "x", "x", app("x", "a"))), identity))), "simple"
    for name in ("guarded", "bare", "expanded"):
        def step(u):
            return lam("z", u) if name == "expanded" else app("k", u)
        first = step(step("a"))
        second = "k" if name == "bare" else step(step(step("a")))
        body = app("h", first, second)
        program = body if name == "expanded" else app(lam("k", body), kestrel)
        yield name, literal(lam("h a", program)), "simple" if name == "expanded" else "positive_recursive"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    for name, term, source in subjects():
        graph = compare(term)
        pattern = graph["relational"]
        conflicts = [] if name == "expanded" else [5, 6]
        links = [] if name == "expanded" else [(5, 6, 0)]
        assert graph["source"] == source
        assert pattern["conflicts"] == conflicts and pattern["producer_links"] == links
        print(name, source, pattern["classes"], conflicts, links)
        if args.lean and name == "identity collector":
            check("import Problem5.Work.Q068OneWayBoundary\nopen Problem5 Problem5.Work\n"
                  f"example : Q068OneWayBoundary.before = {raw_lean(term)} := rfl\n")


if __name__ == "__main__":
    main()
