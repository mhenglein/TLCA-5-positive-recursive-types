"""Replay the three-head witness, then remove each subset of its three calls."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, check, compare, lam, literal, raw_lean


def subject(mask):
    constant = lam("x", "t")
    calls = [app("f", constant), app("f", "p"), app("p", "f")]
    body = "k"
    for slot, call in enumerate(calls):
        if mask & (1 << slot):
            body = app(body, call)
    return literal(lam("p t k", app(lam("f", body), constant)))


def replay(check_lean):
    counts = [0, 1, 1, 1, 0, 1, 2, 3]
    for mask, expected_count in enumerate(counts):
        term = subject(mask)
        report = compare(term)
        graph = report["relational"]
        edges = {(i, j) for i, j, _ in graph["producer_links"]}
        reciprocal = {(i, j) for i, j in edges if i < j and (j, i) in edges}
        expected_source = "positive_recursive" if mask >= 6 else "simple"
        assert report["source"] == expected_source, (mask, report["source"])
        assert len(graph["conflicts"]) == expected_count, (mask, graph["conflicts"])
        assert bool(reciprocal) == (mask == 7), (mask, reciprocal)
        if mask == 7:
            assert graph["classes"] == 11 and graph["conflicts"] == [1, 7, 8]
            assert graph["producer_links"] == [(1, 8, 0), (7, 8, 0), (8, 1, 0)]
            if check_lean:
                check("import Problem5.Work.Q079ThreeHeads\n"
                      "open Problem5 Problem5.Work\n"
                      f"example : Q079ThreeHeads.subject = {raw_lean(term)} := rfl\n")
    print("Three heads, one reciprocal pair, eleven classes. All seven proper call subsets lose the pair.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check the literal against the Lean witness")
    replay(parser.parse_args().lean)
