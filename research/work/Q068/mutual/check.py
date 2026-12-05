"""Check exact quotient conflict pairs, redex counts and agreement with the Lean subjects."""
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(WORK / "Q062"))
from dependencies import app, lam, literal, named_terms, profile
from replay import check, raw_lean
from signed_graph import certificate


def observing(seed):
    first = lam("u", app(app("u", seed), "f"))
    second = lam("v", app("v", "t"))
    return app("k", app("h", "f"), app("h", first), app("j", "g"), app("j", second),
               app("j", app("t", seed)), app("f", "t"), app("g", "f"))


def redexes(term):
    if isinstance(term, int):
        return 0
    if term[0] == "lam":
        return redexes(term[1])
    _, fn, arg = term
    return int(isinstance(fn, (list, tuple)) and fn[0] == "lam") + redexes(fn) + redexes(arg)


def main():
    binders = "f g t h j k a"
    original = dict(named_terms())["MutualProducers"]
    reduct = literal(lam(binders, observing("a")))
    expanded = literal(lam(binders, app(lam("w", observing("w")), "a")))
    header = "import Problem5.Work.Q068MutualControl\nopen Problem5 Problem5.Work.Q068MutualControl\n"
    equalities = []
    for name, term, size, selected, pairs, redex_count in [
        ("original", original, 23, 13, [[6, 11, 1], [11, 6, 0]], 0),
        ("reduct", reduct, 24, 13, [[6, 8, 0], [8, 6, 1]], 0),
        ("expanded", expanded, 25, 15, [[6, 8, 0], [8, 6, 1]], 1),
    ]:
        row = profile(term)
        assert row["source"] == "positive_recursive"
        certificate(row["graph"])
        assert (len(row["graph"]), len(row["selected"])) == (size, selected)
        assert row["conflicts"] == sorted({r for r, _, _ in pairs})
        assert row["pairs"] == pairs
        assert redexes(term) == redex_count
        equalities.append(f"example : {name} = {raw_lean(term)} := rfl")
        print(f"{name}: {size} classes, {selected} selected, pairs {pairs}, {redex_count} redexes")
    check(header + "\n".join(equalities))
    print("Lean matched all three input trees to the subjects of the typing theorems.")


if __name__ == "__main__":
    main()
