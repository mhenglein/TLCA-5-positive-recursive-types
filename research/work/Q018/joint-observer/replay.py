"""Check the literal shared-callback client and its independent count inputs."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from graph import app, certificate, classify, evaluate, lam, literal, numeral, peel, push, quote, reaches, term_graph

identity = lam("y", "y")
lift = lam("f k r", app("k", app("f", app("f", "r"))))


def client_body(outer, inner):
    return app(lam("d", app(outer, app("d", push),
                            app(inner, app("d", peel), identity), "x")), lift)


joint = lam("n a x", client_body("n", "n"))
split = lam("p l a x", client_body("p", "l"))


true_term = push
false_term = numeral(0)
choose_count = lam("b", app(joint, app("b", numeral(0), numeral(1))))
both = lam("h", app(lam("f", app("h", app("f", true_term), app("f", false_term))), choose_count))


def expected(p, l):
    r = "x"
    for _ in range(2 * max(l - p, 0)):
        r = app(r, "a")
    for _ in range(2 * max(p - l, 0)):
        r = ("lam", r)
    return r


if __name__ == "__main__":
    cases = [
        ("joint", joint, 16, 9, 1), ("split", split, 23, 15, 2),
        ("choose", choose_count, 28, 10, 2), ("both", both, 20, 8, 6),
    ]
    for name, term, size, loop, domain in cases:
        nodes, root, lambdas, functions = term_graph(literal(term))
        cycles = [i for i, pair in enumerate(nodes) if any(reaches(nodes, j, i) for j in pair or ())]
        assert classify(nodes)[0] == "positive_recursive" and len(certificate(nodes)) == size
        assert len(nodes) == size and root == size - 1 and cycles == [loop]
        assert nodes[loop] == (domain, loop) and loop in lambdas & functions
        assert not reaches(nodes, domain, loop)
        print(f"{name}: {size} classes, root {root}, sole mixed cycle {loop}={nodes[loop]}")
    v = ("lam", ("lam", ("level", 1)))
    assert quote(evaluate(literal(app(both, "h"), ("h",)), ("h",))) == app("h", v, v)
    env = ("x", "a")
    for p in range(9):
        assert quote(evaluate(literal(app(joint, numeral(p), "a", "x"), env), env)) == "x"
        for l in range(9):
            raw = literal(app(split, numeral(p), numeral(l), "a", "x"), env)
            assert quote(evaluate(raw, env)) == expected(p, l)
    print("Full normal forms match for Both, 9 diagonal counts, and 81 mixed pairs.")
