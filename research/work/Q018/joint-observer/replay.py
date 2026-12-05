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


def expected(p, l):
    r = "x"
    for _ in range(2 * max(l-p, 0)):
        r = app(r, "a")
    for _ in range(2 * max(p-l, 0)):
        r = ("lam", r)
    return r


if __name__ == "__main__":
    for name, term, size, loop, domain in [("joint", joint, 16, 9, 1), ("split", split, 23, 15, 2)]:
        nodes, root, ls, fs = term_graph(literal(term))
        cycles = [i for i, pair in enumerate(nodes) if any(reaches(nodes, j, i) for j in pair or ())]
        print(name, len(nodes), root, classify(nodes)[0], [(i,nodes[i],i in ls & fs) for i in cycles])
        assert classify(nodes)[0] == "positive_recursive" and len(certificate(nodes)) == size
        assert len(nodes) == size and root == size - 1 and cycles == [loop]
        assert nodes[loop] == (domain, loop) and loop in ls & fs and not reaches(nodes, domain, loop)
    env = ("x", "a")
    for p in range(9):
        assert quote(evaluate(literal(app(joint, numeral(p), "a", "x"), env), env)) == "x"
        for l in range(9):
            raw = literal(app(split, numeral(p), numeral(l), "a", "x"), env)
            assert quote(evaluate(raw, env)) == expected(p, l)
    print("Checked the 9 diagonal and 81 mixed full normal forms.")
