"""Check literal projections, numeral successors and the measured size of growing inputs."""
import importlib.util
from pathlib import Path

source = Path(__file__).resolve().parents[2] / "Q090/shape-reduction/controls.py"
spec = importlib.util.spec_from_file_location("numeral_tree_controls", source)
controls = importlib.util.module_from_spec(spec)
spec.loader.exec_module(controls)
app, lam, church, normal = controls.app, controls.lam, controls.church, controls.normal


def run():
    k = lam(lam(1))
    peel = lam(app(0, 2))
    observe = lam(lam(app(lam(app(lam(app(1, k)), app(0, peel))), 1)))
    two = church(2)
    successor = lam(lam(lam(app(1, app(app(2, 1), 0)))))
    triple = lam(app(app(app(0, observe), two), two))
    for body in (observe, two, successor, triple):
        controls.certificate(controls.term_graph(body)[0])
    for index, expected in enumerate((two, two, observe)):
        assert normal(app(triple, lam(lam(lam(index))))) == normal(expected)
    for n in range(13):
        assert normal(app(successor, church(n))) == church(n+1)
        result = normal(app(observe, church(n)))
        expected = n
        for _ in range(n+2):
            expected = lam(expected)
        assert result == expected
    for seed, power in ((2, 2), (2, 3), (3, 2), (3, 3)):
        tree, n = church(seed), seed
        while n <= 27:
            assert normal(tree) == church(n)
            tree, n = app(church(power), tree), n**power
    print("Source graphs, all three projections, 13 successors and observer outputs, and four power orbits passed.")


if __name__ == "__main__":
    run()
