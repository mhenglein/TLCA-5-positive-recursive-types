"""Check the complete raw numeral-pair program against its arithmetic normal form."""
import importlib.util
from pathlib import Path

path = Path(__file__).resolve().parents[1] / "shape-reduction/controls.py"
spec = importlib.util.spec_from_file_location("shape_controls", path)
shape = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shape)
app, church, lam = shape.app, shape.church, shape.lam


def subject(m, n):
    tree = app(church(m), church(n))
    kestrel = lam(lam(1))
    peel = lam(app(0, 2))
    return lam(app(lam(app(lam(app(1, kestrel)), app(0, peel))), tree))


def expected(value):
    # λa z.λ...λ.z, with one extra binder per step.
    term = value
    for _ in range(value + 2):
        term = lam(term)
    return term


def run():
    pairs = [(m, n) for m in range(7) for n in range(7) if n ** m <= 32]
    for m, n in pairs:
        term = subject(m, n)
        shape.certificate(shape.term_graph(term)[0])
        assert shape.normal(term) == expected(n ** m), (m, n)
    print(f"{len(pairs)} literal numeral-pair programs pass their source graph and beta-normal-form checks.")


if __name__ == "__main__":
    run()
