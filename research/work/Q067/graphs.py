"""Classify the original consumer, the positive identity call, and the closed erasing probe."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Q004"))
from signed_graph import classify, omega_filter, term_graph


def app(f, u):
    return ("app", f, u)


def lam(b):
    return ("lam", b)


def numeral(n):
    body = 0
    for _ in range(n):
        body = app(1, body)
    return lam(lam(body))


def supplier(m, n):
    return app(app(numeral(m), numeral(n)), lam(lam(1)))


def mixed(op):
    twice = app(0, app(0, 2))
    let_body = app(app(1, 3), app(3, twice))
    return lam(lam(lam(app(lam(let_body), op))))


def fixed(op):
    work = lam(app(op, app(0, 1)))
    return lam(app(lam(app(lam(1), work)), 0))


def main():
    for m, n in [(0, 0), (1, 1), (2, 2)]:
        for make in [mixed, fixed]:
            h = make(supplier(m, n))
            probe = lam(app(h, lam(1)))
            for name, term in [('H', h), ('H I', app(h, lam(0))), ('probe', probe)]:
                nodes, _, lambdas, calls = term_graph(term)
                status, odd = classify(nodes)
                assert not odd and status in ('simple', 'positive_recursive')
                print(m, n, make.__name__, name, len(nodes), status, omega_filter(nodes, lambdas, calls))

    push = app(app(numeral(2), numeral(2)), 2)
    peel = app(app(numeral(1), numeral(1)), 1)
    word = lam(lam(lam(app(peel, app(push, 0)))))
    mixed_supplier = lam(app(app(word, lam(lam(1))), lam(app(0, 1))))
    h = fixed(mixed_supplier)
    for name, term in [('H', h), ('H I', app(h, lam(0))), ('probe', lam(app(h, lam(1))))]:
        nodes, _, lambdas, calls = term_graph(term)
        assert classify(nodes) == ('positive_recursive', [])
        assert omega_filter(nodes, lambdas, calls) == 'unresolved'
        print('two directions', name, len(nodes), 'positive_recursive', 'unresolved')


if __name__ == '__main__':
    main()
