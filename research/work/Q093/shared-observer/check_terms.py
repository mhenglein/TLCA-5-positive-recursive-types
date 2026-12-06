"""Check that repeated calls to one bound observer retain each result in the requested order."""
import importlib.util
from itertools import product
from pathlib import Path

work = Path(__file__).resolve().parents[2]
path = work / "Q093/force-two/check_terms.py"
spec = importlib.util.spec_from_file_location("forced_source_control", path)
control = importlib.util.module_from_spec(spec)
spec.loader.exec_module(control)
app, lam, church, observer = control.app, control.lam, control.church, control.observer


def subject(counts):
    term = 1
    for n in counts:
        term = app(term, app(0, church(n)))
    return lam(app(lam(term), observer))


def main():
    count = 0
    for length in range(4):
        for ns in product(range(4), repeat=length):
            original = subject(ns)
            control.num.certificate(control.num.term_graph(original)[0])
            expected = 0
            for n in ns:
                expected = app(expected, control.normal(app(observer, church(n))))
            assert control.normal(original) == lam(expected)
            count += 1
    print(f"{count} shared-observer inputs preserve every computed field and pass the source graph.")


if __name__ == "__main__":
    main()
