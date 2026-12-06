"""Check the one-way and source hypotheses on non-simple mixed operands."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q084/supplier-spine"))
from controls import I, app, inspect, lam


def run():
    value = lam("f g r", app(app("r", app("f", "g")), app("g", "f")))
    count = 0
    for depth in range(9):
        operands = [
            (app(lam("z h", app("h", "z")), value), 0),
            (lam("p", app(lam("z h", app(app("h", "z"), "p")), value)), 1),
            (app(lam("z h", app(app("h", "z"), "z")), value), 0),
            (lam("p", app(lam("z h", app("h", lam("q", app(app("q", "p"), "z")))), value)), 1),
            (app(lam("z", app(lam("p h", app(app("h", "z"), "p")), I)), value), 0),
        ]
        for index, (operand, expected_frame) in enumerate(operands):
            expected = ("positive_recursive", 2, True, expected_frame, [expected_frame])
            actual = inspect(operand)
            assert actual == expected, (depth, index, actual)
            count += 1
        value = lam("q", app("q", value))
    print(f"{count} original terms are positive-recursive with two heads and a directed link.")


if __name__ == "__main__":
    run()
