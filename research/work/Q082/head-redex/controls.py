"""Replay three literal head-redex controls on the producer-only quotient."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, compare, lam, literal


def main():
    identity = lam("v", "v")
    kestrel = lam("p q", "p")
    controls = [
        ("erases z", app(lam("z", identity), kestrel), [3, 4], [(3, 4, 0)]),
        ("passes z", app(lam("z h", app("h", "z")), identity), [3, 4], [(3, 4, 0)]),
        ("returns z", app(lam("z", "z"), identity), [3, 4, 7], [(3, 4, 0), (7, 4, 0)]),
    ]
    for name, operand, conflicts, links in controls:
        term = literal(lam("a", app(lam("x", app("x", "a")), operand)))
        result = compare(term)
        principal = result["relational"]
        assert result["source"] == "simple", (name, result["source"])
        assert principal["conflicts"] == conflicts, (name, principal["conflicts"])
        assert principal["producer_links"] == links, (name, principal["producer_links"])
        print(f"{name}: simply typed, conflicts {conflicts}, links {links}")


if __name__ == "__main__":
    main()
