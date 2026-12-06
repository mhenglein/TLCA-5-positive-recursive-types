"""Compare the literal de Bruijn binder with selections in the full enclosing term."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, compare, lam, literal, quotient, raw

I = lam("i", "i")
K = lam("x y", "x")


def inspect(supplier):
    term = literal(lam("a", app(lam("x", app("x", "a")), supplier)))
    report = compare(term)
    graph = report["relational"]
    root, size, made, _, arrows = raw(term)
    labels = quotient(size, made, arrows)
    cur = root.children[0].children[1]
    assert labels[cur.label] in graph["selected"]
    pending = 0
    stack, frames = [], []
    while cur.children:
        if cur.binder is None:
            pending += 1
        else:
            saved = None
            if pending:
                pending -= 1
            else:
                saved = len(frames)
                frames.append(cur.binder)
            stack.insert(0, (cur.binder, saved))
        cur = cur.children[0]
    binder, frame = stack[cur.raw]
    assert binder == cur.label
    selected = [i for i, b in enumerate(frames) if labels[b] in graph["selected"]]
    return report["source"], len(graph["conflicts"]), bool(graph["producer_links"]), frame, selected


def run():
    controls = [
        ("erase and return I", app(lam("z", I), K), 0),
        ("pass z to h", app(lam("z h", app("h", "z")), I), 0),
        ("head bound after a lambda and a redex", lam("p", app(lam("z h", app("h", "z")), "p")), 1),
        ("erasing wrapper around two lambdas", app(lam("z", lam("p h", app("h", "p"))), K), 1),
        ("two erasing head redexes", app(lam("z", app(lam("p", I), I)), K), 0),
    ]
    for name, supplier, expected in controls:
        row = inspect(supplier)
        assert row == ("simple", 2, True, expected, [expected]), (name, row)
        print(f"{name}: only unmatched binder {expected} is selected")
    # The final raw variable is bound by a consumed lambda in this control.
    row = inspect(app(I, I))
    assert row[:4] == ("simple", 3, True, None), row
    print("I I returns a supplied binder and needs a third conflict in the same client.")


if __name__ == "__main__":
    run()
