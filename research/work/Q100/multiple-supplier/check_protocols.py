"""Check selected positions and whole-operand quietness on literal, unreduced terms."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

work = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(work / "Q071"))
from graph import app, lam, literal, measure, quotient, raw
from signed_graph import classify, term_graph


def quiet(term, site, count, selected, classes):
    if isinstance(term, int):
        return True
    if term[0] == "lam":
        if count and classes[site.binder] in selected:
            return False
        return quiet(term[1], site.children[0], max(0, count - 1), selected, classes)
    return (quiet(term[1], site.children[0], count + 1, selected, classes)
            and quiet(term[2], site.children[1], 0, selected, classes))


def test():
    counts = Counter()
    masks = set()
    identity = lam("i", "i")
    args = ["p", "q", "r"]
    for mask, supplied, terminal_call, applied in product(range(8), range(2), range(2), range(4)):
        bits = [bool(mask & (1 << i)) for i in range(3)]
        side = "h"
        for name, bit in zip(args, bits):
            if bit:
                side = app(side, app(name, identity))
        side = lam("h", side)
        end = app("y", identity) if terminal_call else "y"
        value = lam("p q r", app(lam("z", end), side))
        if supplied:
            value = app(lam("s", value), identity)
        # The client passes the same outer variable at every supplied position.
        client = "x"
        for _ in range(applied):
            client = app(client, "a")
        client = app(lam("w", "x"), client) if applied else app("x", "a")
        subject = literal(lam("y a", app(lam("x", client), value)))
        operand = subject[1][1][2]
        root, size, makers, calls, edges = raw(subject)
        site = root.children[0].children[0].children[1]
        classes = quotient(size, makers, edges)
        graph = measure(classes, makers, calls, edges)
        selected = set(graph["selected"])
        assert classify(term_graph(subject)[0])[0] != "negative_cycle"
        assert classes[site.label] in selected
        assert quiet(operand, site, 0, selected, classes)
        if supplied:
            operand, site = operand[1][1], site.children[0].children[0]
        read = []
        for _ in args:
            read.append(classes[site.binder] in selected)
            operand, site = operand[1], site.children[0]
        counts["positive, selected, quiet"] += 1
        common = max(1, applied)
        expected = [any(bits[:common]) if i < common else bit for i, bit in enumerate(bits)]
        assert read == expected, (bits, common, expected, read)
        masks.add(tuple(read))
        counts["masks enlarged by sharing a client argument"] += read != bits
        counts["at least two selected"] += sum(read) >= 2
        counts["two or fewer conflicting heads"] += len(graph["conflicts"]) <= 2
        counts["multiple slots with captured terminal applied"] += sum(read) >= 2 and terminal_call
        counts["multiple slots below matched lambda"] += sum(read) >= 2 and supplied
    assert len(masks) == 8
    assert counts["two or fewer conflicting heads"]
    assert counts["multiple slots with captured terminal applied"]
    assert counts["multiple slots below matched lambda"]
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    test()
