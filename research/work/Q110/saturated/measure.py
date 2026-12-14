"""Measure the syntactic test on the exact C175 lists, without another graph scan."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tables-seventeen"))
from replay import read, TARGET, NEG


def bare(t, depth=0, operator=False):
    if isinstance(t, int):
        return t == depth and not operator
    if t[0] == "lam":
        return bare(t[1], depth + 1)
    return bare(t[1], depth, True) or bare(t[2], depth)


def sites(t):
    if isinstance(t, int):
        return
    if t[0] == "app":
        f, u = t[1:]
        if isinstance(f, list) and f[0] == "lam" and not bare(f[1]):
            if u == ["lam", 0]:
                yield "I"
            if u == ["lam", ["lam", 1]]:
                yield "K"
    for part in t[1:]:
        yield from sites(part)


def main(path):
    assert not bare(["lam", ["app", 1, 0]])
    assert bare(["lam", ["app", 0, 1]])
    assert bare(["app", 0, 0])
    assert not bare(["app", ["app", 0, 1], 2])
    for module in (TARGET, NEG):
        rows = read(path, module)
        totals = Counter("".join(sorted(set(sites(row["term"])))) or "neither" for row in rows)
        print(module, len(rows), sorted(totals.items()))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
