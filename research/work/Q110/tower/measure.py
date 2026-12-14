"""Compare the iteration restrictions on the already classified C175 subjects."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tables-seventeen"))
from replay import read, TARGET, NEG


def calls(t, binders):
    if isinstance(t, int):
        return
    if t[0] == "lam":
        yield from calls(t[1], ["ordinary", *binders])
        return
    f, arg = t[1:]
    if not isinstance(f, int):
        yield "nonunary"
        return
    role = binders[f]
    yield role
    if role == "g" and isinstance(arg, list):
        if arg[0] == "app":
            yield "computed"
            if isinstance(arg[1], int) and binders[arg[1]] == "g":
                yield "nested"
        else:
            yield "lambda"
            yield from calls(arg[1], ["marked", *binders])
            return
    yield from calls(arg, binders)


def category(t):
    k = 0
    while t[0] == "lam":
        k += 1
        t = t[1]
    _, f, u = t
    for j in range(k):
        if f == ["lam", ["app", 0, ["app", 0, j + 1]]]:
            break
    else:
        return "other"
    if u[0] != "lam" or isinstance(u[1], int) or u[1][0] != "lam":
        return "other body"
    uses = set(calls(u[1][1], ["y", "g", *(["ordinary"] * k)]))
    if "nonunary" in uses:
        return "other body"
    if "y" not in uses:
        return "silent"
    if not ({"computed", "marked"} & uses):
        return "higher"
    if not ({"nested", "lambda"} & uses):
        return "flat"
    b = u[1][1]
    if (isinstance(b, int) or b[0] != "lam") and "lambda" not in uses:
        return "loop"
    return "unresolved"


if __name__ == "__main__":
    assert set(calls(["app", 1, ["lam", ["app", 0, 1]]], ["y", "g"])) == {"g", "lambda", "marked"}
    assert set(calls(["app", 1, ["app", 1, 0]], ["y", "g"])) == {"g", "computed", "nested"}
    for module in (TARGET, NEG):
        rows = read(Path(sys.argv[1]), module)
        print(module, sorted(Counter(category(r["term"]) for r in rows).items()))
