"""Check the missing-subtree matcher against forward reduction on closed size-twelve terms."""
from functools import cache

from erasing import erasing_predecessor
from beta_predecessors import nodes


@cache
def raw(depth, size):
    if size == 1:
        return tuple(range(depth))
    return tuple(("lam", b) for b in raw(depth+1, size-1)) + tuple(
        ("app", f, a) for i in range(1, size-1)
        for f in raw(depth, i) for a in raw(depth, size-1-i))


def shift(t, amount, cutoff=0):
    if isinstance(t, int):
        return t if t < cutoff else t + amount
    return (t[0], *(shift(x, amount, cutoff + (t[0] == "lam")) for x in t[1:]))


def subst(t, arg, depth=0):
    if isinstance(t, int):
        return shift(arg, depth) if t == depth else t - (t > depth)
    return (t[0], *(subst(x, arg, depth + (t[0] == "lam")) for x in t[1:]))


def uses(t, index=0):
    if isinstance(t, int):
        return t == index
    return any(uses(x, index + (t[0] == "lam")) for x in t[1:])


@cache
def reductions(t, erasing):
    if isinstance(t, int):
        return frozenset()
    if t[0] == "lam":
        return frozenset(("lam", b) for b in reductions(t[1], erasing))
    _, f, a = t
    out = {("app", v, a) for v in reductions(f, erasing)}
    out.update(("app", f, v) for v in reductions(a, erasing))
    if not isinstance(f, int) and f[0] == "lam" and (not erasing or not uses(f[1])):
        out.add(subst(f[1], a))
    return frozenset(out)


def main():
    # Find targets by forward reduction alone. Six first occur above twelve nodes.
    sources = [m for n in range(1, 13) for m in raw(0, n)]
    targets = {t for p in sources for mid in reductions(p, False)
               for t in reductions(mid, True) if nodes(t) > 12}
    assert len(targets) == 6
    for t in targets:
        p = erasing_predecessor(t, 12)
        assert p is not None and any(t in reductions(mid, True) for mid in reductions(p, False))
    # Check negative answers against the same oracle for every nine-node target.
    small = [m for n in range(1, 9) for m in raw(0, n)]
    reachable = {t for p in small for mid in reductions(p, False) for t in reductions(mid, True)}
    for t in raw(0, 9):
        assert (erasing_predecessor(t, 8) is not None) == (t in reachable)
    print(f"Forward checks passed for {len(targets)} growing targets and {len(raw(0, 9))} nine-node targets.")


if __name__ == "__main__":
    main()
