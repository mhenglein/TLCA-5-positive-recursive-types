"""Planning counts only. Include the leading-parameter rule within lambda bodies."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "outer"))
from count import counts as outer_counts, named, rejected


@cache
def inside(n, k, local):
    """Counts with an extra local variable used zero, one or at least two times."""
    if n == 1:
        return k + local, 1, 0
    out = list(inside(n - 1, k, local + 1))
    for i in range(1, n - 1):
        for s, a in enumerate(inside(i, k, local)):
            for t, b in enumerate(inside(n - 1 - i, k, local)):
                out[min(2, s + t)] += a * b
    if n >= 3:
        # Leading operator applied to a projection. Its one leaf may be special.
        out[0] -= k * (k + local + n - 3)
        out[1] -= k
    return tuple(out)


@cache
def apps(n, k):
    """Surface applications passing both rules, with k leading lambdas."""
    out = 0
    for i in range(2, n - 1):
        j = n - 1 - i
        if j == 1:
            out += apps(i, k) * k
        else:
            duplicating = inside(i - 1, k, 0)[2]
            nonvariable = apps(j, k) + sum(inside(j - 1, k, 0))
            out += (apps(i, k) + duplicating) * nonvariable
    return out


def survivors(n):
    return sum(apps(n - k, k) for k in range(n - 2))


def occurrences(m, level):
    if isinstance(m, int):
        return int(m == level)
    return sum(occurrences(t, level) for t in m)


def accepts(m):
    if rejected(m):
        return False
    k = 0
    while isinstance(m, tuple) and len(m) == 1:
        m, = m
        k += 1
    if isinstance(m, int):
        return False
    stack = [m]
    while stack:
        t = stack.pop()
        if isinstance(t, int) or len(t) == 1:
            continue
        f, u = t
        if isinstance(f, int):
            return False
        if len(f) == 1 and (isinstance(u, int) or occurrences(f[0], k) < 2):
            return False
        stack.extend(t)
    return True


if __name__ == "__main__":
    for size in range(1, 13):
        direct = sum(map(accepts, named(size, 0)))
        if direct != survivors(size):
            raise ValueError((size, direct, survivors(size)))
    print("nodes total after_outer after_both")
    for size in range(15, 25):
        total, _, remaining = outer_counts(size)
        print(size, total, remaining, survivors(size))
