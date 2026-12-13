"""Planning counts for the outer-variable rule, independent of the Lean proof."""
from functools import cache
from itertools import product


@cache
def bodies(n, k, local):
    """Size n under k leading binders and local further binders."""
    if n == 0:
        return 0
    if n == 1:
        return k + local
    return bodies(n - 1, k, local + 1) + applications(n, k, local)


def applications(n, k, local):
    if n < 3:
        return 0
    pairs = sum(bodies(i, k, local) * bodies(n - 1 - i, k, local) for i in range(1, n - 1))
    # A forbidden root has one of k heads, n-3 lambdas and one leaf.
    # Neither child can itself have a forbidden site.
    return pairs - k * (k + local + n - 3)


def counts(n):
    total = bodies(n, 0, 0)
    # Choose the maximal leading prefix. A variable remainder yields n-1 projections.
    remain = n - 1 + sum(applications(n - k, k, 0) for k in range(n - 2))
    return total, total - remain, remain


def named(n, depth):
    """Fresh names are binder levels. A singleton tuple is a lambda."""
    if n == 1:
        yield from range(depth)
    elif n > 1:
        for b in named(n - 1, depth + 1):
            yield (b,)
        for left in range(1, n - 1):
            yield from product(named(left, depth), named(n - 1 - left, depth))


def rejected(m):
    k = 0
    while isinstance(m, tuple) and len(m) == 1:
        m, = m
        k += 1

    def visit(t):
        if isinstance(t, int):
            return False
        if len(t) == 1:
            return visit(t[0])
        f, u = t
        if isinstance(f, int) and f < k:
            while isinstance(u, tuple) and len(u) == 1:
                u, = u
            if isinstance(u, int):
                return True
        return visit(f) or visit(t[1])

    return visit(m)


if __name__ == "__main__":
    for n in range(1, 12):
        terms = list(named(n, 0))
        removed = sum(map(rejected, terms))
        if counts(n) != (len(terms), removed, len(terms) - removed):
            raise ValueError(f"independent count disagrees at size {n}")
    print("nodes total excluded_from_minimality remaining")
    for n in range(15, 25):
        print(n, *counts(n))
