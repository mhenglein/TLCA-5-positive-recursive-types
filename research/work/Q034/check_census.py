"""Cross-check the complete Q034 site grammar and its simple-operand counts."""
from functools import cache
import json
from pathlib import Path

from site_search import bodies

RESULTS = Path(__file__).parent / "results/sites-through-17.jsonl"


@cache
def neutral(size, depth, marked):
    """Use binary application, and insert the exact two-argument marker as one seed."""
    if size < (6 if marked else 1):
        return ()
    terms = list(range(depth)) if size == 1 and not marked else []
    for left in range(1, size - 1):
        right = size - left - 1
        for in_fn in range(marked + 1):
            if (in_fn and left < 6) or (marked - in_fn and right < 6):
                continue
            terms.extend(("app", f, u) for f in neutral(left, depth, in_fn)
                         for u in normal(right, depth, marked - in_fn))
    if marked:
        for inner in range(1, size - 4):
            # Two applications, z and the first argument's lambda cost four nodes.
            terms.extend(("app", ("app", depth, ("lam", b)), u)
                         for b in normal(inner, depth + 1, 0)
                         for u in normal(size - inner - 4, depth, 0))
    return tuple(terms)


@cache
def normal(size, depth, marked):
    if size < (6 if marked else 1):
        return ()
    return (neutral(size, depth, marked)
            + tuple(("lam", m) for m in normal(size - 1, depth + 1, marked)))


class InfiniteType(Exception):
    pass


def simply_typable(term):
    # Ordinary unification with an immediate occurs check, independent of Q004.
    subst = {}
    serial = 0

    def fresh():
        nonlocal serial
        serial += 1
        return serial

    def root(t):
        while isinstance(t, int) and t in subst:
            t = subst[t]
        return t

    def occurs(i, t):
        t = root(t)
        if isinstance(t, int):
            return i == t
        return occurs(i, t[0]) or occurs(i, t[1])

    def unify(a, b):
        a, b = root(a), root(b)
        if a == b:
            return
        if isinstance(a, int):
            if occurs(a, b):
                raise InfiniteType
            subst[a] = b
        elif isinstance(b, int):
            unify(b, a)
        else:
            unify(a[0], b[0])
            unify(a[1], b[1])

    def infer(m, ctx):
        if isinstance(m, int):
            return ctx[m]
        if m[0] == "lam":
            a = fresh()
            return a, infer(m[1], (a,) + ctx)
        fn, arg = infer(m[1], ctx), infer(m[2], ctx)
        result = fresh()
        unify(fn, (arg, result))
        return result

    try:
        infer(term, ())
        return True
    except InfiniteType:
        return False


def main():
    total = eligible = 0
    for row in map(json.loads, RESULTS.read_text().splitlines()):
        n, counts = row["size"], row["counts"]
        expected = set(bodies(n - 1, 1))
        if len(expected) != counts.get("site_bodies", 0):
            raise ValueError(f"Duplicate or missing head-spine term, size {n}")
        possible = 0
        for body in normal(n - 1, 0, 1):
            expected.remove(body)
            possible += simply_typable(("lam", body))
        if expected or possible != counts.get("simple_operands", 0):
            raise ValueError(f"Site or simple-type mismatch, size {n}")
        total += counts.get("site_bodies", 0)
        eligible += possible
    print(f"Independent term sets agree for {total} operands; {eligible} have a simple type.")


if __name__ == "__main__":
    main()
