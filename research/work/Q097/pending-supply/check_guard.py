"""Perform only moves with a syntactically available lambda, then check both graphs."""
from collections import Counter
from itertools import product
from check_moves import app, capacity, inspect, lam, literal


def shift(term, cutoff=0):
    if isinstance(term, int):
        return term + int(term >= cutoff)
    if term[0] == "lam":
        return ("lam", shift(term[1], cutoff + 1))
    return ("app", shift(term[1], cutoff), shift(term[2], cutoff))


def one(term):
    if isinstance(term, int):
        return None
    if term[0] == "lam":
        body = one(term[1])
        return None if body is None else ("lam", body)
    _, fn, arg = term
    if not isinstance(fn, int) and fn[0] == "app":
        _, inner, first = fn
        if not isinstance(inner, int) and inner[0] == "lam" and capacity(inner[1]) > 0:
            return ("app", ("lam", ("app", inner[1], shift(arg))), first)
    left = one(fn)
    if left is not None:
        return ("app", left, arg)
    right = one(arg)
    return None if right is None else ("app", fn, right)


def indirect(term, waiting=0, direct=False):
    if isinstance(term, int):
        return 0
    if term[0] == "lam":
        return int(waiting > 0 and not direct) + indirect(term[1], max(0, waiting - 1))
    return indirect(term[1], waiting + 1, True) + indirect(term[2])


def run():
    i = lam("i", "i")
    two = lam("f x", app("f", app("f", "x")))
    mutual = lam("f g k", app("k", app("f", "g"), app("g", "f")))
    erasing = lam("p", app(lam("s", "y"), app("p", mutual)))
    clients = [lam("x", app("x", "a")), lam("x", app("y", "x", app("x", "a"))),
               lam("x q", app("q", app("x", "a"))), lam("x", app("z", "x")),
               lam("x", app(lam("k", app("x", "a")), "z"))]
    supplied = [i, erasing, mutual, two, "a"]
    binding = [i, "y", lam("p", app("p", i)), lam("p", app("p", mutual))]
    controls = Counter()
    for client, value, first in product(clients, supplied, binding):
        heads = [lam("z", client), lam("z", app(lam("w", client), "z"))]
        for fn in heads:
            for extra in [[], [i], ["a", "y"]]:
                body = app(fn, first, value, *extra)
                for occurrence in [body, app("y", body), app(lam("y", body), i)]:
                    term = literal(lam("y a", occurrence))
                    before_heads, before_links, sign = inspect(term)
                    controls["terms"] += 1
                    if sign == "negative_cycle":
                        continue
                    controls["source_positive"] += 1
                    missing = indirect(term)
                    steps = 0
                    while (nxt := one(term)) is not None:
                        heads_now, _, kind = inspect(nxt)
                        assert kind == sign and heads_now == before_heads
                        term = nxt
                        steps += 1
                    assert indirect(term) == 0
                    controls["moves"] += steps
                    controls["longest_sequence"] = max(controls["longest_sequence"], steps)
                    if before_heads == 2 and before_links:
                        controls["linked_two_head"] += 1
                        controls["indirect_linked_two_head"] += int(missing > 0)
    assert controls["indirect_linked_two_head"] > 0 and controls["longest_sequence"] > 1
    print(dict(sorted(controls.items())))


if __name__ == "__main__":
    run()
