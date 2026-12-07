"""Test shorter closed ancestors under one or two compatible beta contractions."""
import argparse
from collections import defaultdict, Counter
from itertools import combinations, product
from functools import lru_cache
import json

from erasing import erasing_predecessor, has_hole, lift
from beta_predecessors import contract, nodes, outside, predecessors, replace, subterms
from literal_census import checked, classify, lean_term, term_graph


def nonerasing_middles(term):
    # Mark every nonempty set of copies that arose by substituting one argument.
    # Variable-sized copies matter here. Their inverse can be three nodes larger.
    for at, region, _ in subterms(term):
        copies = defaultdict(list)
        for path, child, crossed in subterms(region):
            try:
                arg = outside(child, crossed)
            except ValueError:
                continue
            copies[arg].append((path, crossed))
        for arg, sites in copies.items():
            for count in range(1, len(sites) + 1):
                for group in combinations(sites, count):
                    body = replace(region, dict(group), shift=True)
                    assert contract(body, arg) == region
                    mid = replace(term, {at: ("app", ("lam", body), arg)})
                    assert nodes(mid) <= nodes(term) + 3
                    yield mid


def targets(size):
    for k in range(size - 19):
        for n in range(9, size - k - 3 - 8 + 1):
            clients = checked(n, k + 1, "identity", "peel", 3)
            callbacks = checked(size - k - 3 - n, k + 1, "zero", "one", 12)
            for client, callback in product(clients, callbacks):
                term = ("app", ("lam", client), ("lam", callback))
                for _ in range(k):
                    term = ("lam", term)
                if classify(term_graph(term)[0])[0] != "negative_cycle":
                    yield term


@lru_cache(maxsize=50000)
def packed(t):
    """Unambiguous one-byte-per-node prefix syntax, used only for deduplication."""
    if isinstance(t, int):
        return bytes((2+t,))
    return bytes((0 if t[0] == "lam" else 1,)) + b"".join(packed(x) for x in t[1:])


@lru_cache(maxsize=50000)
def possible_saving(shape):
    # Forget variable names. For each argument shape this counts at least as
    # many equal copies as can occur in a single capture-avoiding substitution.
    counts = Counter()

    def visit(i):
        start = i
        head = shape[i]
        i += 1
        if head < 2:
            i = visit(i)
        if head == 1:
            i = visit(i)
        counts[shape[start:i]] += 1
        return i

    assert visit(0) == len(shape)
    return max(k * (len(s)-1) - len(s) - 2 for s, k in counts.items())


SHAPES = bytes([0, 1] + [2]*254)


def search(size, cap):
    ends = set(targets(size))
    seen = set()
    sizes = Counter()
    direct = set()
    short = set()
    for target in ends:
        for mid in nonerasing_middles(target):
            code = packed(mid)
            if code in seen:
                continue
            seen.add(code)
            n = len(code)
            sizes[n] += 1
            if n <= cap:
                direct.add(mid)
            elif possible_saving(code.translate(SHAPES)) >= n - cap:
                short.update(predecessors(mid, cap))
        source = erasing_predecessor(target, cap)
        if source is not None:
            short.add(source)
        nodes.cache_clear()
        lift.cache_clear()
        has_hole.cache_clear()
    print(f"Target size {size}. Distinct targets {len(ends)}.")
    print("Non-erasing intermediate sizes and counts:", dict(sorted(sizes.items())))
    print(f"Sources through {cap} nodes: {len(direct)} direct, {len(short)} two-step hits returned.")
    for source in sorted(direct | short, key=repr):
        print(nodes(source), lean_term(source))
    return len(ends), len(direct), len(short)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="*", type=int, default=[24, 25])
    args = parser.parse_args()
    total_targets = total_hits = 0
    for size in args.sizes:
        if size not in (24, 25, 26, 27):
            parser.error("The comparison corpus has verified counts at sizes 24 through 27.")
        total, direct, two = search(size, 23)
        assert total == {24: 18, 25: 220, 26: 1571, 27: 10285}[size]
        total_targets += total
        total_hits += direct + two
    print(json.dumps({"status": "PASS" if total_hits == 0 else "FAIL",
                      "summary": f"{total_targets} literal targets; {total_hits} shorter hits."}))
