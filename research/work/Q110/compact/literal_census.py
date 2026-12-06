"""Census of closed literal identity/peel clients with generic gaps zero and one."""

import argparse
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research/work/Q004"))
from signed_graph import classify, term_graph

# A shape keeps every node, including lambda binders, and forgets variable names.
@cache
def shapes(size):
    if size == 1:
        return (None,)
    lambdas = [("lam", body) for body in shapes(size - 1)]
    apps = [
        ("app", left, right)
        for n in range(1, size - 1)
        for left, right in product(shapes(n), shapes(size - n - 1))
    ]
    return tuple(lambdas + apps)


def tagged(shape, tag):
    return shape is not None and shape[0] == tag


def requirements(shape, index, pattern, path=()):
    """Yield the forced leaf indices for each possible occurrence of a pattern."""
    if shape is None:
        return
    if shape[0] == "lam":
        yield from requirements(shape[1], index + 1, pattern, path + (1,))
        return
    _, fn, arg = shape
    if fn is None:
        head = {path + (1,): index}
        if pattern == "identity" and tagged(arg, "lam") and arg[1] is None:
            yield head | {path + (2, 1): 0}
        if pattern == "zero" and tagged(arg, "app") and arg[1] is None:
            yield head | {path + (2, 1): index}
        if pattern in ("peel", "one") and tagged(arg, "lam"):
            body = arg[1]
            if tagged(body, "app") and body[1] is None:
                inner = 0 if pattern == "peel" else index + 1
                yield head | {path + (2, 1, 1): inner}
    yield from requirements(fn, index, pattern, path + (1,))
    yield from requirements(arg, index, pattern, path + (2,))


def assign(shape, depth, forced, path=()):
    if shape is None:
        if path not in forced:
            yield from range(depth)
        elif forced[path] < depth:
            yield forced[path]
    elif shape[0] == "lam":
        for body in assign(shape[1], depth + 1, forced, path + (1,)):
            yield ("lam", body)
    else:
        left = assign(shape[1], depth, forced, path + (1,))
        right = assign(shape[2], depth, forced, path + (2,))
        for fn, arg in product(left, right):
            yield ("app", fn, arg)


@cache
def terms(size, depth, first, second):
    found = set()
    for shape in shapes(size):
        first_paths = requirements(shape, 0, first)
        second_paths = requirements(shape, 0, second)
        for left, right in product(first_paths, second_paths):
            if all(right.get(p, v) == v for p, v in left.items()):
                found.update(assign(shape, depth, left | right))
    return found


# The independent count folds variable, lambda and application flags over the
# whole raw grammar. It does not choose occurrences or fill unlabeled shapes.
VAR_ZERO, VAR_MARK, CALL_ZERO, CALL_MARK, LAMBDA_ZERO, LAMBDA_MARK, IDENTITY = [
    1 << i for i in range(7)
]
PATTERNS = (IDENTITY, LAMBDA_ZERO, CALL_MARK, LAMBDA_MARK)


@cache
def counts(size, depth, index):
    result = Counter()
    if size == 1:
        for v in range(depth):
            head = (VAR_ZERO if v == 0 else 0) | (VAR_MARK if v == index else 0)
            result[head, 0] += 1
        return result
    for (body, seen), n in counts(size - 1, depth + 1, index + 1).items():
        head = (IDENTITY if body & VAR_ZERO else 0)
        if body & CALL_ZERO:
            head |= LAMBDA_ZERO
        if body & CALL_MARK:
            head |= LAMBDA_MARK
        result[head, seen] += n
    for size_fn in range(1, size - 1):
        fs = counts(size_fn, depth, index)
        args = counts(size - size_fn - 1, depth, index)
        for ((fn, seen_fn), nf), ((arg, seen_arg), na) in product(fs.items(), args.items()):
            head = (CALL_ZERO if fn & VAR_ZERO else 0)
            seen = seen_fn | seen_arg
            if fn & VAR_MARK:
                head |= CALL_MARK
                for i, required in enumerate(PATTERNS):
                    if arg & required:
                        seen |= 1 << i
            result[head, seen] += nf * na
    return result


def checked(size, depth, first, second, mask):
    candidates = terms(size, depth, first, second)
    expected = sum(n for (_, seen), n in counts(size, depth, 0).items() if seen & mask == mask)
    assert len(candidates) == expected
    return candidates


def odd_walk(nodes, walk):
    assert walk and walk[-1][2] == walk[0][0]
    assert sum(side == "input" for _, side, _ in walk) % 2 == 1
    for i, (start, side, end) in enumerate(walk):
        assert start == walk[i-1][2]
        assert nodes[start][0 if side == "input" else 1] == end


def lean_term(m):
    if isinstance(m, int):
        return f"(.var {m})"
    return "(." + m[0] + " " + " ".join(lean_term(a) for a in m[1:]) + ")"


def main(check_lean=True):
    identity = ("lam", 0)
    nested = ("app", 0, ("lam", ("app", 0, ("app", 2, ("app", 1, identity)))))
    callback = ("lam", ("app", 1, ("lam", ("app", 2, ("app", 2, 1)))))
    witness = ("lam", ("app", ("lam", nested), ("lam", callback)))
    if check_lean:
        formal = ROOT / "formal"
        subprocess.run(["lake", "build", "Problem5.Work.Q110Identity"], cwd=formal, check=True)
        query = f"import Problem5.Work.Q110Identity\nexample : Problem5.Work.Q110Identity.witness = {lean_term(witness)} := rfl\n"
        subprocess.run(["lake", "env", "lean", "--stdin"], cwd=formal, input=query, text=True, check=True)
    expected = {20: (4, 0), 21: (26, 0), 22: (150, 0), 23: (888, 0), 24: (4828, 18)}
    for size, (total, positive) in expected.items():
        admitted = set()
        failed = 0
        # The two marked client calls cost at least 9 nodes, and the two
        # marked callback gaps cost at least 8. The outer redex costs 3.
        for k in range(size - 19):
            for n in range(9, size - k - 3 - 8 + 1):
                clients = checked(n, k + 1, "identity", "peel", 3)
                callbacks = checked(size - k - 3 - n, k + 1, "zero", "one", 12)
                for client, body in product(clients, callbacks):
                    m = ("app", ("lam", client), ("lam", body))
                    for _ in range(k):
                        m = ("lam", m)
                    graph, _, _, _ = term_graph(m)
                    verdict, walk = classify(graph)
                    if verdict == "negative_cycle":
                        odd_walk(graph, walk)
                        failed += 1
                    else:
                        assert verdict == "positive_recursive"
                        admitted.add(m)
        assert (failed + len(admitted), len(admitted)) == (total, positive)
        if size == 24:
            assert witness in admitted
        print(f"{size} nodes: {total} terms, {failed} negative cycles, {len(admitted)} positive graphs")


    print(json.dumps({
        "status": "PASS",
        "summary": "All 1,068 literal-family terms below 24 have negative cycles; 18 graphs pass at size 24.",
        "lean_subject_comparison": check_lean,
    }))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graphs-only", action="store_true",
                        help="run the independent grammar counts and graphs without the Lean comparison")
    main(check_lean=not parser.parse_args().graphs_only)
