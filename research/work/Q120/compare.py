"""Match an independent exhaustive census with Q110's residuals, term for term."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

from prepare import OLD, classify, compact, term_graph

REFERENCE = {
    17: (853467, 283346273, 44263773, 6504,
         "6a8ef89253c5dd5afb72e85d28c07813fce44dbf6925c20d9d1d4a32ab9a5d0f"),
    18: (2356779, 1413449148, 208188302, 30985,
         "39acc131f605397bbdd23fcf497be3b1ad2d8aa197b8ac3c50accff89c6c8dfb"),
}


@cache
def count(n, depth, shapes=False):
    if n == 1:
        return 1 if shapes else depth
    return count(n-1, depth+1, shapes) + sum(
        count(i, depth, shapes) * count(n-1-i, depth, shapes) for i in range(1, n-1))


@cache
def by_root(n, depth, local):
    """Variable, abstraction and application counts after the two shape tests."""
    if n == 1:
        return depth, 0, 0
    lambdas = sum(by_root(n-1, depth+1, True))
    applications = 0
    for i in range(1, n-1):
        v, l, a = by_root(i, depth, local)
        right = by_root(n-1-i, depth, local)
        applications += (local*v + a)*sum(right) + l*sum(right[1:])
    return 0, lambdas, applications


def parse(s):
    """Read a whole Polish word, rejecting unbound indices."""
    symbols = iter(s)

    def visit(d):
        c = next(symbols)
        if c == "A":
            return ["app", visit(d), visit(d)]
        if c == "L":
            return ["lam", visit(d+1)]
        i = ord(c) - ord("a")
        if not 0 <= i < d:
            raise ValueError(s)
        return i

    term = visit(0)
    if next(symbols, None) is not None:
        raise ValueError(s)
    return term


def census(n, result):
    shapes, terms, tested, kept, _ = REFERENCE[n]
    totals = count(n, 0, True), count(n, 0), sum(
        by_root(n-k, k, False)[2] for k in range(n))
    if totals != (shapes, terms, tested):
        raise ValueError(totals)
    words = result.read_text().splitlines()
    if len(words) != kept or len(set(words)) != kept or any(len(s) != n for s in words):
        raise ValueError("wrong count, size or repeated term")
    return {compact(parse(w)) for w in words}


def scan(n, path):
    h = sha256()
    targets = []
    with path.open() as stream:
        for line in stream:
            if line.startswith("row "):
                continue
            term = json.loads(line)
            tag, _ = classify(term_graph(term)[0])
            h.update((compact([tag, term]) + "\n").encode())
            if tag == "positive_recursive":
                targets.append(compact(term))
            elif tag != "negative_cycle":
                raise ValueError(tag)
    if h.hexdigest() != REFERENCE[n][-1] or len(targets) != REFERENCE[n][3]:
        raise ValueError("unexpected Q110 scan or ordering")
    return targets


def compare(n, raw, independent):
    first = scan(n, raw)
    second = census(n, independent)
    if set(first) != second:
        raise ValueError(Counter(missing=len(set(first)-second), extra=len(second-set(first))))
    if n == 18:
        direct = (OLD / "residual18/subjects.jsonl").read_text().splitlines()
        if len(set(direct)) != 25 or not set(direct) <= second:
            raise ValueError("expected all 25 direct cases")
    digest = sha256("".join(t+"\n" for t in first).encode()).hexdigest()
    print(f"PASS {n} nodes, {len(first)} distinct terms, ordered SHA-256 {digest}")
    return first


if __name__ == "__main__":
    compare(int(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
