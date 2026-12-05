"""Replay the two literal graphs and check prefix bounds by head reduction."""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q004"))
from signed_graph import certificate, classify, term_graph


def app(function, *arguments):
    for argument in arguments:
        function = ("app", function, argument)
    return function


def lam(count, body):
    for _ in range(count):
        body = ("lam", body)
    return body


def word(symbols):
    body = 0
    for symbol in reversed(symbols):
        body = app(2 if symbol == "+" else 1, body)
    return lam(3, body)


def numeral(n):
    body = 0
    for _ in range(n):
        body = app(1, body)
    return lam(2, body)


push = lam(2, 1)
peel = lam(1, app(0, 3))  # In h :: x :: a :: w, one more binder above a.
client = lam(4, app(0, app(3, push, peel, 1), app(3, peel, push, 1)))
supplied = lam(3, app(2, app(3, 2, app(3, 1, app(1, 0)))))  # Under n.
candidate = lam(1, app(client, supplied))


def reaches(nodes, start, target):
    work = [start]
    seen = set()
    while work:
        vertex = work.pop()
        if vertex == target:
            return True
        if vertex not in seen:
            seen.add(vertex)
            work.extend(nodes[vertex] or ())
    return False


def inspect(term):
    nodes, root, lambdas, calls = term_graph(term)
    cyclic = [i for i, children in enumerate(nodes)
              if any(reaches(nodes, child, i) for child in children or ())]
    assert classify(nodes)[0] == "positive_recursive"
    assert len(certificate(nodes)) == len(nodes)
    r, = cyclic
    domain, codomain = nodes[r]
    assert r in lambdas & calls and codomain == r and not reaches(nodes, domain, r)
    return dict(nodes=len(nodes), root=root, cycle=r, domain=domain)


def leading_lambdas(body, env):
    # A closure is its expression and term environment. None is a fresh neutral.
    pending = []
    count = 0
    while True:
        if isinstance(body, int):
            closure = env[body]
            if closure is None:
                return count
            body, env = closure
        elif body[0] == "app":
            pending.append((body[2], env))
            body = body[1]
        else:
            if pending:
                arg = pending.pop()
            else:
                count += 1
                arg = None
            env = [arg, *env]
            body = body[1]


def observe(selector, reverse):
    # Free x and a are distinct neutrals; a is index 2 under the peel binder.
    pop = lam(1, app(0, 2))
    p, l = (pop, push) if reverse else (push, pop)
    return leading_lambdas(app(selector, p, l, 0), [None, None])


if __name__ == "__main__":
    print("candidate", inspect(candidate))
    print("client on ++--", inspect(app(client, word("++--"))))
    tested = 0
    for length in range(9):
        for letters in product("+-", repeat=length):
            height = 0
            hi = lo = 0
            for letter in letters:
                height += 1 if letter == "+" else -1
                hi, lo = max(hi, height), min(lo, height)
            assert [observe(word(letters), r) for r in (False, True)] == [hi, -lo]
            tested += 1
    for n in range(9):
        actual = app(lam(1, supplied), numeral(n))
        assert [observe(actual, r) for r in (False, True)] == [n + 1, 0]
    print(f"{tested} words in both orientations; padded numeral inputs 0 through 8: PASS")
