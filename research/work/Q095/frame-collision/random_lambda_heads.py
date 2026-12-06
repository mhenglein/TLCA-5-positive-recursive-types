"""Random sanity test for distinct lambda-result classes."""

import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve()
WORK = HERE.parents[2]
sys.path.insert(0, str(WORK / "Q071"))
sys.path.insert(0, str(WORK / "Q022/callbacks"))
from check_graphs import literal
from graph import profile, quotient, raw


def term(rng, size, env):
    if size <= 2 or (size < 5 and rng.random() < .3):
        return rng.choice(tuple(env))
    if rng.random() < .35:
        return ("lam", "z", term(rng, size - 1, ("z",) + env))
    left = rng.randrange(1, size - 1)
    return ("app", term(rng, left, env), term(rng, size - 1 - left, env))


def lambda_labels(site, labels):
    out = []
    if site.binder is not None:
        out.append(labels[site.label])
    for child in site.children:
        out.extend(lambda_labels(child, labels))
    return out


def run(seed=1, count=100_000, max_size=20):
    rng = random.Random(seed)
    positive = 0
    for _ in range(count):
        body = term(rng, rng.randint(1, max_size), ("p", "q", "y"))
        subject = literal(("lam", "p", ("lam", "q", ("lam", "y", body))))
        try:
            state = profile(subject)
        except ValueError:
            continue
        positive += 1
        root, size, producers, calls, triples = raw(subject)
        labels = quotient(size, producers, triples)
        heads = lambda_labels(root, labels)
        if len(heads) != len(set(heads)):
            print("found", body, state)
            return
    print({"samples": count, "source_positive": positive,
           "equal_lambda_head": False})


if __name__ == "__main__":
    run()
