"""Independent prefix-word census and candidate search. Misses are unknown."""
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compare import parse
from prepare import classify, term_graph, prove, proofs

CLIENT = "ALAaAaLa"
CONTROL = "LLAbLAcAcAba"


@cache
def words(n, depth=0):
    if n == 1:
        return tuple(chr(97+i) for i in range(depth))
    return tuple(["L"+w for w in words(n-1, depth+1)] +
                 ["A"+f+u for i in range(1, n-1)
                  for f in words(i, depth) for u in words(n-1-i, depth)])


def search(w):
    t = parse(CLIENT + w)
    label, _ = classify(term_graph(t)[0])
    if label == "negative_cycle":
        return "cycle"
    if prove(t) is not None:
        return "strict"
    if proofs(t):
        return "unary"
    return "unknown"


if __name__ == "__main__":
    args = words(11)
    print(len(args), len(set(args)), Counter(w.count("L") for w in args),
          sha256("".join(args).encode()).hexdigest())
    print("C182", len(CLIENT+CONTROL), search(CONTROL))
    counts = Counter()
    for w in args:
        result = search(w)
        counts[result] += 1
        if result == "unknown":
            print(w, parse(w))
    print(counts)
