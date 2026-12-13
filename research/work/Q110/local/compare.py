"""Count the new test on the two C167 tables using absolute binder levels."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


def local_calls(t):
    prefix = 0
    while isinstance(t, list) and t[0] == "lam":
        prefix += 1
        t = t[1]

    def facts(u, depth, at):
        # Accumulate local occurrences, local operators, and beta redexes.
        if isinstance(u, int):
            return (prefix <= depth-1-u < at, False, False)
        if u[0] == "lam":
            return facts(u[1], depth+1, at)
        _, f, v = u
        uses, op, redex = map(any, zip(facts(f, depth, at), facts(v, depth, at)))
        if isinstance(f, int):
            op |= prefix <= depth-1-f < at
        else:
            redex |= f[0] == "lam"
        return uses, op, redex

    def visit(v, depth):
        if isinstance(v, int):
            if not 0 <= v < depth:
                raise ValueError("scope")
        elif v[0] == "lam":
            yield from visit(v[1], depth+1)
        else:
            _, f, u = v
            if isinstance(f, int) and depth-1-f < prefix:
                yield facts(u, depth, depth)
            yield from visit(f, depth)
            yield from visit(u, depth)

    yield from visit(t, prefix)


def main(path):
    totals = Counter()
    digests = {k: hashlib.sha256() for k in ("negative_cycle", "positive_recursive")}
    for line in path.read_text().splitlines():
        if not line.startswith("{"):
            continue
        row = json.loads(line)
        term, verdict = row["term"], row["verdict"]
        digests[verdict].update((json.dumps(term, separators=(",", ":")) + "\n").encode())
        sites = list(local_calls(term))
        independent = any(not used for used, _, _ in sites)
        normal = any(not op and not redex for _, op, redex in sites)
        totals[verdict, independent, normal] += 1
    for name, digest in digests.items():
        print(name, digest.hexdigest())
    for key, n in sorted(totals.items()):
        print(*key, n)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
