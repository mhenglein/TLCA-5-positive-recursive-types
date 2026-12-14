"""Cross-check the C175 counts in one traversal with mutable binder records."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


def kinds(term):
    hits = set()

    def visit(t, stack, function=False):
        if type(t) is int:
            if not function:
                stack[t][0] = True
        elif t[0] == "lam":
            visit(t[1], [[False]] + stack)
        elif type(t[1]) is list and t[1][0] == "lam":
            # One record per binder. Uses in nested terms update that same record.
            binder = [False]
            visit(t[1][1], [binder] + stack)
            visit(t[2], stack)
            if not binder[0]:
                if t[2] == ["lam", 0]:
                    hits.add("I")
                if t[2] == ["lam", ["lam", 1]]:
                    hits.add("K")
        else:
            visit(t[1], stack, function=True)
            visit(t[2], stack)

    visit(term, [])
    return "".join(sorted(hits)) or "neither"


def main(path):
    totals = Counter()
    digest = hashlib.sha256()
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            tag, term = row["verdict"], row["term"]
            digest.update((json.dumps([tag, term], separators=(",", ":")) + "\n").encode())
            totals[tag, kinds(term)] += 1
    if digest.hexdigest() != "3bbeb5b90de745e67137820cf2a8d06333d79d638e7c59a224d29f31d4aa559b":
        raise ValueError("unexpected ordered export")
    print(sorted(totals.items()))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
