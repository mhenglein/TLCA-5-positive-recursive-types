"""Compare the C167 export using a separate top-down traversal and Lean."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[3] / "formal"
HASHES = {
    "negative_cycle": "5b08d88dcee0564ce0c6f44277fcb68b144c02742b2544b0dd6f275712f30841",
    "positive_recursive": "c7e43376a5efd8b52ca8e1a2cf9d1f677df533fa8186ceafb32dc2943d9e546b",
}


def spine(t, depth):
    # Start from the root and cross off pending arguments at lambdas.
    initial = depth
    pending = unmatched = cancelled = 0
    while not isinstance(t, int):
        if t[0] == "lam":
            depth += 1
            if pending:
                pending -= 1
                cancelled += 1
            else:
                unmatched += 1
        else:
            pending += 1
        t = t[1]
    level = depth-1-t
    if level < 0:
        raise ValueError("free variable in closed input")
    return level if level < initial else None, pending, unmatched, cancelled


def conflicts(t, depth=0):
    if isinstance(t, int):
        return
    if t[0] == "lam":
        yield from conflicts(t[1], depth+1)
        return
    _, f, u = t
    i, p, unmatched, left = spine(f, depth)
    j, r, _, right = spine(u, depth)
    if i is not None and i == j and not unmatched and r <= p:
        yield "cancel" if left or right else "applied" if r else "projection"
    yield from conflicts(f, depth)
    yield from conflicts(u, depth)


def main(export):
    rows = [json.loads(l) for l in export.read_text().splitlines() if l.startswith("{")]
    lines = [json.dumps(row["term"], separators=(",", ":")) + "\n" for row in rows]
    digests = {k: hashlib.sha256() for k in HASHES}
    for row, line in zip(rows, lines, strict=True):
        digests[row["verdict"]].update(line.encode())
    if {k: h.hexdigest() for k, h in digests.items()} != HASHES:
        raise ValueError("Expected the two ordered C167 lists")
    os.environ["LEAN_NUM_THREADS"] = "1"
    subprocess.run(["lake", "build", "Problem5.Work.Q110Spine"], cwd=FORMAL, check=True)
    flags = subprocess.check_output(["lake", "env", "lean", "--run", HERE / "scan.lean"],
                                    cwd=FORMAL, input="".join(lines), text=True).splitlines()
    counts = Counter()
    for row, flag in zip(rows, flags, strict=True):
        hits = set(conflicts(row["term"]))
        if flag != str(int(bool(hits))) or (hits and row["verdict"] != "negative_cycle"):
            raise ValueError(row)
        category = next((c for c in ("projection", "applied", "cancel") if c in hits), "none")
        counts[row["verdict"], category] += 1
    for key, count in sorted(counts.items()):
        print(*key, count)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
