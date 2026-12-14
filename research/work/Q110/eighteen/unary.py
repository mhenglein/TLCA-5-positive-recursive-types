"""Try existing unary proof search on each strict miss. This does not check proofs."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "unary"))
from derive import proofs


def callback(middle):
    lam = lambda t: ["lam", t]
    app = lambda f, u: ["app", f, u]
    client = lam(app(0, app(0, lam(0))))
    q = app(1, 0)
    if middle:
        q = app(2, q)
    return app(client, lam(lam(app(1, lam(app(2, q))))))


def check(out):
    old = (out / "miss17").read_text().splitlines()
    if sorted(old) != sorted((HERE.parent / "unary/subjects.jsonl").read_text().splitlines()):
        raise ValueError("different size-17 misses")
    if not all(proofs(json.loads(t)) for t in old):
        raise ValueError("failed to recover unary proof trees")
    rows = list(map(json.loads, (out / "miss18").read_text().splitlines()))
    rest = [t for t in rows if not proofs(t)]
    if callback(False) not in [json.loads(line)["term"] for line in
            (out / "size18.jsonl").read_text().splitlines() if '"positive_recursive"' in line]:
        raise ValueError("missing 18-node control")
    if proofs(callback(True)):
        raise ValueError("apparent proof of a known separator")
    print(len(rows), "strict misses,", len(rows)-len(rest), "unary trees,", len(rest), "other cases")
    for t in rest:
        print(json.dumps(t, separators=(",", ":")))


if __name__ == "__main__":
    check(Path(sys.argv[1]))
