"""Compare the two size-18 traversals. Optional diagnostic, independent of the theorem."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from compare import parse
from partition import read
from prepare import OLD, bucket


def word(m):
    if type(m) is int:
        return chr(97 + m)
    if m[0] == "lam":
        return "L" + word(m[1])
    if m[0] == "app":
        return "A" + word(m[1]) + word(m[2])
    raise ValueError(m)


def check(raw, evidence, export):
    grid, blocks = read(export)
    terms = [x for b in blocks for x in b.terms()]
    current = set(terms)
    if len(current) != 188635:
        raise ValueError("duplicate term in kernel proposals")
    for x in terms:
        if word(parse(x)) != x:
            raise ValueError("incorrect index or spelling")
    digest = sha256("".join(t+"\n" for t in terms).encode()).hexdigest()
    if digest != "902baeabcd76c1cd43bbf4e95f5fe9e4ecedbab0bcc1809bd20b06dc8c5041ab":
        raise ValueError("changed proposal order")
    # A Q110 residual has a surface filling, so a zero visit count
    # for its shape in the new export indicates a uniform test hit.
    zero = {"L" * b.k + s for b in blocks for batch in b.batches for s, n, _ in batch if n == 0}
    tags = {ki: iter((evidence / f"{ki[0]}-{ki[1]}").read_text().splitlines()) for ki in grid}
    older, direct, counts = set(), [], Counter()
    with raw.open() as lines:
        for line in lines:
            if line.startswith("row "):
                continue
            m = json.loads(line)
            x = word(m)
            tag = next(tags[bucket(m)])[0]
            shape = "".join("v" if t.islower() else t for t in x)
            if x in older or (x in current) != (shape not in zero):
                raise ValueError(x)
            older.add(x)
            counts[tag, x in current] += 1
            if tag == "D":
                direct.append(line)
    if any(next(it, None) is not None for it in tags.values()):
        raise ValueError("unused tag")
    if "".join(direct) != (OLD / "residual18/subjects.jsonl").read_text():
        raise ValueError("wrong direct list")
    if len(current - older) != 52286 or counts != {
        ("N", True): 108473, ("S", True): 27590, ("U", True): 261, ("D", True): 25,
        ("N", False): 6323, ("S", False): 3109,
    }:
        raise ValueError(counts)
    print("PASS", counts, "new only", len(current - older), "SHA-256", digest)


if __name__ == "__main__":
    check(*map(Path, sys.argv[1:]))
