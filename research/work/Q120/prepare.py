"""Propose evidence in the order of Q110's 18-node scan. Lean checks all claims."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "Q110"
sys.path[:0] = [str(OLD / d) for d in ("strict-sixteen", "unary", "finite-typing")]
from infer import prove
from derive import proofs
from residual_graphs import classify, term_graph


def compact(t):
    return json.dumps(t, separators=(",", ":"))


def size(t):
    return 1 if type(t) is int else 1 + sum(map(size, t[1:]))


def bucket(t):
    k = 0
    while t[0] == "lam":
        k += 1
        t = t[1]
    if t[0] != "app" or size(t) + k != 18:
        raise ValueError("expected a size-18 term with an application after its prefix")
    return k, size(t[1])


def pack(proof):
    # Prefix notation. Lower-case letters are de Bruijn indices.
    labels = {".lam": "L", ".gen": "G", ".inst": "I", ".app": "A",
              ".arr": "R", ".all": "U", "ground": "O"}
    tokens = iter(proof.replace("(", " ").replace(")", " ").split())
    out = []
    for tok in tokens:
        if tok == ".var":
            i = int(next(tokens))
            if not 0 <= i < 26:
                raise ValueError(i)
            out.append(chr(ord("a") + i))
        else:
            if tok == ".all" and next(tokens) != ".star":
                raise ValueError("unexpected kind")
            out.append(labels[tok])
    return "".join(out)


def prepare(path, out):
    counts, rows, direct = Counter(), defaultdict(list), []
    digest = sha256()
    seen = set()
    with path.open() as source:
        for line in source:
            if line.startswith("row "):
                continue
            t = json.loads(line)
            if line in seen or line != compact(t) + "\n":
                raise ValueError("duplicate or malformed line")
            seen.add(line)
            graph = term_graph(t)[0]
            tag, walk = classify(graph)
            digest.update((compact([tag, t]) + "\n").encode())
            if tag == "negative_cycle":
                evidence = "N" + "".join("0" if d == "input" else "1" for _, d, _ in walk)
            elif tag == "positive_recursive":
                cert = prove(t)
                if cert is not None:
                    evidence = "S" + pack(cert)
                elif proofs(t):
                    evidence = "U"
                else:
                    evidence = "D"
                    direct.append(line)
            else:
                raise ValueError(tag)
            counts[evidence[0]] += 1
            rows[bucket(t)].append(evidence)
    if digest.hexdigest() != "39acc131f605397bbdd23fcf497be3b1ad2d8aa197b8ac3c50accff89c6c8dfb":
        raise ValueError("unexpected input ordering or verdicts")
    if "".join(direct) != (OLD / "residual18/subjects.jsonl").read_text():
        raise ValueError("unexpected direct subjects")
    if counts != Counter(N=114796, S=30699, U=261, D=25):
        raise ValueError(counts)
    out.mkdir()
    for k in range(11):
        for i in range(16):
            (out / f"{k}-{i}").write_text("".join(code + "\n" for code in rows.pop((k, i), [])))
    if rows:
        raise ValueError("unexpected split")
    print(dict(sorted(counts.items())), digest.hexdigest())


if __name__ == "__main__":
    prepare(*map(Path, sys.argv[1:]))
