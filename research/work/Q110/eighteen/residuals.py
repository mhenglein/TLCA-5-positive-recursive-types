"""Independent structural comparison and untrusted graph and target searches."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / name) for name in
                ("strict-sixteen", "sixteen", "spine")]
from restricted import levels, accepts, removable, occurrences, classify, term_graph
from compare import conflicts
from infer import prove


def key(t):
    return json.dumps(t, separators=(",", ":"))


def local(t, count, depth=0, op=False):
    """Two independent flags. A redex implies demand but need not use a local."""
    if type(t) is int:
        hit = depth <= t < depth + count
        return hit, op and hit
    if t[0] == "lam":
        used, needed = local(t[1], count, depth+1)
        return used, op or needed
    left = local(t[1], count, depth, True)
    right = local(t[2], count, depth)
    return left[0] or right[0], left[1] or right[1]


def bare(t, depth=0, op=False):
    if type(t) is int:
        return not op and t == depth
    if t[0] == "lam":
        return bare(t[1], depth+1)
    return bare(t[1], depth, True) or bare(t[2], depth)


def extra(t, count=0):
    if type(t) is int:
        return True
    if t[0] == "lam":
        return extra(t[1], count+1)
    _, f, u = t
    if type(f) is int:
        if f >= count and not all(local(u, count)):
            return False
    elif f[0] == "lam":
        if occurrences(f[1]) == 0 and not all(local(u, count)):
            return False
        if u in (["lam", 0], ["lam", ["lam", 1]]) and not bare(f[1]):
            return False
    return extra(f, count) and extra(u, count)


def strip(t):
    k = 0
    while type(t) is list and t[0] == "lam":
        k += 1
        t = t[1]
    return k, t


def size(t):
    return 1 if type(t) is int else 1 + sum(map(size, t[1:]))


def control(old):
    rows = {}
    digest = hashlib.sha256()
    with old.open() as stream:
        for line in stream:
            r = json.loads(line)
            t = r["term"]
            digest.update((key([r["verdict"], t])+"\n").encode())
            if extra(strip(t)[1]):
                rows[key(t)] = r["verdict"]
    if digest.hexdigest() != "3bbeb5b90de745e67137820cf2a8d06333d79d638e7c59a224d29f31d4aa559b":
        raise ValueError("expected the ordered C175 export")
    return rows


def check(n, path, ref):
    k = n-8
    tested = early = ordinary = count = 0
    seen = {}
    counts = Counter()
    digest = hashlib.sha256()
    with (path / f"raw{n}").open() as stream, (path / f"size{n}.jsonl").open("x") as out, \
            (path / f"miss{n}").open("x") as missed:
        for line in stream:
            if line.startswith("row "):
                row, a, b, c = map(int, line.split()[1:])
                if k != row or min(a, b, c) < 0 or a != b+c+count:
                    raise ValueError("row mismatch")
                k -= 1
                tested += a
                early += b
                ordinary += c
                count = 0
                continue
            t = json.loads(line)
            prefix, body = strip(t)
            if (size(t) != n or k != prefix or type(body) is int or not accepts(levels(t, 0))
                    or removable(t) or set(conflicts(t)) or not extra(body)
                    or key(t) in seen or key(t)+"\n" != line):
                raise ValueError(line)
            graph, _, _, _ = term_graph(t)
            verdict, walk = classify(graph)
            if verdict == "negative_cycle":
                if sum(side == "input" for _, side, _ in walk) % 2 != 1:
                    raise ValueError("even parity")
                for i, (a, side, b) in enumerate(walk):
                    if side not in ("input", "output") or a != walk[i-1][2] or graph[a][side == "output"] != b:
                        raise ValueError("invalid walk")
            elif verdict == "positive_recursive":
                if prove(t) is None:
                    counts["miss"] += 1
                    missed.write(line)
            else:
                raise ValueError(verdict)
            seen[key(t)] = verdict
            counts[verdict] += 1
            count += 1
            digest.update((key([verdict, t])+"\n").encode())
            out.write(json.dumps(dict(term=t, graph=graph, verdict=verdict, walk=walk))+"\n")
    if k != -1 or count or tested != early + ordinary + len(seen):
        raise ValueError("incomplete rows")
    if ref is not None and seen != ref:
        raise ValueError(("reference mismatch", len(seen), len(ref)))
    print(n, tested, early, ordinary, len(seen), dict(counts), digest.hexdigest(), flush=True)


if __name__ == "__main__":
    old, path = map(Path, sys.argv[1:])
    check(17, path, control(old))
    check(18, path, None)
