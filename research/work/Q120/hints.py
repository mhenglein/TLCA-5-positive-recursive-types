"""Untrusted proof proposals for Q120Hints. All indices address raw equations."""
from collections import Counter, deque
from pathlib import Path
import sys

from partition import read, applied, header, render
from compare import parse
from prepare import OLD, compact, prove, proofs

WIDTH = 72


def equations(word):
    out = []

    def visit(j, n, g):
        tag = word[j]
        if tag not in ("L", "A"):
            return g[ord(tag) - 97], j+1
        k = len(out)
        out.append(None)
        if tag == "L":
            b, end = visit(j+1, n+2, [n+1] + g)
            out[k] = (n, n+1, b)
        else:
            f, arg = visit(j+1, n+1, g)
            a, end = visit(arg, n+1+2*(arg-j-1), g)
            out[k] = (f, a, n)
        return n, end

    if visit(0, 0, [])[1] != len(word):
        raise ValueError(word)
    return out


def collisions(es):
    """Decompose arrows with equal heads, one component at a time."""
    rep = list(range(36))
    steps = []
    while True:
        seen = {}
        for i, (x, a, b) in enumerate(es):
            x, a, b = rep[x], rep[a], rep[b]
            if x not in seen:
                seen[x] = (i, a, b)
                continue
            j, c, d = seen[x]
            if a != c:
                steps.append((i, j, False))
                src, tgt = a, c
                break
            if b != d:
                steps.append((i, j, True))
                src, tgt = b, d
                break
        else:
            return steps, seen
        rep = [tgt if v == src else v for v in rep]


def cycle(graph):
    """Choose a shortest signed walk, counting input arcs modulo two."""
    best = None
    for start in graph:
        todo = deque([(start, False, [])])
        seen = {(start, False)}
        while todo:
            x, odd, path = todo.popleft()
            if x not in graph or (best and len(path)+1 >= len(best)):
                continue
            i, a, b = graph[x]
            for direction, y in ((False, a), (True, b)):
                parity = odd != (not direction)
                if (y, parity) in seen:
                    continue
                trail = path + [(i, direction)]
                if y == start and parity:
                    best = trail
                    break
                seen.add((y, parity))
                todo.append((y, parity, trail))
        if best and len(best) == 1:
            break
    return best


def replay(es, steps, path):
    if sum(not b for _, b in path) % 2 == 0:
        return None
    rep = list(range(36))
    for i, j, b in steps:
        if rep[es[i][0]] != rep[es[j][0]]:
            return None
        a, c = rep[es[i][1+b]], rep[es[j][1+b]]
        rep = [c if x == a else x for x in rep]
    x = start = rep[es[path[0][0]][0]]
    for i, b in path:
        if rep[es[i][0]] != x:
            return None
        x = rep[es[i][1+b]]
    return start if x == start else None


def negative(word):
    es = equations(word)
    steps, graph = collisions(es)
    path = cycle(graph)
    if not path:
        return None
    for i in reversed(range(len(steps))):
        candidate = steps[:i] + steps[i+1:]
        if replay(es, candidate, path) is not None:
            steps = candidate
    start = replay(es, steps, path)
    if start is None:
        raise ValueError(word)
    before = ",".join(f"({i},{j},{str(b).lower()})" for i, j, b in steps)
    after = ",".join(f"({i},{str(b).lower()})" for i, b in path)
    return f".negative [{before}] {start} [{after}]"


def propose(w, direct, counts):
    hint = negative(w)
    if hint:
        counts["cycle"] += 1
        return hint
    t = parse(w)
    if compact(t) in direct:
        counts["direct"] += 1
        return ".typed .direct"
    c = prove(t)
    if c is not None:
        counts["strict"] += 1
        return ".typed (.strict " + c + ")"
    if proofs(t):
        counts["unary"] += 1
        return ".typed .unary"
    raise ValueError("missing certificate " + w)


def answer(block):
    return "Q120Proof" + block.name[-4:]


def proof_source(block, direct, counts):
    name = answer(block)
    code = header(name, ["Q120Hints", block.name])
    code += "open Q120Hints Omega\nprivate def ground : Ty := .all .star (.var 0)\n"
    terms = block.terms()
    pieces = []
    for start in range(0, len(terms), WIDTH):
        j = len(pieces)
        pairs = [f"({render(w)}, {propose(w, direct, counts)})" for w in terms[start:start+WIDTH]]
        code += f"\nprivate def data{j} : List (Term × Hint) := [\n  " + ",\n  ".join(pairs) + "]\n"
        code += f"""
private theorem batch{j} : Resolved (data{j}.map Prod.fst) :=
  solve (entries := data{j}) (by decide +kernel)
"""
        pieces.append(f"batch{j}")
    proof = applied(pieces, "appendResolved") if pieces else "Q120Kernel.nil"
    return code + f"""
theorem allTerms : Resolved {block.name}.terms :=
  Q120Hints.done {proof} (by decide +kernel)

theorem checked : Done {block.k} {block.name}.patterns :=
  ofList allTerms {block.name}.exactList

end Problem5.Work.{name}
"""


def cases():
    return set((OLD / "residual18/subjects.jsonl").read_text().splitlines())


if __name__ == "__main__":
    _, bs = read(Path(sys.argv[1]))
    counts, direct = Counter(), cases()
    for b in bs:
        proof_source(b, direct, counts)
    print(counts)
