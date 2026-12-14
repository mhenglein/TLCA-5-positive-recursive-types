"""Produce kernel checked shape batches without printing either residual list."""
from collections import Counter, defaultdict
import itertools
from pathlib import Path
import sys

from bench import Bench, HERE
from partition import applied, header, joined, read
from hints import answer, cases, collisions, cycle, equations, parse, replay
from prepare import compact, pack, proofs
from infer import Search, Miss, slots, free, all_, BOT, IDENT, FIRST
from join import rows_source, split_name, split_source


class Select(Search):
    """Quantify only selected type variables at a let. Every result still needs infer."""
    def __init__(self, choices, mask):
        super().__init__(choices)
        self.mask = mask
        self.bit = 0

    def generalize(self, ty, c, env):
        ty = self.resolve(ty)
        new = free(ty)
        for t in env:
            new -= free(self.resolve(t))
        for i in sorted(new):
            if self.mask & (1 << self.bit):
                ty, c = all_(i, ty), ("gen", i, c)
            self.bit += 1
        return ty, c


def small(t):
    n = slots(t)
    for k in range(min(2, n) + 1):
        for positions in itertools.combinations(range(n), k):
            for types in itertools.product((BOT, IDENT, FIRST), repeat=k):
                choices = [None] * n
                for i, a in zip(positions, types):
                    choices[i] = a
                full = Select(choices, -1)
                try:
                    _, original = full.visit(t, [])
                except Miss:
                    continue
                for r in range(min(3, full.bit)):
                    for bits in itertools.combinations(range(full.bit), r):
                        s = Select(choices, sum(1 << i for i in bits))
                        try:
                            _, c = s.visit(t, [])
                            return s.render(c)
                        except Miss:
                            pass
                return full.render(original)


def walk(edges):
    """Shortest odd walk in the current multigraph, before all merges."""
    best = None
    for start in edges:
        queue = [(start, False, [])]
        seen = {(start, False)}
        for x, odd, path in queue:
            if best and len(path) + 1 >= len(best):
                break
            for i, output, y in edges.get(x, ()):
                parity = odd if output else not odd
                if y == start and parity:
                    best = path + [(i, output)]
                    break
                if (y, parity) not in seen and y in edges:
                    queue.append((y, parity, path + [(i, output)]))
                    seen.add((y, parity))
        if best and len(best) == 1:
            break
    return best


def trim(es, steps, path):
    for i in reversed(range(len(steps))):
        candidate = steps[:i] + steps[i+1:]
        if replay(es, candidate, path) is not None:
            steps = candidate
    return steps, path


def weight(pair):
    # Each identification rewrites multiple equations. Prefer short merge traces.
    return 4 * len(pair[0]) + len(pair[1])


def early(es, steps, path):
    best = trim(es, steps, path)
    if weight(best) <= 4:
        return best
    rep = list(range(36))
    for j, (u, v, output) in enumerate(steps):
        edges = defaultdict(list)
        for i, (x, a, b) in enumerate(es):
            edges[rep[x]].append((i, False, rep[a]))
            edges[rep[x]].append((i, True, rep[b]))
        hit = walk(edges)
        if hit:
            return min(best, trim(es, steps[:j], hit), key=weight)
        x = rep[es[u][1 + output]]
        y = rep[es[v][1 + output]]
        rep = [y if z == x else z for z in rep]
    return best


def encode(w, direct):
    es = equations(w)
    steps, graph = collisions(es)
    path = cycle(graph)
    if path:
        steps, path = early(es, steps, path)
        start = replay(es, steps, path)
        if start is None:
            raise ValueError(w)
        before = "".join(f"{chr(97+i)}{chr(97+j)}{int(b)}" for i, j, b in steps)
        after = "".join(f"{chr(97+i)}{int(b)}" for i, b in path)
        return f"N{before}.{start}.{after}"
    t = parse(w)
    if compact(t) in direct:
        return "D"
    c = small(t)
    if c is not None:
        return "S" + pack(c)
    if proofs(t):
        return "U"
    raise ValueError(w)


def chunks(rows, limit):
    batch, cost = [], 0
    for row in rows:
        s, n, ts = row
        weight = 2 + n + 4 * len(ts)
        if batch and (cost + weight > limit or len(batch) >= 180):
            yield batch
            batch, cost = [], 0
        batch.append(row)
        cost += weight
    if batch:
        yield batch


def source(b, direct, counts):
    name = answer(b)
    code = header(name, ["Q120Data"]) + "open Q120Stream\n"
    ids = []
    for j, rows in enumerate(chunks(itertools.chain.from_iterable(b.batches), 600)):
        ss = "".join(s for s, _, _ in rows)
        hs = [encode(w, direct) for _, _, ts in rows for w in ts]
        counts.update(h[0] for h in hs)
        code += f"""
private noncomputable def ss{j} : List Shape := patterns% "{ss}"
private noncomputable def hs{j} : List Q120Hints.Hint := hints% "{' '.join(hs)}"
private theorem check{j} : Done {b.k} ss{j} :=
  fast (hs := hs{j}) (by decide +kernel)
"""
        ids.append(j)
    ss = joined([f"ss{j}" for j in ids])
    proof = applied([f"check{j}" for j in ids], "appendDone")
    return code + f"""
noncomputable def patterns := {ss}
theorem checked : Done {b.k} patterns := {proof}

end Problem5.Work.{name}
"""


def bundle(items, prefix, limit, location):
    """Group independent namespaces. Redirect imports, leaving all proof bodies intact."""
    result, group, cost = [], [], 0

    def emit():
        name = prefix + f"{len(result):03d}"
        imports, bodies = {}, []
        for old, code in group:
            before, body = code.split("\n\n", 1)
            for line in before.splitlines():
                dep = line.removeprefix("import Problem5.Work.")
                imports[location.get(dep, dep)] = None
            bodies.append(body)
            location[old] = name
        text = "".join(f"import Problem5.Work.{dep}\n" for dep in imports)
        result.append((name, text + "\n" + "\n".join(bodies)))

    for old, code, work in items:
        if group and cost + work > limit:
            emit()
            group, cost = [], 0
        group.append((old, code))
        cost += work
    if group:
        emit()
    return result


def reduced(grid, blocks):
    for name in ["Q120Stream", "Q120Data"]:
        yield [(name, (HERE / (name + ".lean")).read_text())]
    direct, counts = cases(), Counter()
    location = {}
    work = {b.name: sum(2 + n + 4 * len(ts) for batch in b.batches for _, n, ts in batch)
            for b in blocks}
    items = ((answer(b), source(b, direct, counts), work[b.name]) for b in blocks)
    yield bundle(items, "Q120Batch", 24500, location)
    if counts != Counter(N=108473, S=79876, U=261, D=25):
        raise ValueError(counts)
    print("Checked input counts", counts, flush=True)
    joins = ((split_name(k, i), split_source(k, i, grid),
              1 + sum(len(group) for group in groups) + len(groups))
             for (k, i), groups in grid.items() if any(groups))
    yield bundle(joins, "Q120Join", 35, location)
    # Preserve Q120Rows.rows and the original final module literally.
    [(_, code)] = bundle([("Q120Rows", rows_source(grid), 1)], "Q120Top", 1, location)
    yield [("Q120Rows", code)]


def helpers(bench):
    for name in ["Q120Stream", "Q120Data"]:
        bench.module(name, (HERE / (name + ".lean")).read_text())


if __name__ == "__main__":
    grid, blocks = read(Path(sys.argv[1]))
    bench = Bench(Path(sys.argv[2]))
    helpers(bench)
    direct = cases()
    for i in map(int, sys.argv[3:]):
        b = blocks[i]
        counts = Counter()
        code = source(b, direct, counts)
        print(i, counts, code.count("decide +kernel"), flush=True)
        bench.module(answer(b), code)
