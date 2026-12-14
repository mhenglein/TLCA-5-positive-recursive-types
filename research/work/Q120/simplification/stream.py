"""Produce kernel checked shape batches without printing either residual list."""
from collections import Counter
import itertools
from pathlib import Path
import re
import sys

from bench import Bench, HERE
from partition import applied, header, joined, read
from hints import answer, cases, negative, parse
from prepare import compact, pack, proofs, prove
from infer import Search, Miss, slots, free, all_, BOT, IDENT, FIRST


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


def encode(w, direct, search):
    hint = negative(w)
    if hint:
        _, steps, start, walk = hint.split()
        def codes(xs):
            return "".join("1" if x == "true" else "0" if x == "false" else chr(97 + int(x))
                           for x in re.findall(r"\d+|true|false", xs))
        return f"N{codes(steps)}.{start}.{codes(walk)}"
    t = parse(w)
    if compact(t) in direct:
        return "D"
    c = search(t)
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


def source(b, direct, counts, search=small, limit=600, theorem="batch"):
    name = answer(b)
    code = header(name, ["Q120Data"]) + "open Q120Stream\n"
    ids = []
    for j, rows in enumerate(chunks(itertools.chain.from_iterable(b.batches), limit)):
        ss = "".join(s for s, _, _ in rows)
        hs = [encode(w, direct, search) for _, _, ts in rows for w in ts]
        counts.update(h[0] for h in hs)
        code += f"""
private def ss{j} : List Shape := patterns% "{ss}"
private def hs{j} : List Q120Hints.Hint := hints% "{' '.join(hs)}"
private theorem check{j} : Done {b.k} ss{j} :=
  {theorem} (hs := hs{j}) (by decide +kernel)
"""
        ids.append(j)
    ss = joined([f"ss{j}" for j in ids])
    proof = applied([f"check{j}" for j in ids], "appendDone")
    return code + f"""
def patterns := {ss}
theorem checked : Done {b.k} patterns := {proof}

end Problem5.Work.{name}
"""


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
