"""Small kernel decisions on generation, preserving all list boundaries."""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import sys

EXPORT = "dbeb9610163d110a6276e6c9427cca69ca486f07fa0c5e806e313be6db9278dc"
BATCH = 570
BATCHES = 10


@dataclass
class Block:
    name: str
    k: int
    i: int
    p: int
    batches: list

    def terms(self):
        return [w for batch in self.batches for _, _, terms in batch for w in terms]


def groups(rows):
    batch = []
    cost = 0
    for s, n, ts in rows:
        weight = 2 + n
        if batch and (cost + weight > BATCH or len(batch) >= 144):
            yield batch
            batch = []
            cost = 0
        batch.append((s, n, ts))
        cost += weight
    if batch:
        yield batch


def read(path):
    data = path.read_bytes()
    digest = sha256(data).hexdigest()
    if EXPORT and digest != EXPORT:
        raise ValueError("unexpected candidate export")
    stream = iter(data.decode().splitlines())
    grid = {}
    blocks = []
    raw = shapes = 0
    for k in reversed(range(11)):
        for i in range(16):
            tag, a, b, n = next(stream).split()
            if (tag, int(a), int(b)) != ("bucket", k, i):
                raise ValueError((k, i))
            grid[k, i] = []
            for p in range(int(n)):
                tag, q, size = next(stream).split()
                if (tag, int(q)) != ("piece", p):
                    raise ValueError((k, i, p))
                rows = []
                for _ in range(int(size)):
                    s, visits, *ts = next(stream).split()
                    if len(s) + k != 18 or any(len(t) != 18 for t in ts):
                        raise ValueError(s)
                    rows.append((s, int(visits), ts))
                    raw += int(visits)
                    shapes += 1
                batches = list(groups(rows))
                names = []
                for start in range(0, len(batches), BATCHES):
                    name = f"Q120Block{len(blocks):04d}"
                    names.append(name)
                    blocks.append(Block(name, k, i, p, batches[start:start+BATCHES]))
                grid[k, i].append(names)
    if next(stream, None) is not None:
        raise ValueError("trailing lines")
    counts = shapes, raw, sum(len(b.terms()) for b in blocks)
    if counts != (117979, 944608, 188635):
        raise ValueError(counts)
    print("Shapes, assignments, residuals", counts, "blocks", len(blocks), digest, flush=True)
    return grid, blocks


def render(word):
    cs = iter(word)

    def parse():
        c = next(cs)
        if c == "A":
            return f"(.app {parse()} {parse()})"
        if c == "L":
            return f"(.lam {parse()})"
        if c == "v":
            return ".var"
        if "a" <= c <= "r":
            return f"(.var {ord(c)-97})"
        raise ValueError(c)

    s = parse()
    if next(cs, None) is not None:
        raise ValueError(word)
    return s


def combine(items, op):
    if len(items) == 1:
        return items[0]
    mid = len(items)//2
    return op(combine(items[:mid], op), combine(items[mid:], op))


def joined(items):
    return combine(items, lambda x, y: f"({x} ++ {y})")


def applied(items, theorem):
    return combine(items, lambda x, y: f"({theorem} {x} {y})")


def header(name, imports):
    return "".join(f"import Problem5.Work.{m}\n" for m in imports) + f"""
namespace Problem5.Work.{name}
open Q115ShapeTyping Q120Coverage Q120Kernel Q120Parts
set_option Elab.async false
set_option maxRecDepth 180000
set_option maxHeartbeats 1700000000
"""


def literal(items):
    return "[\n  " + ",\n  ".join(map(render, items)) + "]"


def block_source(b):
    code = header(b.name, ["Q120Parts"])
    for j, batch in enumerate(b.batches):
        ss = literal(s for s, _, _ in batch)
        ts = literal(w for _, _, terms in batch for w in terms)
        code += f"""
private def ss{j} : List Shape := {ss}

private def ms{j} : List Term := {ts}

private theorem check{j} : Lists {b.k} ss{j} ms{j} := by unfold Lists; decide +kernel
"""
    ids = range(len(b.batches))
    ss = joined([f"ss{j}" for j in ids])
    ms = joined([f"ms{j}" for j in ids])
    proof = applied([f"check{j}" for j in ids], "appendLists")
    return code + f"""
def patterns := {ss}

def terms := {ms}

theorem exactList : Lists {b.k} patterns terms := {proof}

end Problem5.Work.{b.name}
"""


if __name__ == "__main__":
    grid, blocks = read(Path(sys.argv[1]))
    print("Largest block", max(len(b.terms()) for b in blocks))
    print("Largest piece", max(len(names) for gs in grid.values() for names in gs))
