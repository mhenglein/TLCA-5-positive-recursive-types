"""Emit a search index, bounded kernel decisions, and a bridge to the original lists."""
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "negative-replay"))
from certify_fifteen import read_export, lean_term, PART_COUNT

NS = "Problem5.Work.Q118Index"


def order(t):
    """Fixed size, prefix order. Only the Lean raw equality can authorize a hit."""
    if isinstance(t, int):
        return [t]
    if t[0] == "lam":
        return [14, *order(t[1])]
    left = order(t[1])
    return [14 + len(left), *left, *order(t[2])]


def key(term):
    digits = order(term)
    if len(digits) != 15 or not all(0 <= i < 32 for i in digits):
        raise ValueError(term)
    n = 0
    for i in digits:
        n = n * 32 + i
    return n


def tree(xs):
    if not xs:
        return ".empty"
    mid = len(xs) // 2
    term = xs[mid]
    return (f"(.node {key(term)} {lean_term(term)}\n"
            f"  {tree(xs[:mid])} {tree(xs[mid+1:])})")


def join(xs):
    if len(xs) == 1:
        return xs[0][0]
    mid = len(xs) // 2
    return f"(.join {xs[mid][1]} {join(xs[:mid])} {join(xs[mid:])})"


def module(path, imports, body):
    header = "".join(f"import Problem5.Work.{i}\n" for i in imports)
    path.write_text(f"""{header}
namespace {NS}
open Problem5.Work.Q118CoverageLookup
set_option Elab.async false
set_option maxRecDepth 240000
set_option maxHeartbeats 4000000000
{body}
end {NS}
""")


def generate(export, out):
    rows, _ = read_export(export)
    neg = [r["term"] for r in rows]
    pos = [r["term"] for line in export.read_bytes().splitlines() if line.startswith(b"{")
           if (r := json.loads(line))["verdict"] == "positive_recursive"]
    if len(pos) != 642:
        raise ValueError("Wrong positive count")
    for terms in [neg, pos]:
        keys = list(map(key, terms))
        if keys != sorted(set(keys)):
            raise ValueError("Check the index order and term sizes")
    out.mkdir(parents=True, exist_ok=True)
    width = (len(neg) + PART_COUNT - 1) // PART_COUNT
    parts = []
    sources = []
    lemmas = []
    for i in range(PART_COUNT):
        xs = neg[i*width:(i+1)*width]
        name = f"part{i:02d}"
        parts.append((name, key(xs[0])))
        sources.append(f"def {name} : Tree :=\n  {tree(xs)}\n")
        lemmas.append(f"private theorem eq{i:02d} : subjects {name} = "
                      f"Q118NegativeFifteenPart{i:02d}.exportedSubjects := by rfl")
    groups = []
    for i in range(0, PART_COUNT, 8):
        name = f"Q118IndexPart{i:02d}"
        module(out / f"{name}.lean", ["Q118CoverageLookup"], "\n".join(sources[i:i+8]))
        groups.append(name)
    module(out / "Q118Index.lean", groups, f"""
def negatives : Tree := {join(parts)}
def positives : Tree := {tree(pos)}
def fallback := test negatives positives
""")
    # Expose only join nodes, keeping each batch opaque to simplification.
    equations = ", ".join(f"eq{i:02d}" for i in range(PART_COUNT))
    module(out / "Q118IndexExact.lean", ["Q118Index", "Q118NegativeFifteen", "Q118Positive"],
           "\n".join(lemmas) + f"""

theorem posExact : subjects positives = Q118Positive.terms := by rfl

private theorem splitJoin (k : Nat) (l r : Tree) :
    subjects (.join k l r) = subjects l ++ subjects r := rfl

theorem negExact : subjects negatives = Q118NegativeFifteen.negativeCases := by
  rw [Q118NegativeFifteen.negativeCases_exact]
  simp only [negatives, splitJoin, {equations}, List.append_assoc]
  rfl
""")
    module(out / "Q118Row00.lean", ["Q118Index", "Q118Zero"],
           "open Q118Zero\ncertify_zero_row row0 using fallback\n")
    for k in range(1, 13):
        module(out / f"Q118Row{k:02d}.lean", ["Q118Index", "Q118CoverageBatch"],
               f"open Q118CoverageBatch\ncertify_fifteen_row row{k} using fallback at {k}\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    generate(args.export, args.out)
