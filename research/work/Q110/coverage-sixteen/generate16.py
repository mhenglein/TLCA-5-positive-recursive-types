"""Build lookup tables in C167 order. Lean checks the raw term at every hit."""
from pathlib import Path
import json
import hashlib
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "Q118/coverage"))
from generate import order, join, lean_term, PART_COUNT


NEGATIVE_SHA = "5b08d88dcee0564ce0c6f44277fcb68b144c02742b2544b0dd6f275712f30841"
POSITIVE_SHA = "c7e43376a5efd8b52ca8e1a2cf9d1f677df533fa8186ceafb32dc2943d9e546b"


def key(term):
    # Reuse Q118CoverageLookup.key. No injectivity assumption in the proof.
    digits = order(term)
    if len(digits) != 16 or not all(0 <= d < 32 for d in digits):
        raise ValueError(term)
    n = 0
    for d in digits:
        n = n * 32 + d
    return n


def tree(xs):
    if not xs:
        return ".empty"
    mid = len(xs) // 2
    term = xs[mid]
    return (f"(.node {key(term)} {lean_term(term)}\n"
            f"  {tree(xs[:mid])} {tree(xs[mid+1:])})")


def module(out, name, imports, body):
    header = "".join(f"import Problem5.Work.{i}\n" for i in imports)
    (out / (name + ".lean")).write_text(f"""{header}
namespace Problem5.Work.Q110IndexSixteen
open Problem5.Work.Q118CoverageLookup
set_option Elab.async false
set_option maxRecDepth 240000
set_option maxHeartbeats 4000000000
{body}
end Problem5.Work.Q110IndexSixteen
""")


def generate(export, out):
    records = [json.loads(line) for line in export.read_bytes().splitlines() if line.startswith(b"{")]
    pos = [r["term"] for r in records if r["verdict"] == "positive_recursive"]
    neg = [r["term"] for r in records if r["verdict"] == "negative_cycle"]
    if (len(pos), len(neg), len(records)) != (1435, 26995, 28430):
        raise ValueError("Expected both C167 tables")
    for terms, digest in ((neg, NEGATIVE_SHA), (pos, POSITIVE_SHA)):
        content = "".join(json.dumps(t, separators=(",", ":")) + "\n" for t in terms)
        if hashlib.sha256(content.encode()).hexdigest() != digest:
            raise ValueError("Table differs from the checked C167 subjects")
        keys = list(map(key, terms))
        if keys != sorted(set(keys)):
            raise ValueError("Check the index order and term sizes")
    out.mkdir(parents=True)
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
                      f"Q110NegativeSixteenPart{i:02d}.exportedSubjects := by rfl")
    groups = []
    for i in range(0, PART_COUNT, 8):
        name = f"Q110IndexSixteenPart{i:02d}"
        module(out, name, ["Q118CoverageLookup"], "\n".join(sources[i:i+8]))
        groups.append(name)
    module(out, "Q110IndexSixteen", groups + ["Q110CoverageSixteen"], f"""
def negatives : Tree := {join(parts)}
def positives : Tree := {tree(pos)}
def fallback (m : Term) := Q110SixteenCuts.cut m || test negatives positives m
""")
    equations = ", ".join(f"eq{i:02d}" for i in range(PART_COUNT))
    module(out, "Q110IndexSixteenExact",
           ["Q110IndexSixteen", "Q110NegativeSixteen", "Q110StrictSixteenTable"],
           "\n".join(lemmas) + f"""

theorem posExact : subjects positives = Q110StrictSixteenTable.terms := by rfl

private theorem splitJoin (k : Nat) (l r : Tree) :
    subjects (.join k l r) = subjects l ++ subjects r := rfl

theorem negExact : subjects negatives = Q110NegativeSixteen.negativeCases := by
  rw [Q110NegativeSixteen.negativeCases_exact]
  simp only [negatives, splitJoin, {equations}, List.append_assoc]
  rfl
""")
    tests = []
    for table, other in ((neg, ".empty positives"), (pos, "negatives .empty")):
        for t in (table[0], table[-1]):
            m = lean_term(t)
            tests.append(f"example : fallback {m} = true ∧ "
                         f"(Q110SixteenCuts.cut {m} || test {other} {m}) = false := by decide +kernel")
    module(out, "Q110SixteenOmissions", ["Q110IndexSixteen"], "\n".join(tests))
    for k in range(14):
        helper = "Q110SixteenBoundary" if k <= 2 else "Q110CoverageSixteenBatch"
        command = "certify_boundary_row" if k <= 2 else "certify_sixteen_row"
        module(out, f"Q110RowSixteen{k:02d}", ["Q110IndexSixteen", helper],
               f"open Q110CoverageSixteen\n{command} row{k} using fallback at {k}\n")


if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
