"""Build lookup tables in C175 order. Lean checks the raw term at every hit."""
from pathlib import Path
import json
import hashlib
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "Q118/coverage"))
from generate import order, join, lean_term, PART_COUNT


NEGATIVE_SHA = "7a6c52dfaddd92e9bad7e86185a2b641494491c7a380d0760f2468a25cbcd240"
POSITIVE_SHA = "978178f8a85e4ebb7b58149f6f5f5a6b1170f9dd3e5433d4b956e100681ca87a"


def key(term):
    # Reuse Q118CoverageLookup.key. No injectivity assumption in the proof.
    digits = order(term)
    if len(digits) != 17 or not all(0 <= d < 32 for d in digits):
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
namespace Problem5.Work.Q110IndexSeventeen
open Problem5.Work.Q118CoverageLookup
set_option Elab.async false
set_option maxRecDepth 240000
set_option maxHeartbeats 4000000000
{body}
end Problem5.Work.Q110IndexSeventeen
""")


def generate(export, out):
    records = [json.loads(line) for line in export.read_bytes().splitlines() if line.startswith(b"{")]
    pos = [r["term"] for r in records if r["verdict"] == "positive_recursive"]
    neg = [r["term"] for r in records if r["verdict"] == "negative_cycle"]
    if (len(pos), len(neg), len(records)) != (7297, 27206, 34503):
        raise ValueError("Expected both C175 tables")
    for terms, digest in ((neg, NEGATIVE_SHA), (pos, POSITIVE_SHA)):
        content = "".join(json.dumps(t, separators=(",", ":")) + "\n" for t in terms)
        if hashlib.sha256(content.encode()).hexdigest() != digest:
            raise ValueError("Table differs from the checked C175 subjects")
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
                      f"Q110NegativeSeventeenPart{i:02d}.exportedSubjects := by rfl")
    groups = []
    for i in range(0, PART_COUNT, 8):
        name = f"Q110IndexSeventeenPart{i:02d}"
        module(out, name, ["Q118CoverageLookup"], "\n".join(sources[i:i+8]))
        groups.append(name)
    goods = []
    for i in range(0, len(pos), 2048):
        name = f"good{i}"
        goods.append((name, key(pos[i])))
        group = f"Q110IndexSeventeenGood{i}"
        module(out, group, ["Q118CoverageLookup"], f"def {name} : Tree :=\n  {tree(pos[i:i+2048])}")
        groups.append(group)
    module(out, "Q110IndexSeventeen", groups, f"""
def negatives : Tree := {join(parts)}
def positives : Tree := {join(goods)}
def priority (neg pos : Tree) (m : Term) : Bool :=
  Q110FiniteTyping.covered m || lookup (key 0 m) m neg ||
    lookup (key 0 m) m pos || Q110OrdinaryEleven.ordinary m

def fallback (m : Term) := priority negatives positives m

theorem same (m : Term) : fallback m = test negatives positives m := by
  simp only [fallback, priority, test, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]
""")
    equations = ", ".join(f"eq{i:02d}" for i in range(PART_COUNT))
    module(out, "Q110IndexSeventeenExact",
           ["Q110IndexSeventeen", "Q110NegativeSeventeen", "Q110TargetSeventeen"],
           "\n".join(lemmas) + f"""

theorem posExact : subjects positives = Q110TargetSeventeen.terms := by rfl

private theorem splitJoin (k : Nat) (l r : Tree) :
    subjects (.join k l r) = subjects l ++ subjects r := rfl

theorem negExact : subjects negatives = Q110NegativeSeventeen.negativeCases := by
  rw [Q110NegativeSeventeen.negativeCases_exact]
  simp only [negatives, splitJoin, {equations}, List.append_assoc]
  rfl
""")
    tests = []
    for table, other in ((neg, ".empty positives"), (pos, "negatives .empty")):
        for t in (table[0], table[-1]):
            m = lean_term(t)
            tests.append(f"example : fallback {m} = true ∧ "
                         f"(priority {other} {m}) = false := by decide +kernel")
    module(out, "Q110SeventeenOmissions", ["Q110IndexSeventeen"], "\n".join(tests))

    generate_rows(out)


def generate_rows(out):
    wide = "Q110WideSeventeen"
    (out / (wide + ".lean")).write_bytes((HERE / (wide + ".lean")).read_bytes())
    helpers = ["Q110IndexSeventeen", "Q110CoverageSeventeenBatch"]
    for k in range(15):
        name = f"Q110RowSeventeen{k:02d}"
        command = f"certify_seventeen_row row{k} using fallback at {k}"
        if k >= 4:
            module(out, name, helpers, f"open Q110CoverageSeventeen\n{command}\n")
            continue
        imports = []
        proofs = []
        for i in range(16):
            if 6 <= i and k+i < 16 and (k or k+i+1 < 16):
                part = f"{name}Left{i:02d}"
                imports.append(part)
                proof = f"split{k}_{i}"
                if i == 14:
                    module(out, part, ["Q110IndexSeventeen", wide], "open Q110CoverageSeventeen\n"
                           f"certify_wide {proof} using fallback at {k}\n")
                else:
                    module(out, part, helpers, "open Q110CoverageSeventeen\n"
                           f"certify_seventeen_split {proof} using fallback at {k}, {i}\n")
                proofs.append(proof)
            else:
                proofs.append("by decide +kernel")
        proofs.append("trivial")
        module(out, name, imports, f"""
open Q110CoverageSeventeen Q115BucketProof
theorem row{k} (i : Nat) (hi : i < 16) : bucket fallback {k} i = true := by
  have all : AllFrom (fun j => bucket fallback {k} j = true) 0 16 :=
    ⟨{", ".join(proofs)}⟩
  exact entry all (Nat.zero_le _) hi
""")


if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
