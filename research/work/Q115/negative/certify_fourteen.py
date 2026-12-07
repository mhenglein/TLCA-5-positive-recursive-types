"""Generate the exact Lean certificates for all negative size-14 subjects.

The source export is rebuilt by ``residual_graphs.py`` on every invocation.
The generated certificates are split into small Lean modules so that kernel
replay keeps a bounded memory footprint.  Each part exposes a list of subtype
certificates; the main module concatenates those lists and derives the exact
subject table from them.
"""

import argparse
from collections import deque
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[4]
EXPORT = ROOT / "research/work/Q110/finite-typing/residual_graphs.py"
DESTINATION = ROOT / "formal/Problem5/Work/Q115NegativeFourteen.lean"
PART_PREFIX = "Q115NegativeFourteenPart"
EXPECTED = 4897
PART_COUNT = 16

sys.path.insert(0, str(EXPORT.parent))
from residual_graphs import classify, lean_term


def trans(first, second):
    if first == "rfl":
        return second
    if second == "rfl":
        return first
    return f"({first}).trans ({second})"


class Equalities:
    """Keep a Lean proof for every link between two raw site values."""

    def __init__(self, size):
        self.parent = list(range(size))
        self.links = [[] for _ in range(size)]

    def root(self, site):
        while self.parent[site] != site:
            site = self.parent[site]
        return site

    def merge(self, left, right, proof):
        a, b = self.root(left), self.root(right)
        if a == b:
            return False
        self.parent[b] = a
        self.links[left].append((right, proof))
        self.links[right].append((left, f"({proof}).symm"))
        return True

    def proof(self, left, right):
        if left == right:
            return "rfl"
        # The stored links form a forest.  Compose typed equalities along its path.
        seen = {left}
        queue = deque([(left, "rfl")])
        while queue:
            site, path = queue.popleft()
            for other, step in self.links[site]:
                if other in seen:
                    continue
                extended = trans(path, step)
                if other == right:
                    return extended
                seen.add(other)
                queue.append((other, extended))
        raise ValueError(f"No equality was derived between sites {left} and {right}")


def raw_laws(term):
    """Name RawLaws projections before inferring any type equalities."""
    sites, arrows, lookups = [], [], []

    def new(prefix, end):
        expression = "." + end
        for field in reversed(prefix):
            expression = f"(.{field} {expression})"
        sites.append(expression)
        return len(sites) - 1

    def visit(node, prefix, context, law):
        result = new(prefix, "result")
        if isinstance(node, int):
            lookups.append((context[node], result, law))
        elif node[0] == "lam":
            binder = new(prefix, "binder")
            body = visit(node[1], prefix + ["body"], [binder] + context, law + ".2")
            arrows.append((result, binder, body, law + ".1"))
        else:
            fn = visit(node[1], prefix + ["fn"], context, law + ".2.1")
            arg = visit(node[2], prefix + ["arg"], context, law + ".2.2")
            arrows.append((fn, arg, result, law + ".1"))
        return result

    visit(term, [], [], "laws")
    return sites, arrows, lookups


def arrow_equalities(arrows, equalities):
    """Equal parent arrows imply equal inputs and equal outputs."""
    steps = []
    while True:
        previous = len(steps)
        for i, (a, x, y, left) in enumerate(arrows):
            for b, u, v, right in arrows[i + 1:]:
                if equalities.root(a) != equalities.root(b):
                    continue
                if equalities.root(x) == equalities.root(u) and equalities.root(y) == equalities.root(v):
                    continue
                proof = trans(f"({left}).symm", trans(equalities.proof(a, b), right))
                name = f"joint{len(steps)}"
                steps.append(f"  have {name} := arrowInj ({proof})")
                equalities.merge(x, u, name + ".1")
                equalities.merge(y, v, name + ".2")
        if len(steps) == previous:
            return steps


def has_outer_variable(term):
    if isinstance(term, int):
        return term > 0
    return any(has_outer_variable(child) for child in term[1:])


def certificate(index, term):
    """Build one proof-producing Lean declaration from one signed graph."""
    sites, arrows, lookups = raw_laws(term)
    equalities = Equalities(len(sites))
    for binder, occurrence, witness in lookups:
        equalities.merge(binder, occurrence, witness)
    steps = arrow_equalities(arrows, equalities)

    roots = sorted({equalities.root(i) for i in range(len(sites))})
    vertex = {root: i for i, root in enumerate(roots)}
    representatives = [
        min((i for i in range(len(sites)) if equalities.root(i) == root), key=lambda i: len(sites[i]))
        for root in roots
    ]
    graph = [None] * len(roots)
    origins = {}
    for raw in arrows:
        parent, left, right = (vertex[equalities.root(i)] for i in raw[:3])
        if graph[parent] is not None and graph[parent] != (left, right):
            raise ValueError("Arrow components remain unequal")
        graph[parent] = (left, right)
        origins[parent] = raw

    verdict, walk = classify(graph)
    if verdict != "negative_cycle":
        raise ValueError(f"Row {index} has no certified odd walk")

    for parent in sorted({source for source, _, _ in walk}):
        a, x, y, raw = origins[parent]
        parent_site, left_site, right_site = (
            representatives[k] for k in (parent, *graph[parent])
        )
        transport = f"changeArrow ({equalities.proof(x, left_site)}) ({equalities.proof(y, right_site)})"
        proof = trans(equalities.proof(parent_site, a), trans(raw, transport))
        goal = f"(v {sites[parent_site]}) = arrow (v {sites[left_site]}) (v {sites[right_site]})"
        steps.append(f"  have edge{parent} : {goal} := {proof}")

    walk_proof = ".nil"
    for parent, side, _ in reversed(walk):
        walk_proof = f"(.{side} edge{parent} {walk_proof})"

    simp = ["RawLaws", "List.getElem?_cons_zero"]
    if has_outer_variable(term):
        simp.append("List.getElem?_cons_succ")
    simp.append("Option.some.injEq")
    return "\n".join([
        f"private def t{index} : Term := {lean_term(term)}",
        f"private theorem e{index} : ¬ Positive.Typable t{index} := by",
        "  rintro ⟨g, t, _, h⟩",
        "  obtain ⟨v, _, laws⟩ := rawAssignment (sourceEquations h (fun _ _ => False))",
        f"  simp only [t{index}, {', '.join(simp)}] at laws",
        *steps,
        f"  exact noOddSignedCycle {walk_proof} (by rfl)",
        "",
    ])


PART_HEADER = """import Problem5.Work.Q112GraphThirteen

/- Generated by research/work/Q115/negative/certify_fourteen.py.
   Every equation below is a kernel-checked proof about a site in the raw term. -/
namespace Problem5.Work.{namespace}

open Problem5 Positive Q038SourceSemantics Q112GraphThirteen

set_option Elab.async false
set_option maxRecDepth 30000

private theorem changeArrow {{a b c d : Value}} (x : a = c) (y : b = d) :
    arrow a b = arrow c d := by cases x; cases y; rfl

"""


PART_FOOTER = """
def certificates : List {{m : Term // ¬ Positive.Typable m}} := [
{table}]

end Problem5.Work.{namespace}
"""


def part_source(part, start, terms):
    namespace = f"{PART_PREFIX}{part:02d}"
    declarations = "\n".join(certificate(start + offset, term) for offset, term in enumerate(terms))
    table = ",\n".join(f"  ⟨_, e{start + offset}⟩" for offset in range(len(terms)))
    return (PART_HEADER.format(namespace=namespace) + declarations +
            PART_FOOTER.format(namespace=namespace, table=table))


def main_source(part_lengths):
    imports = "\n".join(
        f"import Problem5.Work.{PART_PREFIX}{part:02d}" for part in range(PART_COUNT)
    )
    append = "\n    ".join(
        f"{PART_PREFIX}{part:02d}.certificates ++" for part in range(PART_COUNT - 1)
    )
    # The final part has no trailing append operator.
    append += f"\n    {PART_PREFIX}{PART_COUNT - 1:02d}.certificates"
    return f"""{imports}

/- Generated by research/work/Q115/negative/certify_fourteen.py.
   The certificate lists are the exact order of the fresh size-14 export. -/
namespace Problem5.Work.Q115NegativeFourteen

open Problem5 Positive

set_option maxRecDepth 50000

def negativeCertificates : List {{m : Term // ¬ Positive.Typable m}} :=
  {append}

/-- The exact 4,897 raw size-14 subjects with an odd signed cycle. -/
def negativeCases : List Term := negativeCertificates.map Subtype.val

def negativeIn : List {{m : Term // ¬ Positive.Typable m}} → Term → Bool
  | [], _ => false
  | cert :: rest, m => (cert.val == m) || negativeIn rest m

/-- A Boolean membership test backed by the proof-producing certificate table. -/
def negative (m : Term) : Bool := negativeIn negativeCertificates m

private theorem negativeIn_sound
    (cs : List {{m : Term // ¬ Positive.Typable m}}) {{m : Term}}
    (tested : negativeIn cs m = true) : ¬ Positive.Typable m := by
  induction cs with
  | nil => simp [negativeIn] at tested
  | cons cert rest ih =>
      simp only [negativeIn, Bool.or_eq_true] at tested
      rcases tested with same | tail
      · have eq : cert.val = m := by simpa only [beq_iff_eq] using same
        exact eq ▸ cert.property
      · exact ih tail

private theorem negativeIn_mem
    (cs : List {{m : Term // ¬ Positive.Typable m}}) {{m : Term}} :
    negativeIn cs m = true ↔ ∃ cert, cert ∈ cs ∧ cert.val = m := by
  induction cs with
  | nil => simp [negativeIn]
  | cons cert rest ih =>
      simp [negativeIn, ih, beq_iff_eq]

/-- Every successful Boolean check has a kernel-checked negative certificate. -/
theorem negativeSound {{m : Term}} (tested : negative m = true) :
    ¬ Positive.Typable m := by
  exact negativeIn_sound negativeCertificates tested

/-- The Boolean checker is exact membership in the certificate-derived table. -/
theorem negative_iff_mem {{m : Term}} :
    negative m = true ↔ m ∈ negativeCases := by
  change negativeIn negativeCertificates m = true ↔
    m ∈ negativeCertificates.map Subtype.val
  rw [negativeIn_mem]
  constructor
  · rintro ⟨cert, listed, same⟩
    exact List.mem_map.mpr ⟨cert, listed, same⟩
  · intro listed
    obtain ⟨cert, listed, same⟩ := List.mem_map.mp listed
    exact ⟨cert, listed, same⟩

/-- Every listed subject has a kernel-checked negative certificate. -/
theorem excludedAll {{m : Term}} (listed : m ∈ negativeCases) :
    ¬ Positive.Typable m := by
  unfold negativeCases at listed
  obtain ⟨cert, _, same⟩ := List.mem_map.mp listed
  exact same ▸ cert.property

theorem negativeCases_length : negativeCases.length = {EXPECTED} := by
  rfl

def firstNegative : Term :=
  (Q115NegativeFourteenPart00.certificates.get ⟨0, by decide⟩).val

/-- A small visible smoke check for the Boolean interface. -/
theorem negativeFirst : negative firstNegative = true := by
  simp [firstNegative, negative, negativeIn, negativeCertificates,
    Q115NegativeFourteenPart00.certificates]

end Problem5.Work.Q115NegativeFourteen
"""


def read_terms():
    output = subprocess.check_output(
        [sys.executable, "-B", str(EXPORT), "14", "--show-terms"],
        cwd=ROOT,
        text=True,
    )
    rows = (json.loads(line) for line in output.splitlines() if line.startswith("{"))
    terms = [row["term"] for row in rows if row["verdict"] == "negative_cycle"]
    if len(terms) != EXPECTED or len({json.dumps(t) for t in terms}) != EXPECTED:
        raise ValueError(f"Expected {EXPECTED} distinct negative subjects, got {len(terms)}")
    return terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write generated Lean sources")
    args = parser.parse_args()
    terms = read_terms()
    chunk = (len(terms) + PART_COUNT - 1) // PART_COUNT
    parts = [terms[start:start + chunk] for start in range(0, len(terms), chunk)]
    if len(parts) != PART_COUNT:
        raise ValueError(f"Expected exactly {PART_COUNT} parts, got {len(parts)}")

    if args.write:
        for part, subjects in enumerate(parts):
            destination = ROOT / "formal/Problem5/Work" / f"{PART_PREFIX}{part:02d}.lean"
            destination.write_text(part_source(part, part * chunk, subjects))
        DESTINATION.write_text(main_source([len(part) for part in parts]))
    else:
        for part, subjects in enumerate(parts):
            destination = ROOT / "formal/Problem5/Work" / f"{PART_PREFIX}{part:02d}.lean"
            expected = part_source(part, part * chunk, subjects)
            if not destination.exists() or destination.read_text() != expected:
                raise SystemExit(f"Certificate source differs: {destination}")
        if not DESTINATION.exists() or DESTINATION.read_text() != main_source([len(part) for part in parts]):
            raise SystemExit(f"Certificate source differs: {DESTINATION}")
    print(f"Matched {len(terms)} negative size-14 subjects in {len(parts)} Lean parts.")
    print("Part sizes:", ", ".join(str(len(part)) for part in parts))


if __name__ == "__main__":
    main()
