"""Rebuild or check the Lean proofs for the 731 exact thirteen-node negative terms."""

import argparse
from collections import deque
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
EXPORT = ROOT / "research/work/Q110/finite-typing/residual_graphs.py"
DESTINATION = ROOT / "formal/Problem5/Work/Q112RawThirteen.lean"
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
        # The stored links form a forest. Compose their typed equalities along its path.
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
    """Name RawLaws projections before any type equalities have been inferred."""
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
        parent_site, left_site, right_site = (representatives[k] for k in (parent, *graph[parent]))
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


HEADER = """import Problem5.Work.Q112GraphThirteen
import Problem5.Work.Q112SizeThirteenList

/- Generated by research/work/Q112/coverage/certify_thirteen.py.
   Every equation below is a proof about a site in the original lambda term. -/
namespace Problem5.Work.Q112RawThirteen

open Q038SourceSemantics Q112GraphThirteen

set_option Elab.async false
set_option maxRecDepth 30000

private theorem changeArrow {a b c d : Value} (x : a = c) (y : b = d) :
    arrow a b = arrow c d := by cases x; cases y; rfl

"""
FOOTER = """
private theorem table : certificates.map Subtype.val = Q112SizeThirteenList.negativeCases := rfl

/-- Every term in the exact thirteen-node residual table lacks any positive typing. -/
theorem excludedAll {m : Term} (listed : m ∈ Q112SizeThirteenList.negativeCases) :
    ¬ Positive.Typable m := by
  rw [← table] at listed
  obtain ⟨cert, _, same⟩ := List.mem_map.mp listed
  exact same ▸ cert.property

end Problem5.Work.Q112RawThirteen
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update the generated Lean source")
    args = parser.parse_args()
    output = subprocess.check_output([sys.executable, "-B", str(EXPORT), "13", "--show-terms"],
                                     cwd=ROOT, text=True)
    rows = (json.loads(line) for line in output.splitlines() if line.startswith("{"))
    terms = [row["term"] for row in rows if row["verdict"] == "negative_cycle"]
    if len(terms) != 731 or len({json.dumps(t) for t in terms}) != len(terms):
        raise ValueError("The expected 731 distinct subjects were not found")
    declarations = "\n".join(certificate(i, term) for i, term in enumerate(terms))
    table = ",\n".join(f"  ⟨_, e{i}⟩" for i in range(len(terms)))
    source = (HEADER + declarations + "\nprivate def certificates : List {m : Term // ¬ Positive.Typable m} := [\n"
              + table + "]\n" + FOOTER)
    if args.write:
        DESTINATION.write_text(source)
    elif DESTINATION.read_text() != source:
        raise SystemExit("Certificate source differs. Inspect the output of --write.")
    print(f"Matched {len(terms)} raw certificates in the order of the Lean table.")


if __name__ == "__main__":
    main()
