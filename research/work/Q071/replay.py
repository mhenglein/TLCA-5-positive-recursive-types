"""Kernel-check unchanged raw terms newly accepted after relaxing variable-only classes."""

from pathlib import Path
import subprocess

from graph import cases, quotient, raw
from check_controls import raw_lean


def render_case(name, term):
    root, size, producers, calls, triples = raw(term)
    quotient_ids = quotient(size, producers, triples)
    vertices = sorted(set(quotient_ids))
    dense = {v: i for i, v in enumerate(vertices)}
    labels = [dense[v] for v in quotient_ids]
    count = len(vertices)
    prod = {labels[i] for i in producers}
    use = {labels[i] for i in calls}
    outgoing = [set() for _ in vertices]
    for h, a, b in triples:
        outgoing[labels[h]].add((labels[a], labels[b]))
    selected = set(use)
    work = list(selected)
    while work:
        h = work.pop()
        if h in prod:
            for _, b in outgoing[h]:
                if b not in selected:
                    work.append(b)
                    selected.add(b)
    low = {a for h in selected & prod for a, _ in outgoing[h] if a in selected}
    work = list(low)
    while work:
        h = work.pop()
        if h in selected & prod:
            for _, b in outgoing[h]:
                if b not in low:
                    work.append(b)
                    low.add(b)

    def witness(site):
        if not site.children:
            return "(.var rfl)"
        if site.binder is not None:
            b, = site.children
            return f"(.lam (a := {labels[site.binder]}) (b := {labels[b.label]}) rfl (by decide) {witness(b)})"
        fn, arg = site.children
        return f"(.app (v := {labels[fn.label]}) (a := {labels[arg.label]}) rfl (by decide) {witness(fn)} {witness(arg)})"

    def bit_table(values):
        return "[" + ",".join("true" if i in values else "false" for i in range(count)) + "]"
    edge_table = "[" + ",".join("[" + ",".join(f"({a},{b})" for a,b in sorted(row)) + "]" for row in outgoing) + "]"
    return f"""
namespace {name}
private abbrev V := Fin {count}
private def out (i : V) : List (V × V) := ({edge_table} : List (List (V × V)))[i.val]?.getD []
private def prod (i : V) : Bool := ({bit_table(prod)} : List Bool)[i.val]?.getD false
private def use (i : V) : Bool := ({bit_table(use)} : List Bool)[i.val]?.getD false
private def sel (i : V) : Bool := ({bit_table(selected)} : List Bool)[i.val]?.getD false
private def low (i : V) : Bool := ({bit_table(low)} : List Bool)[i.val]?.getD false
private def m : Term := {raw_lean(term)}
private theorem annotated : Q071ProducerEdges.Annotations (fun i a b => (a,b) ∈ out i)
    (fun i => prod i) (fun i => use i) [] m {labels[root.label]} := {witness(root)}
private theorem rows : ∀ i, Q071CheckedEdges.Row out prod use sel low i := by decide
example : ∃ t, Proper [] t ∧ SystemF [] [] m t := Q071CheckedEdges.certificate annotated rows
end {name}
"""


def main():
    header = "import Problem5.Work.Q071CheckedEdges\nopen Problem5 Problem5.Work Q043ConsumerSets\n"
    wanted = {"original", "reduct", "expanded", "PathFork", "RecursiveFork"}
    terms = {name: term for group, name, term in cases() if group in {"mutual", "supplement"} and name in wanted}
    if set(terms) != wanted:
        raise ValueError(f"Missing literal control(s): {sorted(wanted - terms.keys())}")
    programs = [render_case("Case" + name, terms[name]) for name in sorted(terms)]
    formal = Path(__file__).resolve().parents[3] / "formal"
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=formal, input=header + "".join(programs),
                   text=True, check=True)
    print("Lean checked the relational graph certificate and strict System F typing for all five literal terms.")


if __name__ == "__main__":
    main()
