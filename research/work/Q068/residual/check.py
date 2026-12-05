"""Reproduce the Q071 two-conflict counts for the Q068 residual control.

This is a small independent replay of the relational quotient and the two
output-path rules.  The definitions intentionally mirror Q071's graph.py:
full=True unifies every repeated arrow head, while full=False only unifies
heads that have literal lambda producers.
"""

from collections import defaultdict, deque
import argparse
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parents[4]
RESEARCH_WORK = WORK / "research" / "work"
sys.path.insert(0, str(RESEARCH_WORK / "Q062"))
from dependencies import profile as source_profile
sys.path.insert(0, str(RESEARCH_WORK / "Q043"))
from replay_rings import incidence
from signed_graph import Equations


TERM = (
    "lam",
    (
        "lam",
        (
            "app",
            ("lam", ("app", 0, ("app", 0, ("app", 0, 2)))),
            ("lam", ("lam", 1)),
        ),
    ),
)


def raw(term):
    root, nodes, producers, calls, _ = incidence(term)
    triples = []

    def visit(site):
        if site.binder is not None:
            triples.append((site.label, site.binder, site.children[0].label))
        elif site.children:
            fn, arg = site.children
            triples.append((fn.label, arg.label, site.label))
        for child in site.children:
            visit(child)

    visit(root)
    return root, len(nodes), producers, calls, triples


def quotient(size, producers, triples, full):
    parent = list(range(size))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def merge(i, j):
        i, j = find(i), find(j)
        if i == j:
            return False
        parent[max(i, j)] = min(i, j)
        return True

    while True:
        marked = {find(i) for i in producers}
        edges = defaultdict(list)
        for h, a, b in triples:
            edges[find(h)].append((a, b))
        changed = False
        for h, choices in edges.items():
            if full or h in marked:
                a, b = choices[0]
                for x, y in choices[1:]:
                    changed |= merge(a, x)
                    changed |= merge(b, y)
        if not changed:
            return [find(i) for i in range(size)]


def q004_labels(root):
    """Use Q004's canonical quotient numbering for the full comparison."""
    eq = Equations()
    raw_ids = {}

    def visit(site):
        if site.binder is not None:
            binder = eq.node()
            raw_ids[site.binder] = binder
            head = eq.node((binder, visit(site.children[0])))
            eq.lambdas.add(head)
        elif site.children:
            fn, arg = map(visit, site.children)
            head = eq.node()
            eq.equations.append((fn, eq.node((arg, head))))
            eq.calls.add(fn)
        elif site.label in raw_ids:
            return raw_ids[site.label]
        else:
            head = eq.node()
        raw_ids[site.label] = head
        return head

    eq.graph(visit(root))
    roots = [i for i, parent in enumerate(eq.parent) if i == parent]
    ids = {root: i for i, root in enumerate(roots)}
    return [ids[eq.find(raw_ids[i])] for i in range(len(raw_ids))]


def distances(edges, start):
    reach = {start: 0}
    pending = deque([start])
    while pending:
        head = pending.popleft()
        for child in edges.get(head, ()):
            if child not in reach:
                reach[child] = reach[head] + 1
                pending.append(child)
    return reach


def measure(labels, producers, calls, triples):
    marked = {labels[i] for i in producers}
    edges = defaultdict(set)
    for h, a, b in triples:
        edges[labels[h]].add((labels[a], labels[b]))
    assert all(len(edges[h]) == 1 for h in marked)

    selected = {labels[i] for i in calls}
    pending = list(selected)
    while pending:
        v = pending.pop()
        if v in marked:
            _, result = next(iter(edges[v]))
            if result not in selected:
                selected.add(result)
                pending.append(result)

    conflicts = {}
    for head in marked & selected:
        argument, _ = next(iter(edges[head]))
        if argument in selected:
            conflicts[head] = argument

    outputs = {head: {result for _, result in branches}
               for head, branches in edges.items()}

    def links_via(adjacency):
        links = {}
        for head, argument in conflicts.items():
            reach = distances(adjacency, argument)
            for target in conflicts.keys() & reach.keys():
                links[head, target] = reach[target]
        return [[head, target, distance]
                for (head, target), distance in sorted(links.items())]

    selected_outputs = {
        head: outputs[head] for head in marked & selected
    }
    return {
        "classes": len(set(labels)),
        "selected": sorted(selected),
        "producers": sorted(marked),
        "calls": sorted({labels[i] for i in calls}),
        "conflicts": sorted(conflicts),
        "links": links_via(outputs),
        "producer_links": links_via(selected_outputs),
        "edges": {head: sorted(branches)
                  for head, branches in sorted(edges.items())},
    }


def bound_occurrences(term, target=0):
    if isinstance(term, int):
        return int(term == target)
    if term[0] == "lam":
        return bound_occurrences(term[1], target + 1)
    return bound_occurrences(term[1], target) + bound_occurrences(term[2], target)


def redex_count_and_max_use(term):
    if isinstance(term, int):
        return 0, 0
    if term[0] == "lam":
        return redex_count_and_max_use(term[1])
    fn, arg = term[1], term[2]
    left = redex_count_and_max_use(fn)
    right = redex_count_and_max_use(arg)
    here = (1, bound_occurrences(fn[1])) if isinstance(fn, tuple) and fn[0] == "lam" else (0, 0)
    return left[0] + right[0] + here[0], max(left[1], right[1], here[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="match the graph input to both typing proofs in Lean")
    args = parser.parse_args()
    root, size, producers, calls, triples = raw(TERM)
    rows = {}
    rows["full"] = measure(q004_labels(root), producers, calls, triples)
    rows["relational"] = measure(quotient(size, producers, triples, False),
                                  producers, calls, triples)

    source = source_profile(TERM)["source"]
    redexes, max_use = redex_count_and_max_use(TERM)
    assert source == "positive_recursive"
    assert redexes == 1 and max_use == 3
    assert rows["full"]["classes"] == 7
    assert rows["full"]["conflicts"] == [1, 2]
    assert rows["full"]["links"] == [[2, 1, 0]]
    assert rows["full"]["producer_links"] == [[2, 1, 0]]
    assert rows["relational"]["classes"] == 7
    assert rows["relational"]["conflicts"] == [5, 6]
    assert rows["relational"]["links"] == [[5, 6, 0]]
    assert rows["relational"]["producer_links"] == [[5, 6, 0]]
    if args.lean:
        from replay import check, raw_lean
        check("import Problem5.Work.Q068Residual\nopen Problem5 Problem5.Work\n"
              f"example : Q068Residual.candidate = {raw_lean(TERM)} := rfl\n"
              f"example : ∃ t, Q043ConsumerSets.SystemF [] [] {raw_lean(TERM)} t := "
              "⟨_, Q068Residual.targetSystemF⟩\n"
              f"example : ∃ t, Positive.HasType [] {raw_lean(TERM)} t := ⟨_, Q068Residual.sourcePositive⟩\n")
    print({"source": source, "redexes": redexes, "max_bound_use": max_use,
           "full": rows["full"], "relational": rows["relational"]})


if __name__ == "__main__":
    main()
