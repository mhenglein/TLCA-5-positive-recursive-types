"""Compute the least producer-deterministic quotient and its conflict dependencies."""
import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORK / "Q062"))
from dependencies import OBSERVER, TWO, K, app, lam, literal, named_terms, operands, profile
from replay_rings import incidence
from replay import check, lean_checks, positive_term_check, raw_lean
from sk_frontier import expand
from signed_graph import Equations

sys.path.insert(0, str(WORK / "Q068/mutual"))
from check import observing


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


def quotient(size, producers, triples, full=False):
    # Minimum raw site is the canonical name. Rebuild all buckets after every pass.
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
    chosen = {labels[i] for i in calls}
    pending = list(chosen)
    while pending:
        v = pending.pop()
        if v in marked:
            _, b = next(iter(edges[v]))
            if b not in chosen:
                chosen.add(b)
                pending.append(b)
    conflicts = {}
    for h in marked & chosen:
        a, _ = next(iter(edges[h]))
        if a in chosen:
            conflicts[h] = a
    outputs = {h: {b for _, b in branches} for h, branches in edges.items()}

    def links_via(adjacency):
        links = {}
        for h, a in conflicts.items():
            reach = distances(adjacency, a)
            for q in conflicts.keys() & reach.keys():
                links[h, q] = reach[q]
        # Independent reverse search: can q reach input(h) in the reversed relation?
        reverse = defaultdict(set)
        for h, targets in adjacency.items():
            for q in targets:
                reverse[q].add(h)
        backwards = {}
        for q in conflicts:
            reach = distances(reverse, q)
            for h, a in conflicts.items():
                if a in reach:
                    backwards[h, q] = reach[a]
        assert links == backwards
        return sorted((h, q, n) for (h, q), n in links.items())

    selected_outputs = {h: outputs[h] for h in marked & chosen}
    return dict(classes=len(set(labels)), selected=sorted(chosen), producers=sorted(marked),
                calls=sorted({labels[i] for i in calls}), conflicts=sorted(conflicts),
                links=links_via(outputs), producer_links=links_via(selected_outputs),
                edges={h: sorted(es) for h, es in sorted(edges.items())})



def q004_labels(root):
    """Use the Q004 graph engine and its original numbering on these same occurrence sites."""
    eq = Equations()
    raw_ids = {}

    def visit(site):
        if site.binder is not None:
            binder = eq.node()
            raw_ids[site.binder] = binder
            i = eq.node((binder, visit(site.children[0])))
            eq.lambdas.add(i)
        elif site.children:
            fn, arg = map(visit, site.children)
            i = eq.node()
            eq.equations.append((fn, eq.node((arg, i))))
            eq.calls.add(fn)
        elif site.label in raw_ids:
            return raw_ids[site.label]
        else:
            i = eq.node()  # First occurrence of a free variable.
        raw_ids[site.label] = i
        return i

    eq.graph(visit(root))
    roots = [i for i, parent in enumerate(eq.parent) if i == parent]
    ids = {root: i for i, root in enumerate(roots)}
    return [ids[eq.find(raw_ids[i])] for i in range(len(raw_ids))]


def compare(term):
    root, size, producers, calls, triples = raw(term)
    canonical = quotient(size, producers, triples, full=True)
    reference = q004_labels(root)
    translate = dict(zip(canonical, reference))
    assert len(translate) == len(set(reference)) and all(translate[i] == j for i, j in zip(canonical, reference))
    full = measure(reference, producers, calls, triples)
    checked = profile(term)
    assert full["producers"] == checked["producers"] and full["calls"] == checked["calls"]
    assert full["selected"] == checked["selected"] and full["conflicts"] == checked["conflicts"]
    assert full["links"] == list(map(tuple, checked["pairs"]))
    assert full["edges"] == {h: [e] for h, e in enumerate(checked["graph"]) if e is not None}

    labels = quotient(size, producers, triples)
    assert labels == quotient(size, producers, list(reversed(triples)))
    projection = dict(zip(labels, reference))
    assert all(projection[i] == j for i, j in zip(labels, reference))
    relational = measure(labels, producers, calls, triples)
    # Compare actual partitions, not only row statistics.
    assert len(set(reference)) <= len(set(labels))
    assert all((projection[a], projection[b]) in full["edges"][projection[h]]
               for h, choices in relational["edges"].items() for a, b in choices)
    return dict(source=checked["source"], full=full, relational=relational, to_full=projection)


def cases():
    yield "22K", "22K", app(TWO, TWO, K)
    for key, t in operands():
        yield "observers", key, app(OBSERVER, t)
    binders = "f g t h j k a"
    yield "mutual", "original", dict(named_terms())["MutualProducers"]
    yield "mutual", "reduct", literal(lam(binders, observing("a")))
    yield "mutual", "expanded", literal(lam(binders, app(lam("w", observing("w")), "a")))
    path = WORK.parents[1] / "results/sk-witnesses.jsonl"
    for line in path.read_text().splitlines():
        row = json.loads(line)
        yield "SK", row["display"], expand(row["tree"])

    yield "supplement", "identity", literal(lam("x", "x"))
    p_body = app("c", app("p", lam("h", app("x", "d"))),
                 app("p", lam("h", lam("z", app("z", "d")))), app("p", lam("h", "y")),
                 app("y", "w"), app("x", "d"), app("l", "x"), app("l", lam("e", "y")))
    fork = app(lam("x", app(lam("p", p_body), lam("b", "d"))), "u")
    yield "supplement", "PathFork", literal(lam("y u d w c l", fork))
    recursive_body = app(p_body, app("n", "w"), app("n", lam("e", "w")))
    recursive_fork = app(lam("x", app(lam("p", recursive_body), lam("b", "d"))), "u")
    yield "supplement", "RecursiveFork", literal(lam("y u d w c l n", recursive_fork))


def regression():
    # Class 1 has multiple calls before it merges with producer 3 via the input of 0.
    triples = [(1, 5, 6), (1, 7, 8), (3, 9, 10), (0, 1, 2), (0, 3, 4)]
    labels = quotient(11, {0, 3}, triples)
    assert labels == [0, 1, 2, 1, 2, 5, 6, 5, 6, 5, 6]
    # Conflict 0's input 1 has two independent output branches, one to each of 4 and 5.
    triples = [(0, 1, 2), (1, 6, 4), (1, 7, 5), (4, 6, 2), (5, 7, 2), (6, 2, 3), (7, 2, 3)]
    labels = quotient(8, {0, 4, 5}, triples)
    test = measure(labels, {0, 4, 5}, {0, 1, 4, 5, 6, 7}, triples)
    assert test["links"] == [(0, 4, 1), (0, 5, 1)] and not test["producer_links"]


def summary(rows):
    for kind in ("full", "relational"):
        data = [row[kind] for row in rows]
        counts = {key: [len(g[key]) for g in data] for key in ("conflicts", "links", "producer_links")}
        print(kind, {key: (min(v), max(v), sum(v)) for key, v in counts.items()},
              "no links (all / selected producer):", counts["links"].count(0), counts["producer_links"].count(0))
    print("strictly finer partitions:", sum(r["relational"]["classes"] > r["full"]["classes"] for r in rows))
    for kind in ("full", "relational"):
        print(kind, "class total:", sum(row[kind]["classes"] for row in rows),
              "cases with changed link triples on restricting paths:",
              sum(row[kind]["links"] != row[kind]["producer_links"] for row in rows))
    for key in ("conflicts", "links", "producer_links"):
        changes = [len(row["relational"][key]) - len(row["full"][key]) for row in rows]
        print(key, "fewer / equal / more after changing quotient:",
              sum(x < 0 for x in changes), changes.count(0), sum(x > 0 for x in changes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", help="one case by stable S17 identifier, S/K display or control name")
    parser.add_argument("--all", action="store_true", help="print every graph and link distance as JSON lines")
    parser.add_argument("--lean", action="store_true", help="also check both RecursiveFork typings and the three mutual literals in Lean")
    args = parser.parse_args()
    if args.lean:
        terms = {name: term for group, name, term in cases() if group in {"mutual", "supplement"}}
        fork = terms["RecursiveFork"]
        program = ["import Problem5.Work.Q068MutualControl", "open Problem5 Problem5.Work",
                   positive_term_check("RecursiveFork", fork, raw_lean(fork))]
        for name in ("original", "reduct", "expanded"):
            program.append(f"example : Q068MutualControl.{name} = {raw_lean(terms[name])} := rfl")
        check("\n".join(program))
        # The fourth outer binder is w. Q004 checks this actual certificate using only proper types.
        check(lean_checks([{"term": fork, "marked": [(0, 0, 0)]}]))
    regression()
    groups = defaultdict(list)
    for group, name, term in cases():
        if args.case and args.case != name:
            continue
        row = compare(term)
        groups[group].append(row)
        if name == "PathFork":
            assert row["source"] == "simple"
            assert row["full"]["producer_links"] == [(19, 0, 1), (19, 14, 0)]
            assert row["relational"]["links"] == [(13, 1, 1)] and not row["relational"]["producer_links"]
            assert row["relational"]["edges"][3] == [(5, 1), (5, 39)]
        if name == "RecursiveFork":
            assert row["source"] == "positive_recursive"
            assert row["full"]["links"] == row["full"]["producer_links"] == [
                (0, 17, 0), (22, 0, 1), (22, 12, 0), (22, 17, 2)]
            assert row["relational"]["conflicts"] == [1, 15, 18]
            assert row["relational"]["links"] == [(15, 1, 1)] and not row["relational"]["producer_links"]
        if name == "22K":
            assert row["full"]["producer_links"] == [(0, 4, 0), (1, 4, 0), (2, 0, 0), (2, 4, 1)]
        if group == "mutual":
            assert len(row["full"]["producer_links"]) == 1 and not row["relational"]["conflicts"]
        if args.case or args.all:
            print(json.dumps({"case": name, **row}, sort_keys=True))
    if args.case and not groups:
        parser.error(f"unknown case {args.case!r}")
    if not args.case:
        assert {group: len(rows) for group, rows in groups.items()} == {
            "22K": 1, "observers": 35, "mutual": 3, "SK": 224, "supplement": 3}
        if not args.all:
            for group, rows in groups.items():
                print(group, len(rows))
                summary(rows)


if __name__ == "__main__":
    main()
