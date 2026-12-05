"""List quotient conflict dependencies and shortest output distances on literal controls."""
import argparse
from collections import Counter, deque
from graphlib import CycleError, TopologicalSorter
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORK / "Q045"))
from check_controls import OBSERVER, app, controls, lam, least_set, literal, operands, term_graph
from signed_graph import classify
from sk_frontier import K, S

TWO = ("lam", ("lam", app(1, app(1, 0))))


def output_walk(nodes, start):
    """Each class has at most one output. Include start and stop before a repeat."""
    distance = {}
    v = start
    while v not in distance:
        distance[v] = len(distance)
        if nodes[v] is None:
            break
        v = nodes[v][1]
    return distance


def reverse_pairs(nodes, conflicts):
    """Independently find all reachable conflict inputs by BFS backwards from each target."""
    parents = [[] for _ in nodes]
    for v, edge in enumerate(nodes):
        if edge is not None:
            parents[edge[1]].append(v)
    result = {}
    for q in conflicts:
        distance = {q: 0}
        pending = deque([q])
        while pending:
            child = pending.popleft()
            for parent in parents[child]:
                if parent not in distance:
                    distance[parent] = distance[child] + 1
                    pending.append(parent)
        for r in conflicts:
            a = nodes[r][0]
            if a in distance:
                result[r, q] = distance[a]
    return result


def longest_or_cycle(deps):
    """Return a longest path in a DAG, or a directed cycle with repeated endpoint."""
    try:
        order = list(TopologicalSorter(deps).static_order())
    except CycleError as error:
        # graphlib treats our outgoing neighbors as predecessors.
        cycle = list(reversed(error.args[1]))
        assert all(q in deps[r] for r, q in zip(cycle, cycle[1:]))
        return [], cycle
    best = {}
    for v in order:
        suffix = max((best[q] for q in deps[v]), key=len, default=[])
        best[v] = [v, *suffix]
    return max(best.values(), key=len, default=[]), []


def profile(term):
    nodes, root, producers, calls = term_graph(term)
    positive, walk = classify(nodes)
    if positive == "negative_cycle":
        raise ValueError(f"Expected a source-positive control, got odd walk {walk}")
    selected, conflicts = least_set(nodes, producers, calls)
    pairs = {}
    for r in conflicts:
        for q, distance in output_walk(nodes, nodes[r][0]).items():
            if q in conflicts:
                pairs[r, q] = distance
    assert pairs == reverse_pairs(nodes, conflicts)
    assert all(r != q for r, q in pairs)
    deps = {r: [] for r in conflicts}
    for r, q in sorted(pairs):
        deps[r].append(q)
    chain, cycle = longest_or_cycle(deps)
    return dict(graph=nodes, root=root, source=positive, producers=sorted(producers),
                calls=sorted(calls), selected=sorted(selected),
                conflicts=conflicts, pairs=[[r, q, d] for (r, q), d in sorted(pairs.items())],
                longest_chain=chain, cycle=cycle)


def named_terms():
    yield "22K", app(TWO, TWO, K)
    for name, term, _ in controls():
        yield name, term
    inner = lam("x", app("j", app("f", lam("z", "x")), app("x", "w")))
    yield "UniformInput", literal(lam("f q j w", app("j", app("q", "f"), app("q", inner))))
    # Enforce two distinct lambda-produced, applied types by observing actual lambdas.
    fixed = lam("u", "a")
    yield "MutualProducers", literal(lam("f g t h j k a", app(
        "k", app("h", "f"), app("h", fixed), app("j", "g"), app("j", fixed),
        app("j", app("t", "a")), app("f", "t"), app("g", "f"))))
    b = app(S, app(K, S), K)
    i = app(S, K, K)
    n = app(S, b, i)
    yield "SK17", app(n, n, K)


def cases():
    yield from named_terms()
    tree = TWO
    for count in range(1, 9):
        yield f"Left{count}", app(tree, K)
        tree = app(tree, TWO)
    for name, operand in operands():
        yield name, app(OBSERVER, operand)


def check_controls(rows):
    term = rows["22K"]
    assert term["graph"] == [(4, 4), (4, 4), (0, 1), (5, 3), (3, 3), None]
    assert term["conflicts"] == [0, 1, 2, 4]
    assert term["pairs"] == [[0, 4, 0], [1, 4, 0], [2, 0, 0], [2, 4, 1]]
    assert term["longest_chain"] == [2, 0, 4]
    for name in ["OutsideCycle", "OnCycle", "UniformInput"]:
        assert len(rows[name]["conflicts"]) == 1 and not rows[name]["pairs"]
    mutual = rows["MutualProducers"]
    assert mutual["pairs"] == [[6, 11, 1], [11, 6, 0]] and mutual["cycle"]
    assert mutual["graph"][6][0] == 5 and 5 not in mutual["producers"]
    for count in range(1, 9):
        row = rows[f"Left{count}"]
        assert not row["cycle"] and len(row["longest_chain"]) - 1 == count
    assert rows["Left2"] == rows["22K"]
    fixed = [row for name, row in rows.items() if name.startswith("S17-")]
    assert len(fixed) == 35
    assert all(not row["cycle"] and len(row["longest_chain"]) == 5 for row in fixed)
    assert len(rows["SK17"]["pairs"]) == 81 and len(rows["SK17"]["longest_chain"]) == 4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", help="print the full quotient and (r,q,output steps) triples for one case")
    parser.add_argument("--all", action="store_true", help="print full records for every case as JSON lines")
    args = parser.parse_args()
    rows = {name: profile(term) for name, term in cases()}
    check_controls(rows)
    if args.case and args.case not in rows:
        parser.error(f"unknown case {args.case}")
    for name, row in rows.items():
        if args.case and name != args.case:
            continue
        if args.case or args.all:
            print(json.dumps({"name": name, **row}))
        else:
            witness = row["cycle"] or row["longest_chain"]
            kind = "cycle" if row["cycle"] else "chain"
            print(name, len(row["graph"]), len(row["selected"]), len(row["conflicts"]),
                  len(row["pairs"]), kind, witness)
    if not args.case and not args.all:
        fixed = [v for k, v in rows.items() if k.startswith("S17-")]
        print("S17 acyclic longest chain lengths (edges):",
              sorted(Counter(len(v["longest_chain"]) - 1 for v in fixed if not v["cycle"]).items()))
        print("S17 cyclic:", sum(bool(v["cycle"]) for v in fixed))


if __name__ == "__main__":
    main()
