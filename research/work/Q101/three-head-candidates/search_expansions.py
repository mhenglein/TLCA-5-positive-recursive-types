"""Search small beta-expansions and alias expansions of the published 22K.

This is a falsification control only.  Every generated term contracts to the
same 22K subtree by construction; a surviving three-conflict row still needs
a Lean source proof and an explicit reduction proof.
"""

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve()
WORK = HERE.parents[2]
sys.path.insert(0, str(WORK / "Q071"))
sys.path.insert(0, str(WORK / "Q022/callbacks"))

from check_graphs import app, lam, literal  # noqa: E402
from graph import measure, profile, quotient, raw  # noqa: E402


I = lam("i", "i")
K = lam("x y", "x")
TWO = lam("f x", app("f", app("f", "x")))
TWO_TWO_K = app(app(TWO, TWO), K)


def children(term):
    if isinstance(term, str):
        return ()
    if term[0] == "lam":
        return ((0, term[2]),)
    return ((0, term[1]), (1, term[2]))


def replace_at(term, path, replacement):
    if not path:
        return replacement
    if term[0] == "lam":
        assert path[0] == 0
        return ("lam", term[1], replace_at(term[2], path[1:], replacement))
    assert term[0] == "app"
    if path[0] == 0:
        return ("app", replace_at(term[1], path[1:], replacement), term[2])
    return ("app", term[1], replace_at(term[2], path[1:], replacement))


def sites(term, path=()):
    yield path, term
    for index, child in children(term):
        yield from sites(child, path + (index,))


def source_graph(term):
    literal_term = literal(term)
    state = profile(literal_term)
    root, size, producers, calls, triples = raw(literal_term)
    labels = quotient(size, producers, triples)
    graph = measure(labels, producers, calls, triples)
    return state, graph, literal_term


def row(kind, path, term):
    try:
        state, graph, literal_term = source_graph(term)
    except (AssertionError, ValueError):
        return {"kind": kind, "path": path, "status": "invalid"}
    return {
        "kind": kind,
        "path": path,
        "status": state["source"],
        "classes": graph["classes"],
        "conflicts": graph["conflicts"],
        "links": graph["links"],
        "term": literal_term,
    }


def main():
    rows = []
    # Unused-argument expansion at every site, with a closed identity argument.
    for path, subterm in sites(TWO_TWO_K):
        expanded = app(lam("q101_unused", subterm), I)
        term = replace_at(TWO_TWO_K, path, expanded)
        rows.append(row("unused", path, term))

    # One-use alias expansion at every non-variable site.  The selected
    # subterm is the argument and one occurrence is replaced by a fresh q.
    for path, subterm in sites(TWO_TWO_K):
        if isinstance(subterm, str):
            continue
        for alias_path, argument in sites(subterm):
            if isinstance(argument, str):
                continue
            body = replace_at(subterm, alias_path, "q101_alias")
            expanded = app(lam("q101_alias", body), argument)
            term = replace_at(TWO_TWO_K, path, expanded)
            rows.append(row("alias", path + alias_path, term))

    counts = {}
    survivors = []
    for result in rows:
        key = (result["kind"], result["status"], len(result.get("conflicts", [])))
        counts[key] = counts.get(key, 0) + 1
        if result.get("status") in {"simple", "positive_recursive"} and len(result.get("conflicts", [])) == 3:
            survivors.append(result)
    print(json.dumps({
        "base": source_graph(TWO_TWO_K)[0]["source"],
        "base_conflicts": source_graph(TWO_TWO_K)[1]["conflicts"],
        "generated": len(rows),
        "counts": {"|".join(map(str, key)): value for key, value in sorted(counts.items(), key=str)},
        "three_conflict_survivors": len(survivors),
    }, sort_keys=True))
    for result in survivors[:20]:
        print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
