"""Search the external two-frame shape for a certified positive two-head witness.

This is a falsification tool only.  A surviving row must still be replayed in
Lean before it can answer Q095.
"""

from functools import lru_cache
from pathlib import Path
import sys
from collections import Counter

HERE = Path(__file__).resolve()
WORK = HERE.parents[2]
sys.path.insert(0, str(WORK / "Q071"))
sys.path.insert(0, str(WORK / "Q022/callbacks"))
from check_graphs import app, lam, literal
from graph import measure, profile, quotient, raw


IDENTITY = lam("i", "i")


@lru_cache(None)
def terms(size, depth=0):
    atoms = ["p", "q", "y"]
    if depth:
        atoms.append("z")
    if size == 1:
        return tuple(atoms)
    result = []
    for left_size in range(1, size - 1):
        right_size = size - 1 - left_size
        for left in terms(left_size, depth):
            for right in terms(right_size, depth):
                result.append(app(left, right))
    for body in terms(size - 1, depth + 1):
        result.append(lam("z", body))
    # Lambda shadowing makes some trees alpha-equivalent.  Deduplicate the
    # concrete syntax so the exploratory counts remain reproducible.
    return tuple(dict.fromkeys(result))


@lru_cache(None)
def clients(leaves):
    if leaves == 1:
        return ("x", "a", "y")
    return tuple(
        app(f, u)
        for split in range(1, leaves)
        for f in clients(split)
        for u in clients(leaves - split)
    )


@lru_cache(None)
def client_terms(size, depth=0):
    atoms = ["x", "a", "y"]
    if depth:
        atoms.append("z")
    if size == 1:
        return tuple(atoms)
    result = []
    for left_size in range(1, size - 1):
        right_size = size - 1 - left_size
        for left in client_terms(left_size, depth):
            for right in client_terms(right_size, depth):
                result.append(app(left, right))
    for body in client_terms(size - 1, depth + 1):
        result.append(lam("z", body))
    return tuple(dict.fromkeys(result))


def descend(site, path):
    for child in path:
        site = site.children[child]
    return site


def analyze(term):
    root, size, producers, calls, triples = raw(term)
    labels = quotient(size, producers, triples)
    graph = measure(labels, producers, calls, triples)
    # M = λy. λa. (λx.client) W.  Site paths use lambda-body child 0 and
    # application function/argument children 0/1.
    operand = descend(root, (0, 0, 1))
    outer = descend(root, (0, 0, 0))
    first = operand
    second = descend(operand, (0,))
    frame_heads = (labels[first.label], labels[second.label])
    frame_inputs = (labels[first.binder], labels[second.binder])
    outer_head = labels[outer.label]
    operand_class = labels[operand.label]
    return graph, {
        "outer_head": outer_head,
        "operand": operand_class,
        "frame_heads": frame_heads,
        "frame_inputs": frame_inputs,
        "selected_frames": tuple(x in graph["selected"] for x in frame_inputs),
    }


def run(max_side=7, max_leaves=5, general_clients=False):
    rows = 0
    positives = 0
    selected = 0
    candidates = []
    selected_conflicts = Counter()
    selected_examples = []
    equal_head_examples = []
    equal_heads = 0
    for side_size in range(1, max_side + 1):
        for side in terms(side_size):
            # The fixed outer shape guarantees two unmatched frames and an
            # externally bound terminal y on the function/body spine.
            supplier = lam("p q", app(lam("z", "y"), side))
            for leaves in range(1, max_leaves + 1):
                client_list = (client_terms(leaves) if general_clients
                               else clients(leaves))
                for client in client_list:
                    term = literal(lam("y a", app(lam("x", client), supplier)))
                    rows += 1
                    try:
                        state = profile(term)
                    except ValueError:
                        continue
                    if state["source"] not in {"simple", "positive_recursive"}:
                        continue
                    positives += 1
                    graph, frames = analyze(term)
                    if frames["frame_heads"][0] == frames["frame_heads"][1]:
                        equal_heads += 1
                        if len(equal_head_examples) < 8:
                            equal_head_examples.append((side, leaves, client, graph["conflicts"], frames))
                    if frames["operand"] not in graph["selected"]:
                        continue
                    if not all(frames["selected_frames"]):
                        continue
                    selected += 1
                    selected_conflicts[len(graph["conflicts"])] += 1
                    if len(selected_examples) < 8:
                        selected_examples.append((side, leaves, client, graph["conflicts"], frames))
                    if len(graph["conflicts"]) <= 2:
                        candidates.append((side_size, side, leaves, client, graph, frames))
    print({"rows": rows, "source_positive": positives,
           "selected_two_frames": selected,
           "equal_frame_heads": equal_heads,
           "selected_conflict_histogram": dict(sorted(selected_conflicts.items())),
           "two_head_candidates": len(candidates)})
    print("equal-head examples:")
    for row in equal_head_examples:
        print(row)
    print("selected examples:")
    for row in selected_examples:
        print(row)
    for row in candidates[:20]:
        print(row)


if __name__ == "__main__":
    run()
