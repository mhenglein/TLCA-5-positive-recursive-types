"""Count selected unmatched inputs by traversing each literal supplier occurrence."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, lam, literal, measure, quotient, raw
from signed_graph import classify, term_graph


def walk(term, occurrence, classes, graph):
    stack = []
    waiting = 0
    inputs = []
    while not isinstance(term, int):
        if term[0] == "app":
            waiting += 1
        else:
            if waiting:
                stack.insert(0, "matched")
                waiting -= 1
            else:
                inputs.append(classes[occurrence.binder] in graph["selected"])
                stack.insert(0, "frame")
        occurrence = occurrence.children[0]
        term = term[1]
    terminal = stack[term] if term < len(stack) else "external"
    return terminal, inputs, waiting


def run():
    i = lam("i", "i")
    v = lam("f g h", app("h", app("f", "g"), app("g", "f")))
    sides = ["a", app("p", i), app("r", v),
             lam("s", app("s", app("p", i), app("r", v)))]
    clients = [app("x", "a"), app("x", i, "a"), app("a", app("x", "y"), "x"),
               app("a", "x", "x"), app("x", app("x", i))]
    counts = Counter()
    for side, client, termvar in product(sides, clients, ["y", "p", "r"]):
        for termhead in [termvar, app(termvar, i)]:
            w = lam("p r", app(lam("z", termhead), side))
            body = app(lam("x", client), w)
            term = literal(lam("y a", body))
            _, _, body_raw = term[1][1]
            root, size, made, calls, edges = raw(term)
            labels = quotient(size, made, edges)
            graph = measure(labels, made, calls, edges)
            operand = root.children[0].children[0].children[1]
            kind, inputs, waiting = walk(body_raw, operand, labels, graph)
            assert len(inputs) == 2
            counts["raw"] += 1
            yes = classify(term_graph(term)[0])[0] != "negative_cycle"
            if not yes or labels[operand.label] not in graph["selected"]:
                continue
            q = sum(inputs)
            if len(graph["conflicts"]) <= 2:
                assert q <= 1
                counts[f"two_or_fewer_heads_{q}_selected"] += 1
                counts[kind] += 1
                counts["terminal_with_arguments"] += int(waiting > 0)
                counts["selected_second_position"] += int(inputs == [False, True])
            elif q == 2:
                counts["two_selected_above_bound"] += 1
    for key in ["two_or_fewer_heads_0_selected", "two_or_fewer_heads_1_selected",
                "two_selected_above_bound", "terminal_with_arguments", "external", "frame",
                "selected_second_position"]:
        assert counts[key], key
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    run()
