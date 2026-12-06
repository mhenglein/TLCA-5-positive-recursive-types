"""Replay a positive collision with more than two conflict classes.

This is a control only.  It prevents the invalid shortcut that all distinct
unmatched frames must have distinct quotient classes.  The term is the
smallest collision found in the current targeted search; it has three nested
unmatched frames with one shared class, while its literal principal graph has
four conflicts.  A Lean certificate is still required for any two-head claim.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve()
WORK = HERE.parents[2]
sys.path.insert(0, str(WORK / "Q071"))
sys.path.insert(0, str(WORK / "Q022/callbacks"))

from graph import measure, profile, quotient, raw  # noqa: E402


# This is the exact de Bruijn term emitted by the targeted random search.  It
# is the literal form of λy a. (F W), where W has three nested unmatched
# frames.  Keeping the raw tuple makes the replay independent of a parser.
SUBJECT = (
    "lam",
    (
        "lam",
        (
            "app",
            (
                "lam",
                (
                    "app",
                    (
                        "app",
                        (
                            "lam",
                            (
                                "app",
                                (
                                    "app",
                                    2,
                                    1,
                                ),
                                ("app", 1, 0),
                            ),
                        ),
                        (
                            "lam",
                            (
                                "app",
                                (
                                    "app",
                                    (
                                        "app",
                                        2,
                                        ("app", 0, 2),
                                    ),
                                    1,
                                ),
                                0,
                            ),
                        ),
                    ),
                    ("lam", ("app", 1, 2)),
                ),
            ),
            (
                "lam",
                (
                    "lam",
                    (
                        "lam",
                        (
                            "app",
                            4,
                            (
                                "app",
                                (
                                    "app",
                                    ("app", 3, 4),
                                    ("lam", 5),
                                ),
                                ("app", 4, 3),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ),
)


def walk(site, labels, graph, path=(), frames=None):
    if frames is None:
        frames = []
    if site.binder is not None:
        frames.append((path, labels[site.label], labels[site.binder]))
    for index, child in enumerate(site.children):
        walk(child, labels, graph, path + (index,), frames)
    return frames


def main():
    state = profile(SUBJECT)
    root, size, producers, calls, triples = raw(SUBJECT)
    labels = quotient(size, producers, triples)
    graph = measure(labels, producers, calls, triples)
    # The right child of the outer application is W.  Its first three
    # function/body-spine lambdas are the colliding unmatched frames.
    operand = root.children[0].children[0].children[1]
    frames = []
    site = operand
    pending = 0
    while True:
        if site.binder is not None:
            if pending == 0:
                frames.append((labels[site.label], labels[site.binder], labels[site.children[0].label]))
            pending = max(0, pending - 1)
            site = site.children[0]
        elif site.children:
            site = site.children[0]
            pending += 1
        else:
            break
    assert state["source"] == "positive_recursive"
    assert labels[operand.label] in graph["selected"]
    assert len(frames) >= 3
    assert frames[0][0] == frames[1][0] == frames[2][0]
    assert frames[0][2] == frames[1][0] and frames[1][2] == frames[2][0]
    assert all(inp in graph["selected"] for _, inp, _ in frames[:3])
    assert len(graph["conflicts"]) == 4
    print({
        "source": state["source"],
        "selected_operand": labels[operand.label],
        "frames": frames[:3],
        "conflicts": graph["conflicts"],
        "links": graph["links"],
    })


if __name__ == "__main__":
    main()
