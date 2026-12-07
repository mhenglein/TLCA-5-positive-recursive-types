"""Regenerate the Q119 mixed-edit corpus from the checked Lean witness.

The start term is read from the checked 24-node
``Q110Identity.witness`` by Lean itself.  The closure then applies the two
pilot edits independently and repeatedly:

* delete either side of any application, and
* delete a lambda binder, replacing each use by every variable in scope.

The result is sorted by the same size/string key used by the original pilot,
so the JSON export is deterministic and can be compared byte-for-byte.
"""

from __future__ import annotations

import argparse
import itertools
import json
import subprocess
from functools import cache
from pathlib import Path


LEAN_PROGRAM = r'''import Problem5.Work.Q110Identity
open Problem5 Problem5.Work

private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\"lam\"," ++ serial b ++ "]"
  | .app f u => "[\"app\"," ++ serial f ++ "," ++ serial u ++ "]"

#eval IO.println (serial Q110Identity.witness)
'''


def immutable(term):
    """Convert parser lists/tuples into hashable tuple syntax."""
    if isinstance(term, int):
        return term
    return (term[0], *(immutable(child) for child in term[1:]))


def lean_witness(root: Path):
    """Ask Lean for the exact raw syntax of the committed witness."""
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=LEAN_PROGRAM,
        text=True,
        cwd=root / "formal",
        capture_output=True,
        check=True,
    )
    lines = [line.strip() for line in result.stdout.splitlines() if line.strip()]
    if not lines:
        raise RuntimeError("Lean produced no serialized witness")
    try:
        term = immutable(json.loads(lines[-1]))
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"Lean did not serialize a raw term: {lines[-1]!r}") from exc
    if term[0] != "lam":
        raise ValueError("Q110Identity.witness is not a closed lambda term")
    return term


@cache
def rebind(term, depth, target):
    """Remove one binder at ``target`` and enumerate safe replacements."""
    if isinstance(term, int):
        if term == target:
            return tuple(range(depth + target))
        return (term - int(term > target),)
    if term[0] == "lam":
        return tuple(
            ("lam", body)
            for body in rebind(term[1], depth, target + 1)
        )
    _, function, argument = term
    return tuple(
        ("app", function_body, argument_body)
        for function_body, argument_body in itertools.product(
            rebind(function, depth, target),
            rebind(argument, depth, target),
        )
    )


@cache
def binder_deletions(term, depth):
    """Enumerate one deletion at every lambda below ``term``."""
    if isinstance(term, int):
        return ()
    if term[0] == "lam":
        body = term[1]
        return rebind(body, depth, 0) + tuple(
            ("lam", candidate)
            for candidate in binder_deletions(body, depth + 1)
        )
    _, function, argument = term
    return tuple(
        ("app", candidate, argument)
        for candidate in binder_deletions(function, depth)
    ) + tuple(
        ("app", function, candidate)
        for candidate in binder_deletions(argument, depth)
    )


@cache
def application_deletions(term):
    """Enumerate one deletion of either child at every application."""
    if isinstance(term, int):
        return ()
    if term[0] == "lam":
        return tuple(("lam", candidate) for candidate in application_deletions(term[1]))
    _, function, argument = term
    return (
        (function, argument)
        + tuple(("app", candidate, argument) for candidate in application_deletions(function))
        + tuple(("app", function, candidate) for candidate in application_deletions(argument))
    )


@cache
def nodes(term):
    return 1 if isinstance(term, int) else 1 + sum(nodes(child) for child in term[1:])


def closure(start, limit=60000):
    """Compute the complete mixed-edit closure, with a safety bound."""
    seen = {start}
    pending = [start]
    while pending:
        term = pending.pop()
        fresh = (
            set(application_deletions(term))
            | set(binder_deletions(term, 0))
        ) - seen
        pending.extend(fresh)
        seen.update(fresh)
        if len(seen) > limit:
            raise RuntimeError(f"mixed-edit closure exceeded {limit} terms")
    return seen


def export(root: Path, minimum: int, maximum: int):
    start = lean_witness(root)
    if nodes(start) != 24:
        raise ValueError(f"unexpected Q110Identity witness size: {nodes(start)}")
    terms = closure(start)
    selected = sorted(
        (term for term in terms if minimum <= nodes(term) < maximum),
        key=lambda term: (nodes(term), str(term)),
    )
    return start, terms, selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[4])
    parser.add_argument("--output", type=Path, default=Path("/tmp/q112-combined-large.json"))
    parser.add_argument("--minimum", type=int, default=15)
    parser.add_argument("--maximum", type=int, default=24)
    args = parser.parse_args()
    root = args.root.resolve()
    start, terms, selected = export(root, args.minimum, args.maximum)
    args.output.write_text(json.dumps(selected))
    print(f"witness_nodes {nodes(start)}")
    print(f"closure_terms {len(terms)}")
    print(f"selected_terms {len(selected)}")
    print(f"output {args.output}")


if __name__ == "__main__":
    main()
