#!/usr/bin/env python3
"""Exhaustive small-observer search for TLCA Problem 5, Q033.

The main generator is the beta-normal neutral/normal grammar with memoized
size tables.  ``reference_normal_terms`` is deliberately separate and
non-memoized; it is used only at a smaller cutoff as an independent count
and set check.  Terms use de Bruijn indices and are represented by integers,
``("lam", body)`` and ``("app", function, argument)``.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path
from typing import Union


Q004 = Path(__file__).resolve().parents[1] / "Q004"
sys.path.insert(0, str(Q004))
from signed_graph import classify, omega_filter, term_graph  # noqa: E402


Term = Union[int, tuple]


def term_key(term: Term) -> str:
    return repr(term)


@lru_cache(maxsize=None)
def neutral_terms(depth: int, size: int) -> tuple[Term, ...]:
    """All neutral scoped terms at ``depth`` and exact raw ``size``."""

    if size < 1:
        return ()
    result: set[Term] = set()
    if size == 1:
        result.update(range(depth))
    for function_size in range(1, size - 1):
        argument_size = size - 1 - function_size
        if argument_size < 1:
            continue
        for function in neutral_terms(depth, function_size):
            for argument in normal_terms(depth, argument_size):
                result.add(("app", function, argument))
    return tuple(sorted(result, key=term_key))


@lru_cache(maxsize=None)
def normal_terms(depth: int, size: int) -> tuple[Term, ...]:
    """All beta-normal scoped terms at ``depth`` and exact raw ``size``."""

    if size < 1:
        return ()
    result = set(neutral_terms(depth, size))
    if size >= 2:
        result.update(("lam", body) for body in normal_terms(depth + 1, size - 1))
    return tuple(sorted(result, key=term_key))


def reference_neutral_terms(depth: int, size: int) -> list[Term]:
    """A separate, intentionally direct implementation of neutral grammar."""

    if size < 1:
        return []
    result: list[Term] = list(range(depth)) if size == 1 else []
    for function_size in range(1, size - 1):
        argument_size = size - 1 - function_size
        for function in reference_neutral_terms(depth, function_size):
            for argument in reference_normal_terms(depth, argument_size):
                result.append(("app", function, argument))
    return result


def reference_normal_terms(depth: int, size: int) -> list[Term]:
    """Independent non-memoized reference generator for small sizes."""

    if size < 1:
        return []
    result = reference_neutral_terms(depth, size)
    if size >= 2:
        result.extend(
            ("lam", body) for body in reference_normal_terms(depth + 1, size - 1)
        )
    # The grammar branches are disjoint, but retain this guard as a check on
    # the reference implementation itself.
    return list(dict.fromkeys(result))


def scoped(term: Term, depth: int) -> bool:
    if isinstance(term, int):
        return 0 <= term < depth
    if len(term) == 2 and term[0] == "lam":
        return scoped(term[1], depth + 1)
    if len(term) == 3 and term[0] == "app":
        return scoped(term[1], depth) and scoped(term[2], depth)
    return False


def neutral_predicate(term: Term, depth: int) -> bool:
    if isinstance(term, int):
        return 0 <= term < depth
    if len(term) == 3 and term[0] == "app":
        return neutral_predicate(term[1], depth) and normal_predicate(term[2], depth)
    return False


def normal_predicate(term: Term, depth: int) -> bool:
    if neutral_predicate(term, depth):
        return True
    return len(term) == 2 and term[0] == "lam" and normal_predicate(term[1], depth + 1)


def outer_occurrences(term: Term, target_index: int = 0) -> int:
    """Count occurrences of the outer binder through nested lambdas."""

    if isinstance(term, int):
        return int(term == target_index)
    if len(term) == 2 and term[0] == "lam":
        return outer_occurrences(term[1], target_index + 1)
    if len(term) == 3 and term[0] == "app":
        return outer_occurrences(term[1], target_index) + outer_occurrences(
            term[2], target_index
        )
    raise ValueError(f"malformed term: {term!r}")


def json_term(term: Term):
    if isinstance(term, int):
        return term
    return [term[0], *(json_term(child) for child in term[1:])]


def observer() -> Term:
    # L = lambda k. k I, with I = lambda x. x.
    identity = ("lam", 0)
    return ("lam", ("app", 0, identity))


def apply(function: Term, argument: Term) -> Term:
    return ("app", function, argument)


def decision(source_status: str, role_status: str) -> str:
    if source_status == "simple":
        return "Fomega-typable:simple"
    if source_status == "negative_cycle":
        return "Fomega-ruled-out:negative-cycle"
    if role_status in {"unfold_only", "fold_only", "indexed_mixed"}:
        return f"Fomega-typable:Q004-{role_status}"
    return "UNKNOWN:unresolved-roles"


def graph_record(term: Term) -> dict:
    nodes, root, lambdas, calls = term_graph(term)
    source_status, odd_walk = classify(nodes)
    role_status = omega_filter(nodes, lambdas, calls)
    return {
        "source_status": source_status,
        "odd_walk": odd_walk,
        "omega_filter": role_status,
        "decision": decision(source_status, role_status),
        "root": root,
        "nodes": [None if edge is None else list(edge) for edge in nodes],
        "lambda_roles": sorted(lambdas),
        "call_roles": sorted(calls),
    }


def enumerate_search(max_v_size: int, reference_max_v_size: int) -> dict:
    l_term = observer()
    sizes: dict[str, dict] = {}
    candidate_records: list[dict] = []
    status_counts: Counter[str] = Counter()

    for v_size in range(2, max_v_size + 1):
        body_size = v_size - 1
        all_bodies = list(normal_terms(1, body_size))
        assert all(scoped(body, 1) and normal_predicate(body, 1) for body in all_bodies)
        one_occurrence = [body for body in all_bodies if outer_occurrences(body) == 1]
        candidates: list[Term] = []
        for body in one_occurrence:
            value = ("lam", body)
            v_graph = graph_record(value)
            if v_graph["source_status"] == "simple":
                candidates.append(value)

        per_size = {
            "all_scoped_normal_V": len(all_bodies),
            "one_outer_occurrence_V": len(one_occurrence),
            "one_occurrence_simply_typable_V": len(candidates),
            "LV_statuses": Counter(),
            "LV_decisions": Counter(),
        }
        for value in candidates:
            lv = apply(l_term, value)
            record = graph_record(lv)
            per_size["LV_statuses"][record["omega_filter"]] += 1
            per_size["LV_decisions"][record["decision"]] += 1
            status_counts[record["omega_filter"]] += 1
            candidate_records.append(
                {
                    "V_size": v_size,
                    "V": json_term(value),
                    "LV": json_term(lv),
                    "LV_graph": record,
                }
            )
        sizes[str(v_size)] = per_size

    # JSON does not have a Counter type.  Convert only at the end so the
    # in-memory increment sites stay explicit and easy to audit.
    for per_size in sizes.values():
        per_size["LV_statuses"] = dict(sorted(per_size["LV_statuses"].items()))
        per_size["LV_decisions"] = dict(sorted(per_size["LV_decisions"].items()))

    reference_checks: list[dict] = []
    for v_size in range(2, reference_max_v_size + 1):
        body_size = v_size - 1
        main = set(normal_terms(1, body_size))
        reference = set(reference_normal_terms(1, body_size))
        main_one = {
            body for body in main if outer_occurrences(body) == 1
        }
        reference_one = {
            body for body in reference if outer_occurrences(body) == 1
        }
        main_simple = {
            ("lam", body)
            for body in main_one
            if graph_record(("lam", body))["source_status"] == "simple"
        }
        reference_simple = {
            ("lam", body)
            for body in reference_one
            if graph_record(("lam", body))["source_status"] == "simple"
        }
        reference_checks.append(
            {
                "V_size": v_size,
                "main_all": len(main),
                "reference_all": len(reference),
                "all_equal": main == reference,
                "main_one_occurrence": len(main_one),
                "reference_one_occurrence": len(reference_one),
                "one_occurrence_equal": main_one == reference_one,
                "main_simple": len(main_simple),
                "reference_simple": len(reference_simple),
                "simple_equal": main_simple == reference_simple,
            }
        )

    return {
        "definition": {
            "observer": json_term(l_term),
            "raw_node_size": "one per variable, lambda, and application",
            "V_size_includes_outer_lambda": True,
            "normal_grammar": "neutral variable/application; normal neutral/lambda",
            "candidate_scope": "V=lambda z.body; body generated at de Bruijn depth 1",
            "occurrence_condition": "outer binder index 0, shifted through nested lambdas, exactly once",
            "simple_typing_filter": "Q004 signed graph status simple",
        },
        "bounds": {
            "max_V_size": max_v_size,
            "reference_max_V_size": reference_max_v_size,
        },
        "counts": sizes,
        "aggregate_LV_omega_filters": dict(sorted(status_counts.items())),
        "reference_checks": reference_checks,
        "candidates": candidate_records,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-v-size", type=int, default=9)
    parser.add_argument("--reference-max-v-size", type=int, default=7)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    if args.reference_max_v_size > args.max_v_size:
        parser.error("reference cutoff must not exceed main cutoff")
    result = enumerate_search(args.max_v_size, args.reference_max_v_size)
    rendered = json.dumps(result, indent=2, sort_keys=True)
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)


if __name__ == "__main__":
    main()
