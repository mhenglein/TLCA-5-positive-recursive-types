"""Bounded inverse-beta search around the published 22K subject.

This is a falsification control, not a quantified theorem.  Terms are
de Bruijn syntax, so an expansion is checked by the actual capture-avoiding
substitution used by the source graph.  A generated term is retained only
when contracting the new redex reconstructs its input site exactly.
Selected factors may occur at different local lambda depths; their
depth-dependent shifts are normalized before an alias is accepted.
"""

from collections import Counter, defaultdict
from itertools import combinations
import sys
from pathlib import Path

HERE = Path(__file__).resolve()
WORK = HERE.parents[2]
sys.path.insert(0, str(WORK / "Q071"))

from graph import measure, profile, quotient, raw  # noqa: E402


def app(*terms):
    result = terms[0]
    for term in terms[1:]:
        result = ("app", result, term)
    return result


TWO = ("lam", ("lam", ("app", 1, ("app", 1, 0))))
K = ("lam", ("lam", 1))
TWOTWOK = app(TWO, TWO, K)


def children(term):
    if isinstance(term, int):
        return ()
    if term[0] == "lam":
        return ((0, term[1]),)
    return ((0, term[1]), (1, term[2]))


def paths(term, path=(), lambda_depth=0):
    yield path, term, lambda_depth
    for index, child in children(term):
        next_depth = lambda_depth + (term[0] == "lam")
        yield from paths(child, path + (index,), next_depth)


def get(term, path):
    for index in path:
        term = term[1] if term[0] == "lam" else term[index + 1]
    return term


def replace(term, path, replacement):
    if not path:
        return replacement
    if term[0] == "lam":
        return ("lam", replace(term[1], path[1:], replacement))
    if path[0] == 0:
        return ("app", replace(term[1], path[1:], replacement), term[2])
    return ("app", term[1], replace(term[2], path[1:], replacement))


def replace_many(term, replacements, path=()):
    if path in replacements:
        return replacements[path]
    if isinstance(term, int):
        return term
    if term[0] == "lam":
        return ("lam", replace_many(term[1], replacements, path + (0,)))
    return (
        "app",
        replace_many(term[1], replacements, path + (0,)),
        replace_many(term[2], replacements, path + (1,)),
    )


def shift(term, amount=1, cutoff=0):
    if isinstance(term, int):
        return term + amount if term >= cutoff else term
    if term[0] == "lam":
        return ("lam", shift(term[1], amount, cutoff + 1))
    return ("app", shift(term[1], amount, cutoff), shift(term[2], amount, cutoff))


def unshift(term, amount, cutoff=0):
    """Move a term out of ``amount`` enclosing binders."""
    if isinstance(term, int):
        threshold = cutoff + amount
        return term - amount if term >= threshold else term
    if term[0] == "lam":
        return ("lam", unshift(term[1], amount, cutoff + 1))
    return ("app", unshift(term[1], amount, cutoff), unshift(term[2], amount, cutoff))


def substitute_zero(term, argument, depth=0):
    """Capture-avoiding substitution for the nearest variable."""
    if isinstance(term, int):
        if term == depth:
            return shift(argument, depth)
        return term - 1 if term > depth else term
    if term[0] == "lam":
        return ("lam", substitute_zero(term[1], argument, depth + 1))
    return (
        "app",
        substitute_zero(term[1], argument, depth),
        substitute_zero(term[2], argument, depth),
    )


def free_indices(term, depth=0):
    """Free indices relative to the root of ``term``."""
    if isinstance(term, int):
        return {term - depth} if term >= depth else set()
    if term[0] == "lam":
        return free_indices(term[1], depth + 1)
    return free_indices(term[1], depth) | free_indices(term[2], depth)


def argument_is_safe(argument, lambda_depth):
    # An index below this depth would refer to a lambda inside the site and
    # would become free when the argument moves to the redex boundary.
    return all(index >= lambda_depth for index in free_indices(argument))


def antichain(paths_to_check):
    return all(
        not (left != right and len(left) <= len(right) and right[: len(left)] == left)
        for left in paths_to_check
        for right in paths_to_check
    )


def lambda_depth_at(term, path):
    depth = 0
    for index in path:
        if term[0] == "lam":
            depth += 1
            term = term[1]
        else:
            term = term[index + 1]
    return depth


def expand_at(term, site_path, factor_paths):
    site = get(term, site_path)
    raw_argument = get(site, factor_paths[0])
    depth = lambda_depth_at(site, factor_paths[0])
    assert argument_is_safe(raw_argument, depth)
    argument = unshift(raw_argument, depth)

    # The selected copies need not sit at the same lambda depth.  A copy of
    # an argument below d lambdas appears as shift(argument, d) after
    # substitution.  Requiring equal depths would therefore miss aliases
    # between a bare value and a value under a lambda.  Normalize each raw
    # factor back to the redex boundary before replacing it by its bound
    # variable.  This is also the exact condition checked by the assertion
    # below, so the generator cannot silently admit an invalid expansion.
    for path in factor_paths[1:]:
        path_depth = lambda_depth_at(site, path)
        path_argument = get(site, path)
        assert argument_is_safe(path_argument, path_depth)
        assert unshift(path_argument, path_depth) == argument

    # At each selected factor the fresh binder's index is the local depth.
    body = replace_many(shift(site), {
        path: lambda_depth_at(site, path) for path in factor_paths
    })
    assert substitute_zero(body, argument) == site
    expanded = ("app", ("lam", body), argument)
    return replace(term, site_path, expanded)


def source_row(term):
    try:
        source = profile(term)
        root, size, producers, calls, triples = raw(term)
        labels = quotient(size, producers, triples)
        graph = measure(labels, producers, calls, triples)
        return source["source"], len(graph["conflicts"])
    except ValueError as error:
        if "odd walk" in str(error):
            return "negative_cycle", None
        return "invalid", None
    except (AssertionError, IndexError, KeyError):
        return "invalid", None


def expansions(term):
    """Enumerate one inverse-beta expansion at every safe subterm factor."""
    for site_path, site, _ in paths(term):
        groups = defaultdict(list)
        for factor_path, argument, depth in paths(site):
            if not argument_is_safe(argument, depth):
                continue
            # Factors at different local depths can be copies of one
            # argument.  Compare them at the redex boundary, after undoing
            # the depth-dependent shift introduced by substitution.
            groups[repr(unshift(argument, depth))].append(factor_path)
        for factor_paths in groups.values():
            if not antichain(factor_paths):
                continue
            for count in range(1, min(4, len(factor_paths)) + 1):
                for choice in combinations(factor_paths, count):
                    yield site_path, choice, expand_at(term, site_path, list(choice))


def main():
    base = source_row(TWOTWOK)
    one = list(expansions(TWOTWOK))
    one_counts = Counter(source_row(term) for _, _, term in one)

    # Continue only from positive rows.  Negative aliases are recorded at the
    # depth where they occur but are not useful parents for a positive witness.
    frontier = [TWOTWOK]
    seen = {repr(TWOTWOK)}
    bounded = {}
    for depth in range(1, 4):
        next_frontier = []
        rows = Counter()
        three = 0
        for term in frontier:
            for _, _, expanded in expansions(term):
                key = repr(expanded)
                if key in seen:
                    continue
                seen.add(key)
                row = source_row(expanded)
                rows[row] += 1
                if row[0] in {"simple", "positive_recursive"}:
                    next_frontier.append(expanded)
                    if row[1] == 3:
                        three += 1
        bounded[depth] = {
            "generated_unique": sum(rows.values()),
            "rows": dict(sorted(rows.items(), key=str)),
            "positive_frontier": len(next_frontier),
            "three_conflict_positive": three,
        }
        frontier = next_frontier

    # Keep the one-step breakdown separate because it includes duplicate
    # generation paths, which is useful when auditing the enumerator itself.
    one_three = sum(
        n for (source, conflicts), n in one_counts.items()
        if source in {"simple", "positive_recursive"} and conflicts == 3
    )

    print({
        "base": {"source": base[0], "conflicts": base[1]},
        "one_step": {
            "generated": len(one),
            "rows": dict(sorted(one_counts.items(), key=str)),
            "three_conflict_positive": one_three,
        },
        "bounded_positive_frontiers": bounded,
    })


if __name__ == "__main__":
    main()
