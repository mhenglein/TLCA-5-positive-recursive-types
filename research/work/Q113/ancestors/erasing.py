from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research/work/Q110/compact"))
from beta_predecessors import contract, nodes, outside, replace, subterms

HOLE = ('hole',)
I = ('lam', 0)


@cache
def has_hole(t):
    return t == HOLE or (not isinstance(t, int) and any(has_hole(c) for c in t[1:]))


@cache
def lift(t, n):
    return t if n == 0 else replace(lift(t, n-1), {}, shift=True)


def matches(pattern, t):
    if pattern == HOLE:
        return True
    if isinstance(pattern, int) or isinstance(t, int):
        return pattern == t
    return pattern[0] == t[0] and all(matches(p, v) for p, v in zip(pattern[1:], t[1:]))


def cheapest_body(pattern, arg, crossed=0):
    """Invert substitution while keeping the smallest possible raw body."""
    if matches(pattern, lift(arg, crossed)):
        return crossed
    if isinstance(pattern, int):
        return pattern + (pattern >= crossed)
    return (pattern[0], *(cheapest_body(c, arg, crossed + (pattern[0] == 'lam'))
                          for c in pattern[1:]))


def fill_hole(t, depth=0):
    if t == HOLE:
        return 0 if depth else I
    if isinstance(t, int):
        return t
    return (t[0], *(fill_hole(x, depth + (t[0] == 'lam')) for x in t[1:]))


def contract_at(t, path):
    here = t
    for i in path:
        here = here[i]
    assert here[0] == 'app' and here[1][0] == 'lam'
    return replace(t, {path: contract(here[1][1], here[2])})


def erase_patterns(target):
    for path, region, depth in subterms(target):
        body = replace(region, {}, shift=True)
        yield path, replace(target, {path: ('app', ('lam', body), HOLE)})


def erasing_predecessor(target, cap):
    """Find a closed source of size at most cap for a two-step path ending in erasure."""
    assert cap < nodes(target)
    # A shrinking inverse must share at least one copy in the visible part.
    # A first redex contained in the missing argument cannot shrink the target.
    for erased, pat in erase_patterns(target):
        for at, region, _ in subterms(pat):
            if region == HOLE:
                continue
            arguments = set()
            for _, child, crossed in subterms(region):
                if has_hole(child) or nodes(child) < 2:
                    continue
                try:
                    arguments.add(outside(child, crossed))
                except ValueError:
                    pass
            for arg in arguments:
                body = cheapest_body(region, arg)
                source = fill_hole(replace(pat, {at: ('app', ('lam', body), arg)}))
                if nodes(source) <= cap:
                    middle = contract_at(source, at)
                    assert matches(pat, middle)
                    assert contract_at(middle, erased) == target
                    return source
    return None
