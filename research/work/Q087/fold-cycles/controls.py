"""Compare the guarded-cycle test to solving finite arrow equations after alias unification."""
from itertools import product


def guarded(rules):
    adjacent = [
        {x for x in args if x is not None}
        for _, *args in rules
    ]
    for i, rule in enumerate(rules):
        if rule[0] != "arrow":
            continue
        seen, pending = set(), list(adjacent[i])
        while pending:
            node = pending.pop()
            if node == i:
                return True
            if node not in seen:
                seen.add(node)
                pending.extend(adjacent[node] - seen)
    return False


class CyclicArrow(Exception):
    pass


def solve(rules):
    """First identify aliases. Then build a finite arrow tree for each class."""
    parent = list(range(len(rules)))

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    for i, (tag, *args) in enumerate(rules):
        if tag == "alias":
            parent[root(i)] = root(args[0])
    fixed = {}
    for i, rule in enumerate(rules):
        if rule[0] != "alias":
            assert root(i) not in fixed
            fixed[root(i)] = rule

    images, building = {}, set()

    def tree(i):
        if i is None:
            return "B"
        j = root(i)
        if j in building:
            raise CyclicArrow
        if j not in images:
            building.add(j)
            tag, *children = fixed.get(j, ("atom",))
            images[j] = "B" if tag == "atom" else ("arrow", *(tree(c) for c in children))
            building.remove(j)
        return images[j]

    try:
        for i in range(len(rules)):
            tree(i)
    except CyclicArrow:
        return False
    for i, (tag, *args) in enumerate(rules):
        if tag == "arrow":
            required = ("arrow", *(tree(j) for j in args))
        elif tag == "alias":
            required = tree(args[0])
        else:
            required = "B"
        assert tree(i) == required
    return True


def run():
    cases = rejected = 0
    for n in range(4):
        choices = [("atom",), *(("alias", j) for j in range(n)),
                   *(("arrow", a, b) for a, b in product([None, *range(n)], repeat=2))]
        for rules in product(choices, repeat=n):
            cycle = guarded(rules)
            assert solve(rules) != cycle, rules
            cases += 1
            rejected += cycle
    print(f"{cases} labeled tables through three nodes: {rejected} guarded cycles, {cases-rejected} finite assignments")


if __name__ == "__main__":
    run()
