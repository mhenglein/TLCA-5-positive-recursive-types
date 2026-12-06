"""Compare guarded reachability to finite shape equations with fixed store/empty leaves."""
from itertools import product


def guarded(rules):
    count = len(rules)
    reach = [[False] * count for _ in rules]
    for v, (_, *children) in enumerate(rules):
        for child in children:
            if child is not None:
                reach[v][child] = True
    for pivot in range(count):
        for v in range(count):
            if reach[v][pivot]:
                reach[v] = [a or b for a, b in zip(reach[v], reach[pivot])]
    return any(rule[0] == "arrow" and reach[v][v] for v, rule in enumerate(rules))


def solve(rules):
    """Intern complete finite trees, with different constants for the two leaves."""
    interned = {}
    values = [1 if rule[0] == "store" else 0 for rule in rules]

    def child(i):
        return 0 if i is None else values[i]

    def evaluate(rule):
        tag, *args = rule
        if tag == "arrow":
            tree = tuple(child(i) for i in args)
            return interned.setdefault(tree, 2 + len(interned))
        if tag == "alias":
            return child(args[0])
        return int(tag == "store")

    for _ in range(len(rules) + 1):
        next_values = [evaluate(r) for r in rules]
        if values == next_values:
            return values
        values = next_values
    return None


def main():
    assert solve([("alias", 1), ("alias", 2), ("store",)]) == [1, 1, 1]
    assert solve([("alias", 1), ("alias", 0), ("store",)]) == [0, 0, 1]
    assert solve([("arrow", 1, 2), ("empty",), ("store",)])[1:] == [0, 1]
    checked = excluded = 0
    for n in range(4):
        choices = [("store",), ("empty",), ("atom",), *(("alias", i) for i in range(n)),
                   *(("arrow", a, b) for a, b in product([None, *range(n)], repeat=2))]
        for rules in product(choices, repeat=n):
            cycle = guarded(rules)
            assert (solve(rules) is None) == cycle, rules
            checked += 1
            excluded += cycle
    print(f"{checked} labeled tables: {excluded} guarded, {checked-excluded} finite solutions")


if __name__ == "__main__":
    main()
