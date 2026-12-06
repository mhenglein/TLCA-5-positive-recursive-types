"""Look for equal quotient classes at distinct lambda-result sites."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve()
WORK = HERE.parents[2]
sys.path.insert(0, str(WORK / "Q071"))
sys.path.insert(0, str(WORK / "Q022/callbacks"))
from check_graphs import lam, literal
from graph import measure, profile, quotient, raw
from search import terms


def lambda_labels(site, labels):
    out = []
    if site.binder is not None:
        out.append(labels[site.label])
    for child in site.children:
        out.extend(lambda_labels(child, labels))
    return out


def run(max_size=7):
    total = positive = 0
    equal = []
    for size in range(1, max_size + 1):
        for body in terms(size):
            term = literal(lam("p q y", body))
            total += 1
            try:
                state = profile(term)
            except ValueError:
                continue
            positive += 1
            root, count, producers, calls, triples = raw(term)
            labels = quotient(count, producers, triples)
            heads = lambda_labels(root, labels)
            if len(heads) != len(set(heads)):
                equal.append((size, body, heads, state["conflicts"]))
                if len(equal) >= 10:
                    break
        if len(equal) >= 10:
            break
    print({"total": total, "source_positive": positive,
           "equal_lambda_head_examples": len(equal)})
    for row in equal:
        print(row)


if __name__ == "__main__":
    run()
