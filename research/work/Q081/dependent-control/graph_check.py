"""Check the principal graph for the dependent-argument Q081 control."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research/work/Q071"))

from graph import compare, quotient, raw  # noqa: E402
from dependencies import app, lam, literal  # noqa: E402


def subject():
    identity = lam("v", "v")
    supplier = lam("h", app("h", app(lam("z", "z"), app("h", identity))))
    return literal(lam("a", app(lam("x", app("x", "a")), supplier)))


def variants():
    identity = lam("v", "v")
    suppliers = {
        "dependent": lam("h", app("h", app(identity, app("h", identity)))),
        "erased_capture": lam("h", app("h", app(lam("z", identity), "h"))),
        "erased_dependent": lam(
            "h", app("h", app(lam("z", lam("w", "w")), app("h", identity)))
        ),
        "erased_dependent_identity": lam(
            "h", app("h", app(lam("z", identity), app("h", identity)))
        ),
        "h_then_p": lam(
            "h p", app("h", app(lam("z", app("h", "p")), "p"))
        ),
        "p_then_h": lam(
            "p h", app("h", app(lam("z", app("h", "p")), "p"))
        ),
    }
    return {
        name: literal(lam("a", app(lam("x", app("x", "a")), supplier)))
        for name, supplier in suppliers.items()
    }


def analyze(term):
    row = compare(term)
    root, size, producers, calls, triples = raw(term)
    relational_labels = quotient(size, producers, triples)
    # λa.(λx.x a) W: the operand W is the second child of the redex.
    operand = root.children[0].children[1]
    relational_operand = relational_labels[operand.label]
    full_operand = row["to_full"][relational_operand]
    return row, full_operand


def main():
    result = {}
    for name, term in {"dependent": subject(), **variants()}.items():
        row, full_operand = analyze(term)
        result[name] = {
            "source": row["source"],
            "full_classes": row["full"]["classes"],
            "full_conflicts": row["full"]["conflicts"],
            "full_producer_links": row["full"]["producer_links"],
            "relational_conflicts": row["relational"]["conflicts"],
            "relational_producer_links": row["relational"]["producer_links"],
            "supplier_full_class": full_operand,
            "supplier_selected": full_operand in row["full"]["selected"],
        }
    assert result["dependent"]["source"] == "simple"
    assert result["dependent"]["full_conflicts"] == [0, 1, 3, 5]
    assert result["dependent"]["relational_conflicts"] == [3, 4, 10]
    assert result["dependent"]["supplier_selected"]
    assert result["h_then_p"]["relational_conflicts"] == [3, 4]
    assert result["h_then_p"]["relational_producer_links"] == [(3, 4, 0)]
    assert result["p_then_h"]["relational_conflicts"] == [2, 3]
    assert result["p_then_h"]["relational_producer_links"] == [(3, 2, 1)]
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
