"""Replay a stored frontier on literal terms, optionally elaborating every explicit System F proof."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

from bottom_binders import type_with_bottom
from replay_target import as_tree, lean_checks
from replay_spines import lean_derivations
from signed_graph import omega_filter, term_graph
from sk_frontier import display, expand, replay_class


def verify(rows, formal=None):
    groups = {"system_f_certificate": [], "polymorphic_spine": [], "unresolved": []}
    seen = set()
    for row in rows:
        tree = as_tree(row["tree"])
        if tree in seen or display(tree) != row["display"]:
            raise ValueError("duplicate or incorrectly displayed literal tree")
        seen.add(tree)
        raw = expand(tree)
        nodes, _, lams, calls = term_graph(raw)
        if omega_filter(nodes, lams, calls) != "unresolved":
            raise ValueError("recorded survivor fails the literal graph check")
        marked = row["marked"]
        if (
            marked is not None
            and type_with_bottom(raw, [tuple(p) for p in marked]) is None
        ):
            raise ValueError("recorded System F binder certificate failed")
        method = replay_class(tree, marked)
        if method != row["method"]:
            raise ValueError("recorded target method disagrees with replay")
        groups[method].append(row)
    if formal is not None:
        subprocess.run(["lake", "build", "+Problem5.Work.Q004"], cwd=formal, check=True)
        with tempfile.TemporaryDirectory(prefix="tlca-sk-lean-") as work:
            for name, generate in [
                ("system_f_certificate", lean_checks),
                ("polymorphic_spine", lean_derivations),
            ]:
                cases = groups[name]
                # Each file uses its own namespace and a bounded elaboration workload.
                for start in range(0, len(cases), 20):
                    path = Path(work) / f"{name}{start}.lean"
                    path.write_text(
                        generate(cases[start : start + 20]), encoding="utf-8"
                    )
                    subprocess.run(
                        ["lake", "env", "lean", str(path)], cwd=formal, check=True
                    )
    return dict(Counter({name: len(cases) for name, cases in groups.items()}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument(
        "--lean",
        action="store_true",
        help="elaborate generated proofs of Omega.Typable on the literal trees",
    )
    args = parser.parse_args()
    rows = [json.loads(line) for line in args.witnesses.read_text().splitlines()]
    formal = Path(__file__).resolve().parents[3] / "formal" if args.lean else None
    print(json.dumps(verify(rows, formal), sort_keys=True))
