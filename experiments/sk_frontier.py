"""Reproduce the closed-S/K search controls and the saved mixed-tree certificates."""

import argparse
from collections import Counter
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "research" / "work" / "Q004"
sys.path.insert(0, str(WORK))

from sk_frontier import scan
from verify_frontier import verify


def independent_counts(expected):
    with tempfile.TemporaryDirectory(prefix="tlca-graph-check-") as work:
        binary = Path(work) / "check"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O2",
                "-Wall",
                "-Wextra",
                "-pedantic",
                str(ROOT / "experiments/sk_graph_crosscheck.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        raw = subprocess.check_output([str(binary), str(len(expected))], text=True)
    actual = [list(map(int, line.split())) for line in raw.splitlines()]
    required = []
    for row in expected:
        counts = row["counts"]
        classes = [
            counts.get(k, 0)
            for k in (
                "simple",
                "negative_cycle",
                "unfold_only",
                "fold_only",
                "indexed_mixed",
            )
        ]
        rest = sum(
            counts.get(k, 0)
            for k in ("system_f_certificate", "polymorphic_spine", "unresolved")
        )
        required.append([row["leaves"], *classes, rest])
    if actual != required:
        raise ValueError("independent literal graph census disagrees")


def manual_proofs(cases, lean):
    manual = json.loads((ROOT / "results/sk-direct-proofs.json").read_text())
    unresolved = {
        row["display"]: row["tree"] for row in cases if row["method"] == "unresolved"
    }
    audited = {
        item["name"]
        for item in json.loads((ROOT / "formal/audit.json").read_text())["declarations"]
    }
    for proof in manual:
        if proof["theorem"] not in audited:
            raise ValueError("a direct proof is missing from the formal audit")
        if unresolved.pop(proof["display"], None) != proof["tree"]:
            raise ValueError("a direct proof does not match an open search record")
    if unresolved:
        raise ValueError(f"no direct proof for {list(unresolved)}")
    if lean:

        def term(t):
            if t == "S":
                return "Problem5.Work.Q005Domains.sComb"
            if t == "K":
                return "Problem5.Term.kestrel"
            return f"(.app {term(t[0])} {term(t[1])})"

        lines = ["import Problem5", "open Problem5"]
        for proof in manual:
            lines.append(
                f"example : Omega.Typable {term(proof['tree'])} := ⟨[], [], _, by simp, {proof['theorem']}⟩"
            )
        subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input="\n".join(lines) + "\n",
            text=True,
            cwd=ROOT / "formal",
            check=True,
        )
    return len(manual), list(unresolved)


def run(full=False, lean=False, independent=False):
    expected = json.loads((ROOT / "results/sk-frontier.json").read_text())
    cases = [
        json.loads(line)
        for line in (ROOT / "results/sk-witnesses.jsonl").read_text().splitlines()
    ]
    subprocess.run(
        [
            sys.executable,
            "-m",
            "unittest",
            "discover",
            "-s",
            str(WORK),
            "-p",
            "test_signed_graph.py",
        ],
        check=True,
        cwd=ROOT,
    )
    counts_by_size = Counter()
    for case in cases:
        label = case["display"]
        n = label.count("S") + label.count("K")
        counts_by_size[n, case["method"]] += 1
    if [r["leaves"] for r in expected] != list(range(1, len(expected) + 1)):
        raise ValueError("leaf bounds are not contiguous")
    for row in expected:
        n = row["leaves"]
        if (
            row["total"] != 2**n * comb(2 * n - 2, n - 1) // n
            or sum(row["counts"].values()) != row["total"]
        ):
            raise ValueError(f"labelled binary-tree count failed at size {n}")
        for method in ("system_f_certificate", "polymorphic_spine", "unresolved"):
            if counts_by_size[n, method] != row["counts"].get(method, 0):
                raise ValueError(f"witness count failed for {method} at size {n}")
        if full or n <= 6:
            result = scan(n, literal=(n <= 6))
            if result != row:
                raise ValueError(f"full enumeration disagrees at size {n}")
    if independent:
        independent_counts(expected)
    verified = verify(cases, ROOT / "formal" if lean else None)
    manual, remaining = manual_proofs(cases, lean)
    return {
        "status": "PASS",
        "summary": "Every replayed fixture and certificate matched its saved classification.",
        "exhaustive_in_this_run": len(expected) if full else 6,
        "stored_maximum_leaves": len(expected),
        "stored_trees": sum(row["total"] for row in expected),
        "survivor_replay": verified,
        "direct_proofs": manual,
        "remaining": remaining,
        "independent_census": independent,
        "generated_lean_proofs_checked": lean,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full",
        action="store_true",
        help="regenerate every saved leaf count, including the largest",
    )
    parser.add_argument(
        "--lean",
        action="store_true",
        help="elaborate each explicit System F proof with the pinned Lean toolchain",
    )
    parser.add_argument(
        "--independent",
        action="store_true",
        help="compile the separate literal C++ graph enumerator and compare all counts",
    )
    args = parser.parse_args()
    print(json.dumps(run(args.full, args.lean, args.independent), sort_keys=True))
