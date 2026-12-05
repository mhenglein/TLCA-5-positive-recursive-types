"""Kernel-check the erasures of the size-17 census operands supplied on stdin."""
import json
from pathlib import Path
import subprocess
import sys


def erase(term, depth):
    """Remove applied marker occurrences; adjust the other term indices."""
    if isinstance(term, int):
        if term == depth:
            raise ValueError("bare marker")
        return term if term < depth else term - 1
    if term[0] == "lam":
        return ["lam", erase(term[1], depth + 1)]
    if term[0] != "app":
        raise ValueError(term)
    _, function, argument = term
    if function == depth:
        return erase(argument, depth)
    return ["app", erase(function, depth), erase(argument, depth)]


def lean(term):
    if isinstance(term, int):
        return f"(.var {term})"
    return "(" + "." + term[0] + " " + " ".join(map(lean, term[1:])) + ")"


def main():
    size17, = [row for row in map(json.loads, sys.stdin) if row["size"] == 17]
    rows = size17["remaining"]
    assert len(rows) == 35
    checks = ["import Problem5.Work.Q036MarkerRemoval", "open Problem5 Work.Q036MarkerRemoval"]
    for i, operand in enumerate(rows, 1):
        assert operand[0] == "lam"
        body = operand[1]
        m, t = lean(erase(body, 0)), lean(body)
        checks.append(f"-- S17-{i:02d}")
        checks.append(f"example : Fresh {m} {t} := eraseCertificate.mp rfl")
    formal = Path(__file__).resolve().parents[3] / "formal"
    subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(checks) + "\n",
                   text=True, cwd=formal, check=True)
    print(f"Lean verified the fresh-variable marking of all {len(rows)} size-17 bodies.")


if __name__ == "__main__":
    main()
