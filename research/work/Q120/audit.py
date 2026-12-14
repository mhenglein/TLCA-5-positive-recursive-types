"""Build the general Q120 proofs, run leanchecker and compare exact axiom sets."""
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2] / "formal"
BASE = "Problem5.Work.Q120"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    n: deps for deps, names in [
        (set(), """Residual.exactLists Residual.counts Named.codes Named.unfoldStream
                   NamesSource.freshening"""),
        ({"propext"}, """Pair.positive Parts.same Parts.appendLists Named.positive
                         NamesSource.alphaCode NamesSource.unfoldCode NamesSource.witnesses
                         NamesSource.noCapture"""),
        ({"propext", "Quot.sound"}, """Pair.noOmega Strict.strict Schemes.typable Residual.classify
                                       Check.solveTargets Arity.typable Flexible.covered
                                       Named.noAssignment Names.indexed"""),
        (STANDARD, """Pair.pair Residual.answer Negative.negativeSound Coverage.covered
                      Coverage.reduction Check.checkedSound Check.classification Parts.conclude
                      Kernel.classification Padding.minimum Padding.byRows Padding.bySweep
                      Padding.classification Hints.excludes Hints.solve Names.named Names.correspondence
                      NamesSource.assignment NamesSource.indexed NamesSource.transfer"""),
    ] for n in names.split()
}


def audit():
    os.environ["LEAN_NUM_THREADS"] = "1"
    names = sorted({BASE + n.split(".")[0] for n in EXPECTED})
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=FORMAL, text=True)
    if "version 4.33.1," not in version:
        raise ValueError(version)
    print(version, flush=True)
    subprocess.run(["lake", "build"] + names, cwd=FORMAL, check=True)
    for name in names:
        subprocess.run(["lake", "env", "leanchecker", name], cwd=FORMAL, check=True)
        print("Kernel PASS", name, flush=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", HERE / "controls.lean"],
                   cwd=FORMAL, check=True)
    src = "".join(f"import {m}\n" for m in names) + "".join(
        f"#check {BASE}{n}\n#print axioms {BASE}{n}\n" for n in EXPECTED)
    report = subprocess.check_output(["lake", "env", "lean", "--stdin"], cwd=FORMAL, input=src, text=True)
    print(report)
    for decl, expected in EXPECTED.items():
        label = f"'{BASE}{decl}' "
        line, = [s[len(label):] for s in report.splitlines() if s.startswith(label)]
        if line == "does not depend on any axioms":
            actual = set()
        else:
            match = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", line)
            if not match:
                raise ValueError(line)
            actual = set(match.group(1).split(", "))
        if actual != expected:
            raise ValueError((decl, actual, expected))
    print(f"PASS {len(names)} modules and {len(EXPECTED)} declarations")


if __name__ == "__main__":
    audit()
