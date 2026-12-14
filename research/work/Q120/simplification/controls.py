"""Check real declarations, negative instances and malformed data outside the timed run."""
from pathlib import Path
import re
import subprocess
import sys

from bench import BASE, Bench, HERE
from stream import helpers


def test(out):
    ctx = Bench(out)
    helpers(ctx)
    ctx.module("Q120Controls", (HERE / "Q120Controls.lean").read_text())
    header = f"import {BASE}Q120Controls\nopen Problem5 Problem5.Work Q120Stream\n"

    def lean(source):
        return subprocess.run([ctx.lean, "-DwarningAsError=true", "--stdin"], cwd=ctx.out,
                              env=ctx.env, input=header + source, text=True, timeout=120,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    for name in ["Q120Stream.sound", "Q120Stream.fast"]:
        result = lean(f"#check {BASE}{name}\n#print axioms {BASE}{name}\n")
        print(result.stdout, flush=True)
        result.check_returncode()
        found = re.findall(r"depends on axioms: \[([^\]]+)\]", result.stdout)
        if len(found) != 1 or set(found[0].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(name)
    for expr, expected in [('hints% "N.1.b2"', "invalid hint code"),
                           ('hints% "SL"', "invalid hint code"),
                           ('patterns% "Av"', "invalid shape code")]:
        result = lean("#check " + expr + "\n")
        if result.returncode == 0 or expected not in result.stdout:
            raise ValueError((expr, result.stdout))
        print("Rejected", expr, flush=True)


if __name__ == "__main__":
    test(Path(sys.argv[1]))
