"""Check the entire literal identity and peel family below 24 nodes."""
import argparse
from collections import Counter
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FORMAL = ROOT / "formal"
sys.path.insert(0, str(HERE.parent / "Q110/compact"))
sys.path.insert(0, str(HERE.parent / "Q112/coverage"))
from literal_census import checked, lean_term
from certify_thirteen import certificate

ORDERED_SHA = "25006f3bbe17ce70f2c45e5786236b9473496390401dbb6fd8369b7d8e0e16cb"
LITERAL = "Q111Literal"
PARTS = [f"Q111Part{i}" for i in range(4)]
FINAL = "Q111Minimum"
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
AUDIT = {
    "Q111Literal.callbackSize": {"propext", "Quot.sound"},
    "Q111Literal.clientSize": {"propext", "Quot.sound"},
    "Q111Literal.covered": {"propext", "Quot.sound"},
    "Q111Literal.attained": STANDARD,
    "Q111Minimum.exactList": {"propext"},
    "Q111Minimum.excluded": STANDARD,
    "Q111Minimum.minimum": STANDARD,
}


def size(m):
    if isinstance(m, int):
        return 1
    return 1 + sum(map(size, m[1:]))


def key(m):
    # Shape order first, with the variables numbered from left to right.
    if isinstance(m, int):
        return (0,), (m,)
    a, xs = key(m[1])
    if m[0] == "lam":
        return (1, a), xs
    b, ys = key(m[2])
    return (2, size(m[1]), a, b), xs + ys


@cache
def cases(k, offset, client):
    args = (9+offset, k+1, "identity", "peel", 3) if client else (8+offset, k+1, "zero", "one", 12)
    return sorted(checked(*args), key=key)


def subjects():
    for k in range(4):
        for i in range(4-k):
            for j in range(4-k-i):
                for c in cases(k, i, True):
                    for b in cases(k, j, False):
                        m = ("app", ("lam", c), ("lam", b))
                        for _ in range(k):
                            m = ("lam", m)
                        yield m


def generate(src):
    raw = list(subjects())
    if len(set(raw)) != 1068 or Counter(map(size, raw)) != {20: 4, 21: 26, 22: 150, 23: 888}:
        raise ValueError("Census mismatch")
    content = "".join(json.dumps(t, separators=(",", ":")) + "\n" for t in raw)
    if hashlib.sha256(content.encode()).hexdigest() != ORDERED_SHA:
        raise ValueError("Ordered subjects differ from the checked census")
    print("SHA-256", ORDERED_SHA, flush=True)
    src.mkdir(parents=True)
    for i, part in enumerate(PARTS):
        batch = raw[267*i:267*(i+1)]
        proofs = "\n".join(certificate(j, t) for j, t in enumerate(batch))
        entries = ",\n".join(f"  ⟨_, e{j}⟩" for j in range(len(batch)))
        terms = ",\n".join("  " + lean_term(t) for t in batch)
        (src / (part + ".lean")).write_text(f"""import Problem5.Work.Q112GraphThirteen
namespace Problem5.Work.{part}
open Problem5 Positive Q038SourceSemantics Q112GraphThirteen
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

private theorem changeArrow {{a b c d : Value}} (x : a = c) (y : b = d) :
    arrow a b = arrow c d := by cases x; cases y; rfl

{proofs}
def certificates : List {{m : Term // ¬ Positive.Typable m}} := [
{entries}]
def subjects : List Term := [
{terms}]
theorem same : certificates.map Subtype.val = subjects := by rfl
end Problem5.Work.{part}
""")
    shutil.copyfile(HERE / (FINAL + ".lean"), src / (FINAL + ".lean"))


def audit(out, lean, env):
    code = f"import Problem5.Work.{FINAL}\n" + "".join(
        f"#print axioms Problem5.Work.{name}\n" for name in AUDIT)
    report = subprocess.check_output([lean, "--stdin"], cwd=out, env=env, input=code, text=True)
    (out / "axioms.log").write_text(report)
    print(report)
    for name, expected in AUDIT.items():
        prefix = re.escape(f"'Problem5.Work.{name}' ")
        match = re.search(prefix + r"depends on axioms: \[([^\]]*)\]", report)
        if not match or set(match.group(1).split(", ")) != expected:
            raise ValueError(name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.exists() or out.is_relative_to(ROOT):
        parser.error("use a fresh directory outside the repository")
    os.environ["LEAN_NUM_THREADS"] = "1"
    src = out / "src/Problem5/Work"
    generate(src)
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                          text=True, cwd=FORMAL).strip())
    lean, checker = prefix / "bin/lean", prefix / "bin/leanchecker"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(version)
    subprocess.run(["lake", "build", "Problem5.Work." + LITERAL, "Problem5.Work.Q112GraphThirteen"],
                   cwd=FORMAL, check=True)
    lib = out / "lib"
    shutil.copytree(FORMAL / ".lake/build/lib/lean", lib)
    env = dict(os.environ, LEAN_PATH=str(lib))
    for name in [LITERAL, "Q110Identity", "Q112GraphThirteen", *PARTS, FINAL]:
        if name in PARTS or name == FINAL:
            subprocess.run([lean, "-DwarningAsError=true", src / (name + ".lean"),
                            "-o", lib / "Problem5/Work" / (name + ".olean")],
                           cwd=out / "src", env=env, check=True)
        subprocess.run([checker, "Problem5.Work." + name], cwd=out, env=env, check=True)
        print("Kernel PASS", name, flush=True)
    audit(out, lean, env)
    print("PASS", version, len(AUDIT), "axiom sets")


if __name__ == "__main__":
    main()
