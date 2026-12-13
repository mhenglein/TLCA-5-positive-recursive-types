"""Generate and replay the exact restricted size-16 target table."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

from generate import generate

ROOT = Path(__file__).resolve().parents[4]
FORMAL = ROOT / "formal"
GENERAL = "Q110StrictSixteen"
TABLE = GENERAL + "Table"
BASIC = {"propext", "Quot.sound"}
EXPECTED = {
    GENERAL + ".callbackAt": {"propext"},
    GENERAL + ".step": {"propext"},
    GENERAL + ".external": BASIC,
    GENERAL + ".internal": BASIC,
    GENERAL + ".literal": BASIC,
    TABLE + ".partitionExact": set(),
    TABLE + ".classified": BASIC,
    TABLE + ".counts": set(),
    TABLE + ".strict": BASIC,
    TABLE + ".direct": BASIC,
    TABLE + ".typable": BASIC,
}


def audit(out, lean, env):
    code = f"import Problem5.Work.{TABLE}\n" + "".join(
        f"#print axioms Problem5.Work.{name}\n" for name in EXPECTED)
    report = subprocess.check_output([lean, "--stdin"], cwd=out, env=env, input=code, text=True)
    (out / "axioms.log").write_text(report)
    for name, deps in EXPECTED.items():
        prefix = f"'Problem5.Work.{name}' "
        if not deps and prefix + "does not depend on any axioms" in report:
            continue
        match = re.search(re.escape(prefix) + r"depends on axioms: \[([^\]]*)\]", report)
        if not match or set(match.group(1).split(", ")) != deps:
            raise ValueError(name)
    print("All eleven axiom sets matched.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.exists() or out.is_relative_to(ROOT):
        parser.error("use a fresh directory outside the repository")
    os.environ["LEAN_NUM_THREADS"] = "1"
    source = out / "src/Problem5/Work"
    parts = generate(args.export, source)
    subprocess.run(["lake", "build", "Problem5.Work." + GENERAL, "Problem5.Work.Q115SystemFCert"],
                   cwd=FORMAL, check=True)
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                         text=True, cwd=FORMAL).strip())
    lean, checker = prefix / "bin/lean", prefix / "bin/leanchecker"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(version)
    lib = out / "lib"
    shutil.copytree(FORMAL / ".lake/build/lib/lean", lib)
    env = dict(os.environ, LEAN_PATH=str(lib))
    for name in [GENERAL, *parts, TABLE]:
        if name != GENERAL:
            subprocess.run([lean, "-DwarningAsError=true", source / (name + ".lean"),
                            "-o", lib / "Problem5/Work" / (name + ".olean")],
                           cwd=out / "src", env=env, check=True, timeout=600)
        subprocess.run([checker, "Problem5.Work." + name], cwd=out, env=env, check=True, timeout=600)
        print("Kernel PASS", name, flush=True)
    audit(out, lean, env)


if __name__ == "__main__":
    main()
