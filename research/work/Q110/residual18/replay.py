"""Join the checked C180 replay to the size-18 proof without redoing the tables."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "coverage-seventeen"))
from replay17 import EXPECTED, FORMAL, ROOT, STANDARD, check_report, order


def main(base, out):
    base, out = base.resolve(), out.resolve()
    if out.exists() or out.is_relative_to(ROOT) or out.is_relative_to(base):
        raise ValueError("use a fresh output directory outside the repo and C180 replay")
    source = base / "src/Problem5/Work"
    files = sorted(source.glob("*.lean"))
    digest = hashlib.sha256()
    for path in files:
        digest.update(path.name.encode() + b"\0" + path.read_bytes())
    if len(files) != 65 or digest.hexdigest() != "4b3575fe6a8c570dc65e2c0bb27e10d906ec6c8a37a2ad66a22d1dff08385cf3":
        raise ValueError("expected the published C180 sources")
    check_report((base / "axioms.log").read_text(), EXPECTED)
    os.environ["LEAN_NUM_THREADS"] = "1"
    tool = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=FORMAL, text=True).strip()) / "bin"
    lean = tool / "lean"
    if "version 4.33.1," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("expected Lean 4.33.1")
    lib = out / "lib"
    work = Path("Problem5/Work")
    src = out / "src"
    (src / work).mkdir(parents=True)
    shutil.copytree(base / "lib", lib, symlinks=True)
    for name in order(source):
        if not (lib / work / (name + ".olean")).is_file():
            raise ValueError(name)
    env = dict(os.environ, LEAN_PATH=str(lib))
    for name, folder in [("Q110SizeSeventeen", source), ("Q110Minimum", FORMAL / work),
                         ("Q110ExactMinimum", HERE)]:
        dest = lib / work / (name + ".olean")
        dest.unlink(missing_ok=True)
        file = shutil.copy2(folder / (name + ".lean"), src / work)
        subprocess.run([lean, "-DwarningAsError=true", file, "-o", dest], cwd=src, env=env, check=True)
        subprocess.run([tool / "leanchecker", "Problem5.Work." + name], cwd=out, env=env, check=True)
        print("Kernel PASS", name, flush=True)
    audit = dict(EXPECTED)
    audit.update({"Q110Minimum.size": set(), "Q110Minimum.positive": {"propext"},
                  "Q110Minimum.closed": {"propext", "Classical.choice"},
                  "Q110Minimum.separatorAt18": STANDARD, "Q110ExactMinimum.minimum": STANDARD,
                  "Q110ExactMinimum.smallest": STANDARD})
    for name in ("link", "coreImpossible", "noOmega"):
        audit["Q110Minimum." + name] = {"propext", "Quot.sound"}
    code = "import Problem5.Work.Q110ExactMinimum\nopen Problem5.Work\n"
    code += "".join(f"#check {n}\n#print axioms {n}\n" for n in audit)
    report = subprocess.check_output([lean, "--stdin"], input=code, text=True, env=env, cwd=out)
    (out / "readback.log").write_text(report)
    check_report(report, audit)
    print("PASS", len(audit), "axiom sets")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
