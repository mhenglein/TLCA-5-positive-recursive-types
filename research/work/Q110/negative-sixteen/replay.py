"""Check all 26,995 exact negative subjects from the restricted size-16 scan."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FORMAL = ROOT / "formal"
sys.path.insert(0, str(ROOT / "research/work/Q118/negative-replay"))
import certify_fifteen as batch

EXPECTED = "5b08d88dcee0564ce0c6f44277fcb68b144c02742b2544b0dd6f275712f30841"
MODULE = "Q110NegativeSixteen"


def subjects(path):
    rows = [r for line in path.read_text().splitlines() if line.startswith("{")
            if (r := json.loads(line))["verdict"] == "negative_cycle"]
    lines = [json.dumps(r["term"], separators=(",", ":")) + "\n" for r in rows]
    digest = hashlib.sha256("".join(lines).encode()).hexdigest()
    if len(rows) != 26995 or len(set(lines)) != 26995 or digest != EXPECTED:
        raise ValueError("Expected the 26,995 distinct C167 negative subjects in order")
    return rows


def emit(rows, source):
    """Only change module names and provenance in the original C160 templates."""
    def write(name, code):
        code = code.replace(batch.AGGREGATE, MODULE).replace("size-15", "size-16")
        code = code.replace("Q118/negative-replay/certify_fifteen.py",
                            "Q110/negative-sixteen/replay.py")
        if any(word in code for word in ["sorry", "native_decide", "axiom", "Q118Negative"]):
            raise ValueError(name)
        (source / (name + ".lean")).write_text(code)

    source.mkdir(parents=True)
    width = (len(rows) + batch.PART_COUNT - 1) // batch.PART_COUNT
    lengths = []
    parts = []
    for i in range(batch.PART_COUNT):
        start = i * width
        selected = rows[start:start+width]
        name = f"{MODULE}Part{i:02d}"
        write(name, batch.part_source(i, start, selected))
        parts.append(name)
        lengths.append(len(selected))
    if min(lengths) < 1 or sum(lengths) != len(rows):
        raise ValueError("incorrect split")
    write(MODULE, batch.aggregate_source(lengths))
    return parts + [MODULE]


BASIC = {"propext", "Quot.sound"}
STANDARD = BASIC | {"Classical.choice"}
AUDIT = {
    "negativeCases_exact": STANDARD,
    "negativeCases_length": STANDARD,
    "excludedAll": STANDARD,
    "negativeSound": STANDARD,
    "negativeIn_mem": BASIC,
    "negative_iff_mem": STANDARD,
    "negativeFirst": STANDARD,
}


def finish(out, lean, checker, env, names, version):
    expected = [f"{MODULE}Part{i:02d}" for i in range(64)] + [MODULE]
    if names != expected or "version 4.33.1," not in version:
        raise ValueError("Unexpected module list or compiler")
    subprocess.run([checker, "Problem5.Work.Q112GraphThirteen"], cwd=out, env=env,
                   check=True, timeout=900)
    code = f"import Problem5.Work.{MODULE}\n" + "".join(
        f"#print axioms Problem5.Work.{MODULE}.{name}\n" for name in AUDIT)
    report = subprocess.check_output([lean, "--stdin"], input=code, cwd=out, env=env,
                                     text=True, timeout=900)
    (out / "axioms.log").write_text(report)
    for name, deps in AUDIT.items():
        prefix = re.escape(f"'Problem5.Work.{MODULE}.{name}' depends on axioms: ")
        match = re.search(prefix + r"\[([^\]]*)\]", report)
        if not match or set(match.group(1).split(", ")) != deps:
            raise ValueError(name)
    receipt = dict(status="PASS", lean_version=version, modules=names,
                   subjects_sha256=EXPECTED, audit=list(AUDIT))
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("All 65 modules, graph dependency and seven axiom sets passed.", flush=True)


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
    names = emit(subjects(args.export), source)
    subprocess.run(["lake", "build", "Problem5.Work.Q112GraphThirteen"], cwd=FORMAL, check=True)
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                         text=True, cwd=FORMAL).strip())
    lean, checker = prefix / "bin/lean", prefix / "bin/leanchecker"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(version)
    lib = out / "lib"
    shutil.copytree(FORMAL / ".lake/build/lib/lean", lib)
    env = dict(os.environ, LEAN_PATH=str(lib))
    for name in names:
        print("Compiling", name, flush=True)
        subprocess.run([lean, "-DwarningAsError=true", source / (name + ".lean"),
                        "-o", lib / "Problem5/Work" / (name + ".olean")],
                       cwd=out / "src", env=env, check=True, timeout=900)
        subprocess.run([checker, "Problem5.Work." + name], cwd=out, env=env,
                       check=True, timeout=900)
        print("Kernel PASS", name, flush=True)
    finish(out, lean, checker, env, names, version)


if __name__ == "__main__":
    main()
