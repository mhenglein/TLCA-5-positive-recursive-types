"""Check the size-15 coverage proof against a completed C160 replay. No census run."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from generate import generate, HERE
from certify_fifteen import PART_COUNT, RECORDS_SHA

ROOT = HERE.parents[3]
FORMAL = ROOT / "formal"
HELPERS = ["Q118CoverageDepth", "Q118CoverageShapes", "Q118CoverageLookup", "Q118CoverageBatch"]
BASIC = {"propext", "Quot.sound"}
STANDARD = BASIC | {"Classical.choice"}
AUDIT = {
    "Q118CoverageDepth.depthSound": BASIC,
    "Q118CoverageShapes.verifiedSound": BASIC,
    "Q118CoverageShapes.exhaust": BASIC,
    "Q118CoverageShapes.joinChunks": STANDARD,
    "Q118CoverageShapes.bucketOfChunk": {"propext"},
    "Q118CoverageLookup.lookupSound": {"propext"},
    "Q118CoverageLookup.classify": BASIC,
    "Q118Zero.left": BASIC,
    "Q118Zero.right": BASIC,
    "Q118Positive.typable": BASIC,
    "Q118NegativeFifteen.excludedAll": STANDARD,
    **{"Q118SizeFifteen." + n: STANDARD for n in (
        "exhaustive", "targetAtFifteen", "noSeparatorAtFifteen", "targetThroughFifteen",
        "sixteenNodeLowerBound", "minimumBounds")},
}


def audit(env, lean, out):
    names = ["Problem5.Work." + n for n in AUDIT]
    code = "import Problem5.Work.Q118SizeFifteen\n" + "".join(
        f"#print axioms {name}\n" for name in names)
    result = subprocess.check_output([lean, "--stdin"], input=code, text=True, env=env, cwd=out)
    (out / "axioms.log").write_text(result)
    for name, expected in zip(names, AUDIT.values(), strict=True):
        match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^]]*)\]", result)
        if not match or set(match.group(1).split(", ")) != expected:
            raise ValueError(f"Unexpected dependencies for {name}. See axioms.log")


def check_receipt(receipt):
    """Require the precise C160 replay, including the aggregate, before the long run."""
    expected = [f"Problem5.Work.Q118NegativeFifteenPart{i:02d}" for i in range(PART_COUNT)]
    if (any(receipt.get(k) != "PASS" for k in ("status", "aggregate_compile", "aggregate_checker"))
            or receipt.get("export_sha256") != RECORDS_SHA
            or sorted(receipt.get("compiled_parts", [])) != expected
            or sorted(receipt.get("checked_parts", [])) != expected):
        raise ValueError("Expected a complete C160 replay of the canonical export")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export", type=Path)
    p.add_argument("negative", type=Path, help="completed negative-replay/replay.py output")
    p.add_argument("out", type=Path, help="fresh output directory outside the repository")
    args = p.parse_args()
    out = args.out.resolve()
    if out.is_relative_to(ROOT) or out.exists():
        p.error("use a fresh directory outside the repository")
    receipt = json.loads((args.negative / "replay-receipt.json").read_text())
    check_receipt(receipt)
    os.environ["LEAN_NUM_THREADS"] = "1"
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                          text=True, cwd=FORMAL).strip())
    lean = prefix / "bin/lean"
    checker = prefix / "bin/leanchecker"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version or version != receipt["lean_version"]:
        p.error("expected the pinned Lean 4.33.1 toolchain used for the negative replay")
    source = out / "src/Problem5/Work"
    lib = out / "lib"
    generate(args.export, source)
    shutil.copy2(HERE / "Q118SizeFifteen.lean", source)
    shutil.copy2(HERE / "Q118Zero.lean", source)
    subprocess.run(["lake", "build", *["Problem5.Work." + name for name in
                    [*HELPERS, "Q118Positive", "Q115SizeFourteen"]]], cwd=FORMAL, check=True)
    shutil.copytree(FORMAL / ".lake/build/lib/lean", lib)
    for item in (args.negative / "lib/Problem5/Work").glob("Q118NegativeFifteen*.olean"):
        shutil.copy2(item, lib / "Problem5/Work")
    env = dict(os.environ, LEAN_PATH=str(lib))

    def replay(name):
        subprocess.run([checker, "Problem5.Work." + name], cwd=out, env=env, check=True)
        print(f"kernel PASS {name}", flush=True)

    for name in HELPERS + ["Q118Positive", "Q115SizeFourteen"]:
        replay(name)
    parts = sorted(path.stem for path in source.glob("Q118IndexPart*.lean"))
    for name in ["Q118Zero", *parts, "Q118Index", "Q118IndexExact",
                 *(f"Q118Row{i:02d}" for i in reversed(range(13))), "Q118SizeFifteen"]:
        print(f"checking {name}", flush=True)
        subprocess.run([lean, "-DwarningAsError=true", source / f"{name}.lean",
                        "-o", lib / f"Problem5/Work/{name}.olean"],
                       cwd=out / "src", env=env, check=True)
        replay(name)
    audit(env, lean, out)
    print(f"PASS. Checked {len(AUDIT)} axiom sets.")


if __name__ == "__main__":
    main()
