"""Join the three completed replays and check every restricted size-16 row."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from generate16 import generate, HERE, NEGATIVE_SHA

ROOT = HERE.parents[3]
FORMAL = ROOT / "formal"
HELPERS = ["Q110CoverageSixteen", "Q110CoverageSixteenBatch"]
MODULE = "Q110SizeSixteen"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "Q110CoverageSixteen.shortOperator": {"propext", "Quot.sound"},
    "Q110CoverageSixteen.bareArgument": {"propext", "Quot.sound"},
    "Q110CoverageSixteen.exhaust": STANDARD,
    "Q110CoverageSixteen.joinChunks": STANDARD,
    "Q110CoverageSixteen.bucketOfChunk": {"propext"},
    "Q110StrictSixteenTable.partitionExact": set(),
    "Q110StrictSixteenTable.counts": set(),
    "Q110StrictSixteenTable.typable": {"propext", "Quot.sound"},
    "Q110NegativeSixteen.excludedAll": STANDARD,
    "Q118SizeFifteen.sixteenNodeLowerBound": STANDARD,
    **{MODULE + "." + name: STANDARD for name in (
        "classified", "noLeast", "seventeenNodeLowerBound", "targetThroughSixteen", "minimumBounds")},
}


def audit(out, lean, env):
    code = f"import Problem5.Work.{MODULE}\n" + "".join(
        f"#print axioms Problem5.Work.{name}\n" for name in EXPECTED)
    report = subprocess.check_output([lean, "--stdin"], cwd=out, env=env, input=code, text=True)
    (out / "axioms.log").write_text(report)
    check_report(report, EXPECTED)


def check_report(report, declarations):
    for name, expected in declarations.items():
        if not expected:
            if f"'Problem5.Work.{name}' does not depend on any axioms" not in report.splitlines():
                raise ValueError(name)
            continue
        prefix = re.escape(f"'Problem5.Work.{name}' depends on axioms: ")
        match = re.search(prefix + r"\[([^\]]*)\]", report)
        if not match or set(match.group(1).split(", ")) != expected:
            raise ValueError(name)


def attach(base, names, lib):
    # These are generated, checked modules only. Build all permanent dependencies locally.
    for name in names:
        p = (base / "lib/Problem5/Work" / (name + ".olean")).resolve(strict=True)
        dest = lib / "Problem5/Work" / p.name
        # leanchecker discovers its named targets as regular files.
        # Lean imports may still refer to the large part files via symlinks.
        if name in ("Q118SizeFifteen", "Q110StrictSixteenTable", "Q110NegativeSixteen"):
            shutil.copy2(p, dest)
        else:
            dest.symlink_to(p)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("fifteen", type=Path, help="Q118 coverage replay directory")
    parser.add_argument("positive", type=Path, help="C168 replay directory")
    parser.add_argument("negative", type=Path, help="C169 replay directory")
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.exists() or out.is_relative_to(ROOT):
        parser.error("use a fresh directory outside the repository")
    os.environ["LEAN_NUM_THREADS"] = "1"
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                          text=True, cwd=FORMAL).strip())
    lean, checker = prefix / "bin/lean", prefix / "bin/leanchecker"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    receipt = json.loads((args.negative / "receipt.json").read_text())
    if ("version 4.33.1," not in version or receipt.get("lean_version") != version
            or receipt.get("subjects_sha256") != NEGATIVE_SHA
            or receipt.get("modules") != [*(f"Q110NegativeSixteenPart{i:02d}" for i in range(64)),
                                          "Q110NegativeSixteen"]
            or receipt.get("status") != "PASS"):
        parser.error("expected a completed negative replay on the pinned compiler")
    for directory, module in [(args.fifteen, "Q118SizeFifteen"), (args.positive, "Q110StrictSixteenTable")]:
        check_report((directory / "axioms.log").read_text(),
                     {n: a for n, a in EXPECTED.items() if n.startswith(module + ".")})
    source = out / "src/Problem5/Work"
    generate(args.export, source)
    shutil.copy2(HERE / (MODULE + ".lean"), source)
    shutil.copy2(HERE / "Q110SixteenBoundary.lean", source)
    deps = [*HELPERS, "Q110StrictSixteen", "Q115SystemFCert", "Q118CoverageBatch",
            "Q118Positive", "Q115SizeFourteen", "Q112GraphThirteen"]
    subprocess.run(["lake", "build", *["Problem5.Work." + d for d in deps]],
                   cwd=FORMAL, check=True)
    lib = out / "lib"
    shutil.copytree(FORMAL / ".lake/build/lib/lean", lib)
    attach(args.fifteen, [*(f"Q118NegativeFifteenPart{i:02d}" for i in range(64)),
                           "Q118NegativeFifteen", *(f"Q118IndexPart{i:02d}" for i in range(0, 64, 8)),
                           "Q118Index", "Q118IndexExact", "Q118Zero", *(f"Q118Row{i:02d}" for i in range(13)),
                           "Q118SizeFifteen"], lib)
    attach(args.positive, [*(f"Q110StrictSixteenPart{i:02d}" for i in range(12)),
                           "Q110StrictSixteenTable"], lib)
    attach(args.negative, [*(f"Q110NegativeSixteenPart{i:02d}" for i in range(64)),
                           "Q110NegativeSixteen"], lib)
    env = dict(os.environ, LEAN_PATH=str(lib))

    def replay(name):
        subprocess.run([checker, "Problem5.Work." + name], cwd=out, env=env, check=True)
        print("Kernel PASS", name, flush=True)

    for name in [*HELPERS, "Q110StrictSixteenTable", "Q110NegativeSixteen", "Q118SizeFifteen"]:
        replay(name)
    parts = sorted(path.stem for path in source.glob("Q110IndexSixteenPart*.lean"))
    for name in ["Q110SixteenBoundary", *parts, "Q110IndexSixteen", "Q110IndexSixteenExact", "Q110SixteenOmissions",
                 *(f"Q110RowSixteen{i:02d}" for i in reversed(range(14))), MODULE]:
        subprocess.run([lean, "-DwarningAsError=true", source / (name + ".lean"),
                        "-o", lib / "Problem5/Work" / (name + ".olean")],
                       cwd=out / "src", env=env, check=True)
        replay(name)
    audit(out, lean, env)
    print(f"PASS. Checked {len(EXPECTED)} axiom sets.")


if __name__ == "__main__":
    main()
