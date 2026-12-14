"""Join the C175 and C176 replays, then prove all size-17 rows in the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from generate17 import generate, HERE, NEGATIVE_SHA, POSITIVE_SHA

ROOT = HERE.parents[3]
FORMAL = ROOT / "formal"
HELPERS = ["Q110CoverageSeventeen", "Q110CoverageSeventeenBatch"]
MODULE = "Q110SizeSeventeen"
TARGET = "Q110TargetSeventeen"
NEG = "Q110NegativeSeventeen"
PREVIOUS = "Q110SizeSixteen"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    **{"Q110CoverageSeventeen." + n: STANDARD for n in ("duplicateSize", "firstOperator", "exhaust")},
    "Q110CoverageSeventeen.appendChecked": {"propext"},
    "Q110CoverageSeventeen.bucketOfParts": {"propext"},
    "Q110CoverageSeventeen.wide": STANDARD,
    "Q110CoverageSeventeen.partOfGroups": {"propext"},
    "Q110IndexSeventeen.same": {"propext"},
    "Q110IndexSeventeen.negExact": STANDARD,
    "Q110IndexSeventeen.posExact": set(),
    TARGET + ".partitionExact": set(),
    TARGET + ".counts": set(),
    TARGET + ".typable": {"propext", "Quot.sound"},
    NEG + ".excludedAll": STANDARD,
    "Q110DoubleBound.separatorAt20": STANDARD,
    PREVIOUS + ".seventeenNodeLowerBound": STANDARD,
    PREVIOUS + ".minimumBounds": STANDARD,
    **{MODULE + "." + n: STANDARD for n in (
        "classified", "noLeast", "eighteenNodeLowerBound", "targetThroughSeventeen", "minimumBounds")},
}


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


def audit(out, lean, env):
    code = f"import Problem5.Work.{MODULE}\n" + "".join(
        f"#print axioms Problem5.Work.{name}\n" for name in EXPECTED)
    report = subprocess.check_output([lean, "--stdin"], cwd=out, env=env, input=code, text=True)
    (out / "axioms.log").write_text(report)
    check_report(report, EXPECTED)


def parts(prefix, n, step=1):
    return [f"{prefix}{i:02d}" for i in range(0, n, step)]


def check_sixteen(base):
    # C176 uses an axiom log without a separate receipt. Check its published
    # source manifest and replay the named aggregate on the pinned compiler.
    files = sorted((base / "src/Problem5/Work").glob("*.lean"))
    digest = hashlib.sha256()
    for path in files:
        digest.update(path.name.encode() + b"\0" + path.read_bytes())
    if len(files) != 27 or digest.hexdigest() != "656d0fbd52f37b980bb07190eadfedb28981e7e92820c564083e6576afec907a":
        raise ValueError("expected the 27 source files checked in C176")


def prior_modules():
    return [
        *parts("Q118NegativeFifteenPart", 64), "Q118NegativeFifteen",
        *parts("Q118IndexPart", 64, 8), "Q118Index", "Q118IndexExact", "Q118Zero",
        *parts("Q118Row", 13), "Q118SizeFifteen",
        *parts("Q110StrictSixteenPart", 12), "Q110StrictSixteenTable",
        *parts("Q110NegativeSixteenPart", 64), "Q110NegativeSixteen",
        *parts("Q110IndexSixteenPart", 64, 8), "Q110IndexSixteen", "Q110IndexSixteenExact",
        "Q110SixteenBoundary", *parts("Q110RowSixteen", 14), PREVIOUS,
    ]


def attach(base, module, names, lib):
    report = (base / "axioms.log").read_text()
    check_report(report, {n: a for n, a in EXPECTED.items() if n.startswith(module + ".")})
    for name in names:
        src = (base / "lib/Problem5/Work" / (name + ".olean")).resolve(strict=True)
        dst = lib / "Problem5/Work" / src.name
        if name == module:  # leanchecker requires a regular file for a named target.
            shutil.copy2(src, dst)
        else:
            dst.symlink_to(src)


def table_modules(base, module, version, digest, n):
    receipt = json.loads((base / "receipt.json").read_text())
    modules = [*parts(module + "Part", n), module]
    if (receipt.get("lean_version") != version or receipt.get("subjects_sha256") != digest
            or receipt.get("modules") != modules or receipt.get("status") != "PASS"):
        raise ValueError("expected a completed C175 replay for " + module)
    return modules


def order(source):
    yield from sorted(p.stem for p in source.glob("Q110IndexSeventeenPart*.lean"))
    yield from sorted(p.stem for p in source.glob("Q110IndexSeventeenGood*.lean"))
    yield from ["Q110IndexSeventeen", "Q110SeventeenOmissions", "Q110IndexSeventeenExact"]
    yield "Q110WideSeventeen"
    for k in reversed(range(15)):
        row = f"Q110RowSeventeen{k:02d}"
        yield from sorted(p.stem for p in source.glob(row + "Left*.lean"))
        yield row
    yield MODULE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="C175 size17.jsonl")
    parser.add_argument("sixteen", type=Path, help="completed C176 replay directory")
    parser.add_argument("positive", type=Path, help="completed C175 target replay")
    parser.add_argument("negative", type=Path, help="completed C175 negative replay")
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
    if "version 4.33.1," not in version:
        parser.error("use the pinned compiler")
    check_sixteen(args.sixteen)
    target = table_modules(args.positive, TARGET, version, POSITIVE_SHA, 57)
    negative = table_modules(args.negative, NEG, version, NEGATIVE_SHA, 64)
    source = out / "src/Problem5/Work"
    generate(args.export, source)
    shutil.copy2(HERE / (MODULE + ".lean"), source)
    deps = [*HELPERS, "Q110DoubleBound", "Q110UnaryTable", "Q110CoverageSixteenBatch", "Q110StrictSixteen",
            "Q115SystemFCert", "Q118CoverageBatch", "Q118Positive", "Q115SizeFourteen",
            "Q112GraphThirteen"]
    subprocess.run(["lake", "build", *["Problem5.Work." + d for d in deps]],
                   cwd=FORMAL, check=True)
    lib = out / "lib"
    shutil.copytree(FORMAL / ".lake/build/lib/lean", lib)
    attach(args.sixteen, PREVIOUS, prior_modules(), lib)
    attach(args.positive, TARGET, target, lib)
    attach(args.negative, NEG, negative, lib)
    env = dict(os.environ, LEAN_PATH=str(lib))

    def replay(name):
        subprocess.run([checker, "Problem5.Work." + name], cwd=out, env=env, check=True)
        print("Kernel PASS", name, flush=True)

    for name in [*HELPERS, "Q110Double", "Q110DoubleBound", TARGET, NEG, PREVIOUS]:
        replay(name)
    for name in order(source):
        subprocess.run([lean, "-DwarningAsError=true", source / (name + ".lean"),
                        "-o", lib / "Problem5/Work" / (name + ".olean")],
                       cwd=out / "src", env=env, check=True)
        replay(name)
    audit(out, lean, env)
    print(f"PASS. Checked {len(EXPECTED)} axiom sets.")


if __name__ == "__main__":
    main()
