"""Serial Lean kernel replay in a fresh directory. No generated code in the library."""
import argparse
from collections import Counter
import re
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from partition import block_source, read
from join import rows_source, split_name, split_source
from hints import answer, cases, proof_source

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2] / "formal"
BASE = "Problem5.Work."
LIMIT = 1800


def checksum(path):
    return sha256(path.read_bytes()).hexdigest()


class Replay:
    def __init__(self, out, initial):
        os.environ["LEAN_NUM_THREADS"] = "1"
        self.out = out.resolve()
        self.src = self.out / "src/Problem5/Work"
        self.lib = self.out / "lib/Problem5/Work"
        self.receipts = self.out / "receipts"
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=FORMAL, text=True).strip())
        self.lean = prefix / "bin/lean"
        self.kernel = prefix / "bin/leanchecker"
        self.env = dict(os.environ, LEAN_PATH=str(self.out / "lib"),
                        PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"])
        self.version = subprocess.check_output([self.lean, "--version"], text=True).strip()
        if "version 4.33.1," not in self.version:
            raise ValueError(self.version)
        self.digest = sha256()
        self.names = []
        if initial:
            if out.exists():
                raise ValueError("use a fresh path")
            subprocess.run(["lake", "build", BASE+"Q120Parts"], cwd=FORMAL, check=True)
            self.src.mkdir(parents=True)
            self.receipts.mkdir()
            shutil.copytree(FORMAL / ".lake/build/lib/lean", self.out / "lib")
        if not self.receipts.is_dir():
            raise ValueError("start with the generation stage")

    def module(self, name, source, previous=False):
        path = self.src / (name + ".lean")
        obj = self.lib / (name + ".olean")
        receipt = self.receipts / (name + ".json")
        data = source.encode()
        self.digest.update(path.name.encode() + b"\0" + data)
        self.names.append(name)
        if receipt.exists():
            result = json.loads(receipt.read_text())
            if not (result["lean"] == self.version and path.read_bytes() == data
                    and checksum(path) == result["source"] and checksum(obj) == result["object"]
                    and result["status"] == "PASS"):
                raise ValueError("changed source or object " + name)
            return
        if previous:
            raise ValueError("missing checked module " + name)
        path.write_bytes(data)
        start = time.monotonic()
        subprocess.run([self.lean, "-DwarningAsError=true", path, "-o", obj],
                       cwd=self.out / "src", env=self.env, check=True, timeout=LIMIT)
        elapsed = time.monotonic() - start
        subprocess.run([self.kernel, BASE + name], cwd=self.out, env=self.env, check=True, timeout=LIMIT)
        checked = time.monotonic() - start - elapsed
        result = dict(lean=self.version, source=checksum(path), object=checksum(obj), status="PASS",
                      seconds=[round(elapsed, 2), round(checked, 2)])
        receipt.write_text(json.dumps(result, indent=2) + "\n")
        print("Kernel PASS", name, result["seconds"], flush=True)

    def record(self, stage):
        receipt = dict(lean=self.version, status="PASS", sources_sha256=self.digest.hexdigest(),
                       modules=self.names)
        (self.out / (stage + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
        print("PASS", stage, len(self.names), self.digest.hexdigest(), flush=True)

    def helpers(self):
        # A generation-only run only needed Q120Parts. Attach the five
        # additional modules, keeping exactly the same base library.
        modules = ["Q120Hints", "Q120Padding", "Q120Named", "Q120Names", "Q120NamesSource"]
        subprocess.run(["lake", "build"] + [BASE + m for m in modules], cwd=FORMAL, check=True)
        old = FORMAL / ".lake/build/lib/lean/Problem5/Work"
        required = ["Q120"+m for m in ("Pair", "Strict", "Schemes", "Residual", "Check",
                                        "Negative", "Coverage", "Flexible", "Arity", "Kernel", "Parts")]
        required += ["Q006NormalAssignment", "Q007"]
        for name in required + modules:
            path = old / (name + ".olean")
            if path.stem in modules:
                dst = self.lib / path.name
                if dst.exists() and checksum(path) != checksum(dst):
                    raise ValueError("inconsistent helper " + path.stem)
                if not dst.exists():
                    shutil.copy2(path, dst)
            elif not (self.lib / path.name).exists() or checksum(path) != checksum(self.lib / path.name):
                raise ValueError("changed dependency " + path.stem)

    def audit(self):
        module = BASE + "Q120Complete"
        names = ["Q120Rows.rows"] + ["Q120Complete." + n for n in
            ("exhaustive", "minimum", "classification", "named", "least", "two", "profile", "common")]
        code = f"import {module}\n" + "".join(
            f"#check {BASE}{d}\n#print axioms {BASE}{d}\n" for d in names)
        report = subprocess.check_output([self.lean, "--stdin"], cwd=self.out, env=self.env,
                                         input=code, text=True, timeout=LIMIT)
        (self.out / "axioms.log").write_text(report)
        print(report, flush=True)
        for d in names:
            label = f"'{BASE}{d}' "
            result = [line[len(label):] for line in report.splitlines() if line.startswith(label)]
            if len(result) != 1:
                raise ValueError(d)
            if d == "Q120Complete.common":
                if result[0] != "does not depend on any axioms":
                    raise ValueError(d)
                continue
            match = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", result[0])
            if not match or set(match.group(1).split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(d)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["generate", "prove", "join", "all"])
    parser.add_argument("export", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--resume", action="store_true",
                        help="reuse checked files only from this same local run")
    args = parser.parse_args()
    grid, blocks = read(args.export)
    initial = args.stage in ("generate", "all")
    ctx = Replay(args.out, initial and not args.resume)
    for b in blocks:
        ctx.module(b.name, block_source(b), previous=not initial)
    if initial:
        ctx.record("generate")
    if args.stage == "generate":
        return
    ctx.helpers()
    counts, direct = Counter(), cases()
    for b in blocks:
        ctx.module(answer(b), proof_source(b, direct, counts), previous=args.stage == "join")
    print(counts, flush=True)
    if counts != Counter(cycle=108473, strict=79876, unary=261, direct=25):
        raise ValueError("unexpected evidence totals")
    if args.stage in ("prove", "all"):
        ctx.record("prove")
    if args.stage == "prove":
        return
    for (k, i), groups in grid.items():
        if any(groups):
            ctx.module(split_name(k, i), split_source(k, i, grid))
    ctx.module("Q120Rows", rows_source(grid))
    ctx.module("Q120Complete", (HERE / "Q120Complete.lean").read_text())
    ctx.audit()
    ctx.record("join")


if __name__ == "__main__":
    run()
