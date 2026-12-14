"""Generate and kernel-check the common 30,985-term target table, one job at a time."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from compare import compare
from prepare import OLD, prove, proofs
from generate import raw

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FORMAL = ROOT / "formal"
NAME = "Q120Targets"
DIGEST = "03e2d4aa3032705e585dd81cb6f997c45162d842d90f50aa7f0522c675b89806"
WIDTH = 96
GROUP = 5


def evidence(term, direct):
    t = json.loads(term)
    if term in direct:
        return ".direct"
    c = prove(t)
    if c is not None:
        return ".strict " + c
    if not proofs(t):
        raise ValueError("missing evidence " + term)
    return ".unary"


def join(rows):
    if len(rows) == 1:
        return rows[0]
    n = len(rows) // 2
    a, x = join(rows[:n])
    b, y = join(rows[n:])
    return f"({a} ++ {b})", f"(appendSolved {x} {y})"


def module(name, imports, body, rows, final=False):
    terms, proof = join(rows)
    text = "".join(f"import Problem5.Work.{p}\n" for p in imports)
    text += f"""
namespace Problem5.Work.{name}
open Q120Check Omega
set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

{body}
def subjects : List Term := {terms}

theorem solved : Solved subjects := {proof}
"""
    if final:
        text += """
theorem count : subjects.length = 30985 := by decide +kernel

theorem exactCases (mem : m ∈ subjects) :
    Q120Pair.IsAnswer m ↔ m = Q110Minimum.witness ∨ m = Q120Pair.second := by
  constructor
  · intro h
    exact (solved m mem).resolve_right h.2.2.2
  · rintro (rfl | rfl)
    · exact Q120Pair.pair.1
    · exact Q120Pair.pair.2.1
"""
    return text + f"\nend Problem5.Work.{name}\n"


def generate(terms):
    if sha256("".join(t+"\n" for t in terms).encode()).hexdigest() != DIGEST:
        raise ValueError("unexpected subject list")
    direct = set((OLD / "residual18/subjects.jsonl").read_text().splitlines())
    parts = []
    for start in range(0, len(terms), WIDTH * GROUP):
        name = NAME + f"Part{len(parts):03d}"
        body = "private def ground : Ty := .all .star (.var 0)\n"
        rows = []
        group = terms[start:start + WIDTH * GROUP]
        for i in range(0, len(group), WIDTH):
            j = i // WIDTH
            chunk = group[i:i + WIDTH]
            lines = [raw(json.loads(t)) for t in chunk]
            pairs = [f"({m}, {evidence(t, direct)})" for t, m in zip(chunk, lines)]
            body += f"\ndef list{j} : List Term := [\n  " + ",\n  ".join(lines) + "]\n"
            body += f"private def data{j} : List (Term × Evidence) := [\n  " + ",\n  ".join(pairs) + "]\n"
            body += f"""
private theorem batch{j} : Solved list{j} :=
  solveTargets (entries := data{j}) rfl (by decide +kernel)
"""
            rows.append((f"list{j}", f"batch{j}"))
        yield name, module(name, ["Q120Check"], body, rows)
        parts.append(name)
    yield NAME, module(NAME, parts, "", [(p+".subjects", p+".solved") for p in parts], True)


def run(raw_path, independent, out):
    out = out.resolve()
    if out.exists():
        raise ValueError("use a fresh output path")
    terms = compare(18, raw_path, independent)
    src = out / "src/Problem5/Work"
    lib = out / "lib/Problem5/Work"
    src.mkdir(parents=True)
    os.environ["LEAN_NUM_THREADS"] = "1"
    subprocess.run(["lake", "build", "Problem5.Work.Q120Check"], cwd=FORMAL, check=True)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=FORMAL, text=True).strip())
    lean, kernel = prefix / "bin/lean", prefix / "bin/leanchecker"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(version)
    shutil.copytree(FORMAL / ".lake/build/lib/lean", out / "lib")
    env = dict(os.environ, LEAN_PATH=str(out / "lib"),
               PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"])
    digest, modules = sha256(), []
    for name, code in generate(terms):
        path = src / (name + ".lean")
        path.write_text(code)
        digest.update(path.name.encode() + b"\0" + path.read_bytes())
        subprocess.run([lean, "-DwarningAsError=true", path, "-o", lib / (name+".olean")],
                       cwd=out / "src", env=env, check=True, timeout=900)
        subprocess.run([kernel, "Problem5.Work."+name], cwd=out, env=env, check=True, timeout=900)
        print("Kernel PASS", name, flush=True)
        modules.append(name)
    ns = "Problem5.Work." + NAME
    code = f"import {ns}\n" + "".join(f"#check {ns}.{d}\n#print axioms {ns}.{d}\n"
                                      for d in ("count", "solved", "exactCases"))
    report = subprocess.check_output([lean, "--stdin"], input=code, text=True, env=env, cwd=out)
    (out / "axioms.log").write_text(report)
    for d in ("count", "solved", "exactCases"):
        line = re.search(re.escape(f"'{ns}.{d}' ") + r"([^\n]+)", report)
        if line is None:
            raise ValueError(report)
        axioms = line.group(1)
        if axioms == "does not depend on any axioms":
            continue
        found = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", axioms)
        if not found or not set(found.group(1).split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(report)
    receipt = dict(lean=version, terms_sha256=DIGEST, sources_sha256=digest.hexdigest(),
                   modules=modules, status="PASS")
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(report, digest.hexdigest())


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))
