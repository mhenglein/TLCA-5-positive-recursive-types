"""Replay one exact size-17 table at a time outside the source tree."""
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
sys.path[:0] = [str(HERE.parent / "strict-sixteen"), str(HERE.parents[1] / "Q118/negative-replay")]
from generate import WIDTH, batch, raw
from infer import prove
import certify_fifteen as source

TARGET = "Q110TargetSeventeen"
NEG = "Q110NegativeSeventeen"
DIGEST = {
    TARGET: (7297, "978178f8a85e4ebb7b58149f6f5f5a6b1170f9dd3e5433d4b956e100681ca87a"),
    NEG: (27206, "7a6c52dfaddd92e9bad7e86185a2b641494491c7a380d0760f2468a25cbcd240"),
}
BASIC = {"propext", "Quot.sound"}
STANDARD = BASIC | {"Classical.choice"}
AUDIT = {
    TARGET: dict(partitionExact=set(), classified=BASIC, counts=set(), strict=BASIC, typable=BASIC),
    NEG: dict(negativeCases_exact=STANDARD, negativeCases_length=STANDARD, excludedAll=STANDARD,
              negativeSound=STANDARD, negativeIn_mem=BASIC, negative_iff_mem=STANDARD, negativeFirst=STANDARD),
}


def size(t, depth=0):
    if type(t) is int and 0 <= t < depth:
        return 1
    if type(t) is list and len(t) == 2 and t[0] == "lam":
        return 1 + size(t[1], depth + 1)
    if type(t) is list and len(t) == 3 and t[0] == "app":
        return 1 + size(t[1], depth) + size(t[2], depth)
    raise ValueError("malformed or open term")


def read(path, module):
    verdict = "positive_recursive" if module == TARGET else "negative_cycle"
    rows = []
    full = hashlib.sha256()
    seen = set()
    for line in path.read_text().splitlines():
        r = json.loads(line)
        tag, t = r["verdict"], r["term"]
        key = json.dumps(t, separators=(",", ":"))
        if tag not in ("positive_recursive", "negative_cycle") or size(t) != 17 or key in seen:
            raise ValueError("unexpected verdict, size or duplicate")
        seen.add(key)
        full.update((json.dumps([tag, t], separators=(",", ":")) + "\n").encode())
        if tag == verdict:
            rows.append(r)
    if full.hexdigest() != "3bbeb5b90de745e67137820cf2a8d06333d79d638e7c59a224d29f31d4aa559b":
        raise ValueError("unexpected global export order")
    lines = [json.dumps(r["term"], separators=(",", ":")) + "\n" for r in rows]
    if len(set(lines)) != len(lines) or (len(lines), hashlib.sha256("".join(lines).encode()).hexdigest()) != DIGEST[module]:
        raise ValueError("Expected the exact ordered scan subjects for " + module)
    return rows


def negative(rows):
    width = (len(rows) + source.PART_COUNT - 1) // source.PART_COUNT
    lengths = []

    def adapt(code):
        return code.replace(source.AGGREGATE, NEG).replace("size-15", "size-17").replace(
            "Q118/negative-replay/certify_fifteen.py", "Q110/tables-seventeen/replay.py")

    for i in range(source.PART_COUNT):
        start = i * width
        part = rows[start:start+width]
        yield f"{NEG}Part{i:02d}", adapt(source.part_source(i, start, part))
        lengths.append(len(part))
    if min(lengths) < 1 or sum(lengths) != len(rows):
        raise ValueError("incorrect split")
    yield NEG, adapt(source.aggregate_source(lengths))


def target(rows):
    ts = [r["term"] for r in rows]
    indices, strict = [], []
    for i, t in enumerate(ts):
        c = prove(t)
        if c is None:
            indices.append(i)
        else:
            strict.append((t, c))
    manifest = (HERE.parent / "unary/subjects.jsonl").read_text().splitlines()
    if len(strict) != 7241 or [ts[i] for i in indices] != list(map(json.loads, manifest)):
        raise ValueError("unexpected strict search or unary subjects")
    parts = []
    for i in range(0, len(strict), WIDTH):
        name = f"{TARGET}Part{i // WIDTH:02d}"
        parts.append(name)
        yield name, batch(name, strict[i:i+WIDTH])
    imports = "".join(f"import Problem5.Work.{p}\n" for p in parts)
    terms = ",\n  ".join(map(raw, ts))
    lists = " ++ (".join(p + ".terms" for p in parts) + ")" * (len(parts)-1)
    proofs = "\n".join(f"  · exact {p}.strict h" for p in parts)
    yield TARGET, f"""{imports}import Problem5.Work.Q110UnaryTable

namespace Problem5.Work.{TARGET}
open Q043ConsumerSets
set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

def terms : List Term := [
  {terms}]

def strictTerms := {lists}
def split := terms.zipIdx.partition (fun p => {indices}.contains p.2)

theorem partitionExact :
    (split.1.map Prod.fst, split.2.map Prod.fst) = (Q110UnaryTable.subjects, strictTerms) := by rfl

theorem counts : strictTerms.length = 7241 ∧ Q110UnaryTable.subjects.length = 56 := by decide +kernel

theorem classified (h : m ∈ terms) : m ∈ strictTerms ∨ m ∈ Q110UnaryTable.subjects := by
  have h' : m ∈ terms.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact h
  obtain ⟨p,inside,rfl⟩ := List.mem_map.mp h'
  have parts : p ∈ split.1 ∨ p ∈ split.2 := List.mem_partition.mp inside
  rcases parts with d | s
  · right
    rw [← show split.1.map Prod.fst = Q110UnaryTable.subjects from congrArg Prod.fst partitionExact]
    exact List.mem_map_of_mem d
  · left
    rw [← show split.2.map Prod.fst = strictTerms from congrArg Prod.snd partitionExact]
    exact List.mem_map_of_mem s

theorem strict (h : m ∈ strictTerms) : ∃ t, SystemF [] [] m t := by
  simp only [strictTerms, List.mem_append] at h
  rcases h with {" | ".join(["h"] * len(parts))}
{proofs}

theorem typable (h : m ∈ terms) : Omega.Typable m := by
  rcases classified h with simple | other
  · obtain ⟨t,proof⟩ := strict simple
    exact ⟨[],[],t,by simp,embed proof⟩
  · exact Q110UnaryTable.allTyped m other

end Problem5.Work.{TARGET}
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("side", choices=["target", "negative"])
    p.add_argument("export", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    out = args.out.resolve()
    if out.exists() or out.is_relative_to(ROOT):
        p.error("use a new directory outside the repository")
    module = TARGET if args.side == "target" else NEG
    rows = read(args.export, module)
    src = out / "src/Problem5/Work"
    src.mkdir(parents=True)
    names = []
    for name, code in (target if module == TARGET else negative)(rows):
        if any(word in code for word in ["sorry", "native_decide", "axiom", "Q118Negative"]):
            raise ValueError(name)
        (src / (name + ".lean")).write_text(code)
        names.append(name)
    deps = ["Q110Unary", "Q110UnaryTable", "Q115SystemFCert"] if module == TARGET else ["Q112GraphThirteen"]
    os.environ["LEAN_NUM_THREADS"] = "1"
    subprocess.run(["lake", "build", *("Problem5.Work." + dep for dep in deps)], cwd=FORMAL, check=True)
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                         text=True, cwd=FORMAL).strip())
    lean, checker = prefix / "bin/lean", prefix / "bin/leanchecker"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(version)
    lib = out / "lib"
    shutil.copytree(FORMAL / ".lake/build/lib/lean", lib)
    env = dict(os.environ, LEAN_PATH=str(lib))
    for name in deps + names:
        if name in names:
            subprocess.run([lean, "-DwarningAsError=true", src / (name + ".lean"),
                            "-o", lib / "Problem5/Work" / (name + ".olean")],
                           cwd=out / "src", env=env, check=True, timeout=1200)
        subprocess.run([checker, "Problem5.Work." + name], cwd=out, env=env, check=True, timeout=1200)
        print("Kernel PASS", name, flush=True)
    audit = AUDIT[module]
    code = f"import Problem5.Work.{module}\n" + "".join(
        f"#print axioms Problem5.Work.{module}.{name}\n" for name in audit)
    report = subprocess.check_output([lean, "--stdin"], input=code, cwd=out, env=env,
                                     text=True, timeout=900)
    (out / "axioms.log").write_text(report)
    for name, depset in audit.items():
        prefix = f"'Problem5.Work.{module}.{name}' "
        if not depset and prefix + "does not depend on any axioms" in report:
            continue
        match = re.search(re.escape(prefix) + r"depends on axioms: \[([^\]]*)\]", report)
        if not match or set(match.group(1).split(", ")) != depset:
            raise ValueError(name)
    receipt = dict(status="PASS", lean_version=version, modules=names,
                   subjects_sha256=DIGEST[module][1], audit=list(audit))
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("PASS", module, len(names), "modules and", len(audit), "axiom sets")


if __name__ == "__main__":
    main()
