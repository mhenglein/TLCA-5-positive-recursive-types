"""Generate the untrusted proof proposals and check every case with Q120Hints."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

from explore import CLIENT, CONTROL, words, search, parse

HERE = Path(__file__).resolve().parent
FAST = HERE.parent / "simplification"
sys.path.insert(0, str(FAST))
from partition import render, applied, joined
from stream import encode, compact, equations
from bench import Bench, FORMAL

NS = "Q120Identity19"


@cache
def shapes(n):
    if n == 1:
        return ("v",)
    return tuple(["L"+s for s in shapes(n-1)] +
                 ["A"+f+u for i in range(1, n-1)
                  for f in shapes(i) for u in shapes(n-1-i)])


def census():
    args = words(11)
    if len(set(args)) != len(args) or any(len(w) != 11 for w in args):
        raise ValueError("duplicate or wrong size")
    if search(CONTROL) != "unknown" or len(CLIENT + CONTROL) != 20:
        raise ValueError("lost C182")
    counts = Counter()
    direct = []
    for w in args:
        case = search(w)
        counts[case] += 1
        if case == "unknown":
            direct.append(w)
    print(len(args), "arguments", dict(counts), sha256("".join(args).encode()).hexdigest())
    print("C182 retained. Reserved for separate proof:", direct, flush=True)
    if counts != Counter(cycle=21800, strict=9103, unary=151, unknown=38):
        raise ValueError("unexpected split")
    return args, direct


def batches(args, direct):
    # Different traversal for the kernel. Keep even shapes with no closed fillings.
    table = defaultdict(list)
    marked = {compact(parse(CLIENT + w)) for w in direct}
    for w in args:
        table["".join(c if c.isupper() else "v" for c in w)].append(w)
    bag = Counter()
    ss, hs = [], []
    for s in shapes(11):
        group = table.pop(s, [])
        if ss and (len(hs) + len(group) > 260 or len(ss) >= 180):
            yield ss, hs
            ss, hs = [], []
        ss.append(s)
        for w in group:
            # The existing proposer uses a 36-slot array. Check all live indices.
            if max(max(e) for e in equations(CLIENT+w)) >= 36:
                raise ValueError(w)
            hint = encode(CLIENT+w, marked)
            bag[hint[0]] += 1
            hs.append(hint)
    yield ss, hs
    if table or bag != Counter(N=21800, S=9103, U=151, D=38):
        raise ValueError(bag)
    print("Stream", dict(bag), "shapes", len(shapes(11)), flush=True)


def header(imports):
    return "".join(f"import Problem5.Work.{m}\n" for m in imports) + f"""
namespace Problem5.Work.{NS}
open Q115ShapeTyping Q120Hints
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 300000000
"""


def end():
    return f"\nend Problem5.Work.{NS}\n"


def sources(args, direct):
    yield "Reserved", header(["Scope"]) + """
def reserved : List Term := [
  """ + ",\n  ".join(map(render, direct)) + "]\n" + end()
    rows = list(batches(args, direct))
    groups = []
    for start in range(0, len(rows), 12):
        name = f"Group{start:03}"
        code = header(["Reserved"])
        lists, proofs = [], []
        for i, (ss, hs) in enumerate(rows[start:start+12], start):
            code += f"""
private def p{i} : List Shape := patterns% "{''.join(ss)}"
private noncomputable def h{i} : List Hint := hints% "{' '.join(hs)}"
private theorem b{i} : Done reserved p{i} :=
  batch (hs := h{i}) (by decide +kernel)
"""
            lists.append(f"p{i}")
            proofs.append(f"b{i}")
        groups.append(name)
        code += f"""
def s{name} := {joined(lists)}
theorem b{name} : Done reserved s{name} := {applied(proofs, 'combine')}
"""
        yield name, code + end()
    yield "Coverage", header(groups) + f"""
def census := {joined(['s'+n for n in groups])}
theorem covered : Done reserved census := {applied(['b'+n for n in groups], 'combine')}
theorem exactShapes : patterns = census := by decide +kernel
""" + end()


def compare(bench, args):
    command = [bench.lean, "--run", HERE / "Compare.lean"]
    printed = subprocess.check_output(command, cwd=bench.out, env=bench.env, text=True, timeout=180)
    if printed.splitlines() != [CLIENT+CONTROL] + [CLIENT+w for w in args]:
        raise ValueError("independent traversal disagrees with Lean on a literal subject")
    print("Lean termsAt agrees on C182 and every subject", flush=True)


def audit(bench):
    names = ["size", "closed", "control", "batch", "combine", "finish", "covered",
             "exactShapes", "reservedTyped", "noSeparator", "named", "atNineteen"]
    source = "import Problem5.Work.Result\n"
    source += "".join(f"#check Problem5.Work.{NS}.{n}\n#print axioms Problem5.Work.{NS}.{n}\n"
                      for n in names)
    report = subprocess.check_output([bench.lean, "--stdin"], input=source, text=True,
                                     cwd=bench.out, env=bench.env, timeout=180)
    (bench.out / "axioms.log").write_text(report)
    print(report)
    for name in names:
        key = f"'Problem5.Work.{NS}.{name}' "
        rows = [s[len(key):] for s in report.splitlines() if s.startswith(key)]
        if len(rows) != 1:
            raise ValueError(name)
        if rows[0] == "does not depend on any axioms":
            deps = set()
        else:
            match = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", rows[0])
            if not match:
                raise ValueError(rows)
            deps = set(match[1].split(", "))
        expected = {"size": set(), "closed": set(), "exactShapes": set(),
                    "combine": {"propext"}, "control": {"propext", "Quot.sound"},
                    "finish": {"propext", "Quot.sound"}}
        if deps != expected.get(name, {"propext", "Classical.choice", "Quot.sound"}):
            raise ValueError(rows)


def run(out):
    os.environ["LEAN_NUM_THREADS"] = "1"
    args, direct = census()
    subprocess.run(["lake", "build", "Problem5.Work.Q120Hints", "Problem5.Work.Q110DoubleBound",
                    "Problem5.Work.Q120NamesSource"],
                   cwd=FORMAL, check=True, timeout=1800)
    b = Bench(out)
    for name in ("Q120Stream", "Q120Data", "Scope"):
        b.module(name, ((HERE if name == "Scope" else FAST) / (name+".lean")).read_text())
    compare(b, args)
    for name, code in sources(args, direct):
        b.module(name, code)
    for name in ("Rows", "Result"):
        b.module(name, (HERE / (name+".lean")).read_text())
    audit(b)
    subprocess.run([b.kernel, "--fresh", "-v", "Problem5.Work.Result"], cwd=b.out,
                   env=b.env, check=True, timeout=1800)
    print("Fresh kernel replay PASS")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
