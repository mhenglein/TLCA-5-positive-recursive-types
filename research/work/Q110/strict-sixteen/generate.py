"""Emit batches for the fixed list of 1,435 graph-positive residuals at size 16."""
import argparse
import hashlib
import json
from pathlib import Path

from infer import prove, subjects

EXPECTED = "c7e43376a5efd8b52ca8e1a2cf9d1f677df533fa8186ceafb32dc2943d9e546b"
WIDTH = 128
DIRECT = {
    452: "Q119Iteration.externalParameter .outerLambda 2",
    482: "Q110StrictSixteen.external 1",
    1005: "Q119Iteration.sharedParameter .outerLambda 2",
    1024: "Q110StrictSixteen.internal 1",
    1046: "Q119Iteration.sharedIdentity .outerLambda 2",
    1050: "Q119Iteration.sharedIdentity .outerCall 2",
    1052: "Q110StrictSixteen.literal 1 0",
    1156: "Q110StrictSixteen.literal 0 1",
}


def raw(t):
    if type(t) is int:
        return f"(.var {t})"
    return "(." + t[0] + " " + " ".join(map(raw, t[1:])) + ")"


def batch(name, rows):
    terms = ",\n  ".join(raw(t) for t, _ in rows)
    proofs = ",\n  ".join(c for _, c in rows)
    return f"""import Problem5.Work.Q115SystemFCert

namespace Problem5.Work.{name}
open Omega Q115SystemFCert Q043ConsumerSets
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000000

private def ground : Ty := .all .star (.var 0)

def terms : List Term := [
  {terms}]

private def proofs : List Certificate := [
  {proofs}]

private theorem exactSubjects : proofs.map erase = terms := by rfl

private theorem accepted : proofs.all (fun c => (infer [] [] c).isSome) = true := by decide +kernel

theorem strict (h : m ∈ terms) : ∃ t, SystemF [] [] m t := by
  rw [← exactSubjects] at h
  obtain ⟨c,inside,rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp accepted c inside
  cases eq : infer [] [] c with
  | none => simp [eq] at ok
  | some t => exact ⟨t,inferSound eq⟩

end Problem5.Work.{name}
"""


def generate(source, out):
    ts = subjects(source)
    records = [json.dumps(t, separators=(",", ":")) + "\n" for t in ts]
    if len(ts) != 1435 or len(set(records)) != 1435 or hashlib.sha256(
            "".join(records).encode()).hexdigest() != EXPECTED:
        raise ValueError("Expected the ordered graph-positive 16-node residuals from C167")
    manifest = Path(__file__).with_name("subjects.jsonl").read_bytes()
    if "".join(records).encode() != manifest:
        raise ValueError("C167 export differs from the published manifest")
    ordered = ",\n  ".join(raw(json.loads(row)) for row in manifest.splitlines())
    strict = []
    for i, t in enumerate(ts):
        c = prove(t)
        if (c is None) != (i in DIRECT):
            raise ValueError(f"Unexpected proof search result at row {i}")
        if c is not None:
            strict.append((t, c))
    out.mkdir(parents=True, exist_ok=True)
    parts = []
    for i in range(0, len(strict), WIDTH):
        name = f"Q110StrictSixteenPart{i // WIDTH:02d}"
        parts.append(name)
        (out / (name + ".lean")).write_text(batch(name, strict[i:i+WIDTH]))
    header = "".join(f"import Problem5.Work.{p}\n" for p in parts)
    lists = parts[-1] + ".terms"
    for p in reversed(parts[:-1]):
        lists = f"({p}.terms ++ {lists})"
    proofs = "\n".join(f"  · exact {p}.strict h" for p in parts)
    rest = ",\n  ".join(raw(ts[i]) for i in DIRECT)
    cases = "\n".join("  · subst m; exact " + h for h in DIRECT.values())
    body = f"""{header}import Problem5.Work.Q110StrictSixteen

namespace Problem5.Work.Q110StrictSixteenTable
open Q043ConsumerSets

set_option maxRecDepth 100000
set_option maxHeartbeats 800000000
set_option Elab.async false

def terms : List Term := [
  {ordered}]

def strictTerms := {lists}

def directTerms : List Term := [
  {rest}]

def split := terms.zipIdx.partition (fun p => {list(DIRECT)}.contains p.2)

theorem partitionExact :
    (split.1.map Prod.fst, split.2.map Prod.fst) = (directTerms, strictTerms) := by rfl

theorem classified (h : m ∈ terms) : m ∈ strictTerms ∨ m ∈ directTerms := by
  have h' : m ∈ terms.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact h
  obtain ⟨p,inside,rfl⟩ := List.mem_map.mp h'
  have parts : p ∈ split.1 ∨ p ∈ split.2 := List.mem_partition.mp inside
  rcases parts with d | s
  · right
    rw [← show split.1.map Prod.fst = directTerms from congrArg Prod.fst partitionExact]
    exact List.mem_map_of_mem d
  · left
    rw [← show split.2.map Prod.fst = strictTerms from congrArg Prod.snd partitionExact]
    exact List.mem_map_of_mem s

theorem counts : strictTerms.length = 1427 ∧ directTerms.length = 8 := by decide +kernel

theorem strict (h : m ∈ strictTerms) : ∃ t, SystemF [] [] m t := by
  simp only [strictTerms, List.mem_append] at h
  rcases h with {" | ".join(["h"] * len(parts))}
{proofs}

theorem direct (h : m ∈ directTerms) : Omega.Typable m := by
  simp only [directTerms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {" | ".join(["h"] * len(DIRECT))}
{cases}

theorem typable (h : m ∈ terms) : Omega.Typable m := by
  rcases classified h with simple | other
  · obtain ⟨t,proof⟩ := strict simple
    exact ⟨[],[],t,by simp,embed proof⟩
  · exact direct other

end Problem5.Work.Q110StrictSixteenTable
"""
    (out / "Q110StrictSixteenTable.lean").write_text(body)
    return parts


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    generate(args.source, args.out)
