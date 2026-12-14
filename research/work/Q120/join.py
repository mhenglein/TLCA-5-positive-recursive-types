"""Join all checked pieces. Even a proposed empty piece needs a kernel equality."""
from partition import applied, header


def all_from(proofs):
    return "⟨" + ", ".join(proofs + ["trivial"]) + "⟩"


def split_name(k, i):
    return f"Q120Split{k:02d}_{i:02d}"


def split_source(k, i, grid):
    name = split_name(k, i)
    groups = grid[k, i]
    proofs = [["Q120Proof" + b[-4:] for b in names] for names in groups]
    code = header(name, ["Q120Parts"] + [p for group in proofs for p in group])
    parts = []
    for p, group in enumerate(proofs):
        passed = [a + ".checked" for a in group]
        proof = applied(passed, "appendDone") if group else f"(show Done {k} [] from Q120Kernel.nil)"
        code += f"""
private theorem part{p} : Done {k} (piece {k} {i} {p}) :=
  ofShape {proof} (by decide +kernel)
"""
        parts.append("part" + str(p))
    return code + f"""
theorem checked : Done {k} (bodies {k} {i}) :=
  conclude (n := {len(parts)}) (by decide +kernel) {all_from(parts)}

end Problem5.Work.{name}
"""


def rows_source(grid):
    """Decide the trivially empty splits here, after checking the actual generator."""
    name = "Q120Rows"
    imports = ["Q120Parts"] + [split_name(k, i) for (k, i), groups in grid.items() if any(groups)]
    code = header(name, imports)
    for k in range(11):
        splits = []
        for i in range(16):
            if any(grid[k, i]):
                splits.append(split_name(k, i) + ".checked")
            else:
                part = f"empty{k:02d}_{i:02d}"
                code += f"""
private theorem {part} : Done {k} (bodies {k} {i}) :=
  ofShape (show Done {k} [] from Q120Kernel.nil) (by decide +kernel)
"""
                splits.append(part)
        code += f"\nprivate theorem row{k} : Row {k} := {all_from(splits)}\n"
    rows = all_from([f"row{k}" for k in range(11)])
    return code + f"""
theorem rows : Q115BucketProof.AllFrom Row 0 11 := {rows}

end Problem5.Work.{name}
"""
