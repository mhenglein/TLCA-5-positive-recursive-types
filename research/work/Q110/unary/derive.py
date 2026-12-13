"""Search only for proof trees of Q110Unary.Derive. Lean checks the trees."""
import json
from pathlib import Path
import sys

PLAIN = "plain"
UNIFORM = "uniform"


def proofs(t, ctx=()):
    if type(t) is int:
        return {ctx[t]: f"(.var (r := {role(ctx[t])}) rfl)"}
    f = t[1]
    out = {}
    if t[0] == "lam":
        for r, p in proofs(f, (UNIFORM,) + ctx).items():
            out.setdefault(PLAIN, f"(.lam {p})")
            out[("shared", r)] = f"(.shared {p})"
        for p in proofs(f, (PLAIN,) + ctx).values():
            out[UNIFORM] = f"(.uniform {p})"
            break
        return out
    assert t[0] == "app"
    args = proofs(t[2], ctx)
    if not args:
        return out
    if type(f) is list and f[0] == "lam":
        for s, a in args.items():
            for r, p in proofs(f[1], (s,) + ctx).items():
                out.setdefault(r, f"(.bind {a} {p})")
    for s, p in proofs(f, ctx).items():
        if s == UNIFORM:
            out.setdefault(PLAIN, f"(.call {p} {next(iter(args.values()))})")
        if type(s) is tuple and UNIFORM in args:
            out.setdefault(s[1], f"(.feed {p} {args[UNIFORM]})")
    return out


def role(r):
    return f"(.shared {role(r[1])})" if type(r) is tuple else "." + r


def term(t):
    if type(t) is int:
        return f"(.var {t})"
    return "(." + t[0] + " " + " ".join(map(term, t[1:])) + ")"


def generate(subjects):
    yield "import Problem5.Work.Q110Unary\n\nnamespace Problem5.Work.Q110UnaryTable\nopen Q110Unary\n"
    yield "def subjects : List Term := [\n  " + ",\n  ".join(map(term, subjects)) + "]\n"
    yield "theorem allTyped : ∀ m ∈ subjects, Omega.Typable m := by"
    yield "  unfold subjects"
    for m in subjects:
        p = next(iter(proofs(m).values()))
        yield "  refine List.forall_mem_cons.mpr ⟨sound " + p + ", ?_⟩"
    yield "  simp\n\nend Problem5.Work.Q110UnaryTable"


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    subjects = list(map(json.loads, (here / "subjects.jsonl").read_text().splitlines()))
    if len(subjects) != 56:
        raise ValueError("expected exactly 56 inputs")
    with Path(sys.argv[1]).open("x") as output:
        for line in generate(subjects):
            print(line, file=output)
