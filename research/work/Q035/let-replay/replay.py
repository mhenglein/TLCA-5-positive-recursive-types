"""Infer evidence for literal observer bodies with let-polymorphic redexes."""

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "research/work/Q004"))
from spine_schemes import NoTyping, Unify

PIN = "a4df351bcc45c38dfb878754db4ca0006b3dc912"
DATA = "research/work/Q034/results/sites-through-17.jsonl"


def unmark(term, index=0):
    if type(term) is int:
        if term == index:
            raise ValueError("bare marker occurrence")
        return term - int(term > index)
    if term[0] == "lam":
        return ("lam", unmark(term[1], index + 1))
    if term[0] != "app":
        raise ValueError("unknown term constructor")
    if term[1] == index:
        return ("mark", unmark(term[2], index))
    return ("app", unmark(term[1], index), unmark(term[2], index))


@dataclass(frozen=True)
class Scheme:
    params: tuple
    body: object


def replace(t, substitution):
    if type(t) is int:
        return substitution.get(t, t)
    return tuple(replace(v, substitution) for v in t)


class Inference(Unify):
    def __init__(self):
        super().__init__()
        self.lets = []

    def generalize(self, t, env):
        free = self.vars(self.norm(t))
        for scheme in env:
            free -= self.vars(self.norm(scheme.body)) - set(scheme.params)
        return Scheme(tuple(sorted(free)), self.norm(t))

    def infer(self, e, env=()):
        if type(e) is int:
            if not 0 <= e < len(env):
                raise ValueError(f"variable {e} outside the unmarked environment")
            scheme = env[e]
            args = {p: self.fresh() for p in scheme.params}
            proof = ("var", e)
            for arg in args.values():
                proof = ("inst", proof, arg)
            return replace(self.norm(scheme.body), args), proof
        if e[0] == "mark":
            t, child = self.infer(e[1], env)
            return t, ("mark", child)
        if e[0] == "lam":
            domain = self.fresh()
            decl = Scheme((), domain)
            t, body = self.infer(e[1], (decl,) + env)
            return (domain, t), ("lam", decl, body)
        _, fn, arg = e
        bare = fn
        marks = 0
        while not isinstance(bare, int) and bare[0] == "mark":
            marks += 1
            bare = bare[1]
        if not isinstance(bare, int) and bare[0] == "lam":
            t, supplied = self.infer(arg, env)
            scheme = self.generalize(t, env)
            self.lets.append(scheme)
            out, body = self.infer(bare[1], (scheme,) + env)
            abstraction = ("lam", scheme, body)
            for _ in range(marks):
                abstraction = ("mark", abstraction)
            return out, ("app", abstraction, ("generalize", scheme.params, supplied))
        tf, left = self.infer(fn, env)
        ta, right = self.infer(arg, env)
        return self.app(tf, ta), ("app", left, right)


def inputs(path=None):
    data = path.read_text() if path else subprocess.check_output(
        ["git", "show", f"{PIN}:{DATA}"], cwd=ROOT, text=True)
    for line in data.splitlines():
        row = json.loads(line)
        for index, term in enumerate(row["remaining"], 1):
            yield f"S{row['size']}-{index:02d}", term


def render_raw(t):
    if type(t) is int:
        return f"(.var {t})"
    if t[0] == "lam":
        return f"(.lam {render_raw(t[1])})"
    return f"(.app {render_raw(t[1])} {render_raw(t[2])})"


def render_evidence(proof, run):
    # Variables generalized at an enclosing let refer to its fresh constructor
    # binders. All others can share the single ambient proper type variable.
    def mono(t, scope):
        t = run.norm(t)
        if type(t) is int:
            return f"(.var {scope.index(t) if t in scope else len(scope)})"
        return f"(.arr {mono(t[0], scope)} {mono(t[1], scope)})"

    def render(p, scope):
        op = p[0]
        if op == "var":
            return f"(.var {p[1]})"
        if op == "mark":
            return f"(.mark {render(p[1], scope)})"
        if op == "lam":
            decl, body = p[1:]
            ty = mono(decl.body, decl.params[::-1] + scope)
            for _ in decl.params:
                ty = f"(.all .star {ty})"
            return f"(.lam {ty} {render(body, scope)})"
        if op == "generalize":
            params, expr = p[1:]
            body = render(expr, params[::-1] + scope)
            for _ in params:
                body = f"(.gen {body})"
            return body
        if op == "inst":
            return f"(.inst {render(p[1], scope)} {mono(p[2], scope)})"
        if op == "app":
            return f"(.app {render(p[1], scope)} {render(p[2], scope)})"
        raise ValueError(op)

    return render(proof, ())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="JSONL using the coordinator's remaining lists")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", action="store_true", help="print the inferred Lean table")
    mode.add_argument("--check", action="store_true", help="compare against the committed Lean table")
    args = parser.parse_args()
    rows = []
    failures = []
    widths = Counter()
    for key, operand in inputs(args.input):
        if operand[0] != "lam":
            raise ValueError(f"{key} is not a marker abstraction")
        run = Inference()
        try:
            _, proof = run.infer(unmark(operand[1]))
        except NoTyping:
            failures.append(key)
            continue
        widths[tuple(len(s.params) for s in run.lets)] += 1
        rows.append(f"  -- {key}\n  ({render_raw(operand)},\n   {render_evidence(proof, run)})")
    if args.input is None and len(rows) + len(failures) != 35:
        raise ValueError("expected 35 residuals at the pinned revision")
    if not rows and not failures:
        raise ValueError("input has no residual terms")
    table = "private def rows : List (Term × Evidence) := [\n" + ",\n".join(rows) + "\n]"
    if args.emit:
        print(table)
    if args.check:
        module = ROOT / "formal/Problem5/Work/Q035LetReplay.lean"
        text = module.read_text()
        recorded = text.split("-- BEGIN REPLAY TABLE\n", 1)[1].split("\n-- END REPLAY TABLE", 1)[0]
        if table != recorded:
            raise SystemExit("reconstructed rows differ from the committed table")
    print(f"inferred {len(rows)}/{len(rows)+len(failures)}; let quantifier counts {dict(widths)}",
          file=sys.stderr)
    if failures:
        print("UNKNOWN: " + ", ".join(failures), file=sys.stderr)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
