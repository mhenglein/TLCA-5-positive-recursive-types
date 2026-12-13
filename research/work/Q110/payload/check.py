"""Kernel replay for all sub-24 variations of the argument supplied to r."""
import argparse
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FORMAL = ROOT / "formal"
sys.path.insert(0, str(ROOT / "research/work/Q112/coverage"))
from certify_thirteen import certificate, lean_term
from signed_graph import term_graph, classify


def lam(body):
    return ("lam", body)


def app(fn, arg):
    return ("app", fn, arg)


def terms(n, depth):
    if n == 1:
        yield from range(depth)
    elif n > 1:
        for b in terms(n-1, depth+1):
            yield lam(b)
        for left in range(1, n-1):
            for f in terms(left, depth):
                for u in terms(n-1-left, depth):
                    yield app(f, u)


def subject(v):
    callback = lam(lam(app(1, lam(app(2, app(2, 1))))))
    return lam(app(lam(app(0, lam(app(0, v)))), callback))


BOT = "(.all .star (.var 0))"
X = "(.var 0)"


def arrow(a, b):
    return f"(.arr {a} {b})"


def derive(v, d):
    """Use a : bottom, f : P -> Y -> bottom and r : D -> X under generalization."""
    p = f"(.all .star {arrow(arrow(d, X), X)})"
    y = arrow(d, arrow(d, BOT))
    shared = arrow(p, arrow(y, BOT))

    def visit(t, ctx):
        if isinstance(t, int):
            return f"(.var {t})", ctx[t]
        if t[0] == "lam":
            body, result = visit(t[1], [BOT] + ctx)
            return f"(.lam {BOT} {body})", arrow(BOT, result)
        _, f, u = t
        arg, dom = visit(u, ctx)
        if not isinstance(f, int) and f[0] == "lam":
            body, result = visit(f[1], [dom] + ctx)
            return f"(.app (.lam {dom} {body}) {arg})", result
        fn, typ = visit(f, ctx)
        if typ == BOT:
            return f"(.app (.inst {fn} {arrow(dom, BOT)}) {arg})", BOT
        if typ == arrow(d, X) and dom in (BOT, d):
            if dom != d:
                arg = f"(.inst {arg} {d})"
            return f"(.app {fn} {arg})", X
        raise ValueError("no instance")

    payload, ty = visit(v, [arrow(d, X), shared, BOT])
    if ty != d:
        raise ValueError("payload has the wrong type")
    return payload


def strict(v):
    d = BOT
    for level in range(6):
        try:
            return level, derive(v, d)
        except ValueError:
            d = arrow(BOT, d)
    raise ValueError(f"unresolved subject {subject(v)}")


def generate():
    decls, rows = [], []
    negatives = 0
    for n in range(1, 6):
        for v in terms(n, 3):
            i = len(rows)
            term = subject(v)
            if classify(term_graph(term)[0])[0] == "negative_cycle":
                decls.append(certificate(i, term))
                proof = f"fun h => False.elim (e{i} h)"
                negatives += 1
            else:
                level, payload = strict(v)
                decls.append(f"private def c{i} : Certificate := {payload}")
                proof = f"fun _ => target {level} c{i} rfl"
            decls.append(f"private def row{i} : Row := ⟨{lean_term(v)}, {proof}⟩")
            rows.append(f"row{i}")
    print(f"{len(rows)} payloads, {negatives} source exclusions, {len(rows)-negatives} target proofs")
    decls.append("private def rows : List Row := [" + ", ".join(rows) + "]")
    template = (HERE / "Q110Payload.lean.in").read_text()
    return template.replace("-- INSERT_CHECKED_ROWS", "\n".join(decls))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="only emit the combined proof in a new file")
    args = parser.parse_args()
    source = generate()
    if args.emit:
        with args.emit.open("x") as stream:
            stream.write(source)
        return
    os.environ["LEAN_NUM_THREADS"] = "1"
    imports = re.findall(r"^import (\S+)", source, re.MULTILINE)
    subprocess.run(["lake", "build", *imports], cwd=FORMAL, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        path = root / "Q110Payload.lean"
        path.write_text(source)
        names = ["Problem5.Work.Q110Payload." + n for n in ("count", "uniform", "shorter", "minimum")]
        audit = "".join(f"#print axioms {n}\n" for n in names)
        prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                              text=True, cwd=FORMAL).strip())
        version = subprocess.check_output([prefix/"bin/lean", "--version"], text=True)
        if "version 4.33.1," not in version:
            raise ValueError("Use Lean 4.33.1")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, str(FORMAL / ".lake/build/lib/lean")]))
        subprocess.run([prefix/"bin/lean", "-DwarningAsError=true", path.name, "-o", "Q110Payload.olean"],
                       cwd=root, env=env, check=True)
        subprocess.run([prefix/"bin/leanchecker", "Q110Payload"], cwd=root, env=env, check=True)
        result = subprocess.check_output([prefix/"bin/lean", "--stdin"], input="import Q110Payload\n" + audit,
                                         text=True, cwd=root, env=env)
        print(result)
        if f"'{names[0]}' does not depend on any axioms" not in result:
            raise ValueError("Unexpected count axioms")
        standard = {"propext", "Quot.sound", "Classical.choice"}
        for name, expected in zip(names[1:], [{"propext"}, standard, standard], strict=True):
            found = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^]]*)\]", result)
            if not found or set(found[1].split(", ")) != expected:
                raise ValueError(f"Check axiom dependencies of {name}")


if __name__ == "__main__":
    main()
