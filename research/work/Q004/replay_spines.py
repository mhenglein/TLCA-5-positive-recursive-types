"""Print explicit System F proof terms for closed S/K spine witnesses."""

import argparse
import json
from pathlib import Path

from replay_target import as_tree
from spine_schemes import BOTTOM, spine, synth


def lean_derivations(witnesses):
    lines = [
        "import Problem5.Omega",
        "open Problem5 Problem5.Omega",
        "namespace Problem5.Work.SpineReplay",
        "private def s : Term := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))",
        "private def k : Term := .lam (.lam (.var 1))",
        "private abbrev bot := Ty.all .star (.var 0)",
        'local macro "proper" : term => `(by repeat first | exact HasKind.var rfl | apply HasKind.all | apply HasKind.arr)',
    ]
    terms = {}
    result_names = []

    def sk(t):
        return t.lower() if isinstance(t, str) else f"(.app {sk(t[0])} {sk(t[1])})"

    def mono(t, var):
        if isinstance(t, int):
            return var(t)
        if t == BOTTOM:
            return "bot"
        return f"(.arr {mono(t[0], var)} {mono(t[1], var)})"

    def scheme(s):
        count, body = s
        expr = mono(body, lambda i: f"(.var {count - 1 - i})")
        for _ in range(count):
            expr = f"(.all .star {expr})"
        return expr

    def make(tree, key):
        if (tree, key) in terms:
            return terms[(tree, key)]
        head, args = spine(tree)
        schemes, decls, uses, _, extra, _, names, uni = synth(tree)[key]
        children = [make(arg, sch) for arg, sch in zip(args, schemes)]
        size = 3 if head == "S" else 2
        given = min(size, len(args))

        def var(i, shift=0):
            return f"(.var {key[0] - 1 - names[i] + shift})" if i in names else "bot"

        def at(t):
            return mono(uni.norm(t), var)

        dc = "(" + "Kind.star :: " * key[0] + "d)"

        def kind(t):
            return f"(show HasKind {dc} {t} .star from proper)"

        def instantiate(p, arg, body):
            return f"(HasType.inst (k := .star) (b := {body}) (a := {arg}) {p} {kind(arg)})"

        def specialize(p, sch, params):
            count, expression = sch
            for done, value in enumerate(params):
                remaining = count - done

                def image(i):
                    if i < done:
                        return mono(uni.norm(params[i]), lambda v: var(v, remaining))
                    return f"(.var {count - 1 - i})"

                body = mono(expression, image)
                for _ in range(remaining - 1):
                    body = f"(.all .star {body})"
                p = instantiate(p, at(value), body)
            return p

        domains = [scheme(s) for s in schemes[:given]] + [at(t) for t in decls[given:]]

        ambient = "g"
        for _ in range(key[0]):
            ambient = f"(List.map (Ty.rename Nat.succ) {ambient})"
        local_ctx = "(" + " :: ".join([*reversed(domains), ambient]) + ")"

        def occurrence(record):
            i, a, params = record
            val = f"(HasType.var (g := {local_ctx}) (a := {domains[i]}) (i := {size - 1 - i}) (by rfl) {kind(domains[i])})"
            if i < given:
                val = specialize(val, schemes[i], params)
            elif decls[i] == BOTTOM:
                val = instantiate(val, at(a), "(.var 0)")
            return val

        def app(f, a):
            return f"(HasType.app {f} {a})"

        vals = [occurrence(record) for record in uses]
        body = (
            vals[0]
            if head == "K"
            else app(app(vals[0], vals[1]), app(vals[2], vals[3]))
        )
        for t in reversed(domains):
            body = f"(HasType.lam {kind(t)} {body})"
        for sub in children[:given]:
            body = app(body, sub)
        for sub, sch, (_, insts, _) in zip(children[given:], schemes[given:], extra):
            body = app(body, specialize(sub, sch, insts))
        for _ in range(key[0]):
            body = f"(HasType.gen {body})"
        name = f"typed{len(terms)}"
        terms[(tree, key)] = name
        lines.append(
            f"private theorem {name} {{d : List Kind}} {{g : List Ty}} : HasType d g {sk(tree)} {scheme(key)} :=\n  {body}"
        )
        return name

    for row in witnesses:
        tree = as_tree(row["tree"])
        choices = synth(tree)
        if not choices:
            raise ValueError(f"no synthesized certificate for {row['display']}")
        # Choose a short scheme. Each typing is for the same original pure tree.
        key = min(choices, key=lambda s: (len(str(s)), str(s)))
        lemma = make(tree, key)
        result_names.append((sk(tree), lemma))
    for subject, lemma in result_names:
        lines.append(
            f"example : Omega.Typable {subject} := ⟨[], [], _, by simp, {lemma}⟩"
        )
    lines.append("end Problem5.Work.SpineReplay")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", nargs="+", type=Path)
    args = parser.parse_args()
    rows = [
        json.loads(line) for p in args.witnesses for line in p.read_text().splitlines()
    ]
    print(lean_derivations(rows), end="")
