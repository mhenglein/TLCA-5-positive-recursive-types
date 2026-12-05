"""Generate and kernel-check strict System F certificates for unlinked term graphs."""

import argparse
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import sys

WORK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORK / "Q045"))
from check_controls import app, controls, lam, least_set, literal, raw_lean, term_graph


def proof(term, graph, root, producers, calls):
    """Reconstruct syntax incidence from the labels. Lean checks the full witness."""
    def freeze(t):
        return t if isinstance(t, int) else tuple(freeze(v) if not isinstance(v, str) else v for v in t)

    @lru_cache(maxsize=None)
    def at(t, ctx, v):
        if isinstance(t, int):
            return "(.var rfl)" if t < len(ctx) and ctx[t] == v else None
        if t[0] == "lam":
            if v not in producers or graph[v] is None:
                return None
            a, b = graph[v]
            body = at(t[1], (a,) + ctx, b)
            return f"(.lam (a := {a}) (b := {b}) rfl rfl {body})" if body else None
        for h in sorted(calls):
            a, b = graph[h]
            if b == v:
                fn = at(t[1], ctx, h)
                arg = at(t[2], ctx, a) if fn else None
                if arg:
                    return f"(.app (v := {h}) (a := {a}) rfl rfl {fn} {arg})"
        return None

    witness = at(freeze(term), (), root)
    if witness is None:
        raise ValueError("The classes do not certify literal incidence in the empty context.")
    return witness


def program(term):
    graph, root, prod, calls = term_graph(term)
    selected, conflicts = least_set(graph, prod, calls)
    low = set()
    for head in conflicts:
        j = graph[head][0]
        while j not in low:
            low.add(j)
            if graph[j] is None:
                break
            j = graph[j][1]
    if low.intersection(conflicts):
        return None, len(conflicts)

    def bits(xs):
        return "[" + ",".join("true" if i in xs else "false" for i in range(len(graph))) + "]"

    edge_table = "[" + ",".join("none" if pair is None else f"some ({pair[0]},{pair[1]})" for pair in graph) + "]"
    prf = proof(term, graph, root, prod, calls)
    code = f"""import Problem5.Work.Q062CheckedCut
open Problem5 Problem5.Work Q043ConsumerSets
private abbrev V := Fin {len(graph)}
private def edges (i : V) : Option (V × V) := ({edge_table} : List (Option (V × V)))[i.val]?.join
private def prod (i : V) : Bool := ({bits(prod)} : List Bool)[i.val]?.getD false
private def use (i : V) : Bool := ({bits(calls)} : List Bool)[i.val]?.getD false
private def sel (i : V) : Bool := ({bits(selected)} : List Bool)[i.val]?.getD false
private def low (i : V) : Bool := ({bits(low)} : List Bool)[i.val]?.getD false
private def subject : Term := {raw_lean(term)}
private theorem incidence : Incidence edges (fun v => prod v) (fun v => use v) [] subject {root} := {prf}
private theorem bitsCheck : ∀ v, Q062CheckedCut.checkVertex edges prod use sel low v = true := by decide
example : ∃ t, Proper [] t ∧ SystemF [] [] subject t := Q062CheckedCut.certificate incidence bitsCheck
"""
    return code, len(conflicts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--term", help='Closed de Bruijn JSON, e.g. ["lam",0]. Prints its Lean proof.')
    args = parser.parse_args()
    if args.term:
        cases = [("input", json.loads(args.term))]
    else:
        inner = lam("x", app("j", app("f", lam("z", "x")), app("x", "w")))
        uniform = literal(lam("f q j w", app("j", app("q", "f"), app("q", inner))))
        cases = [(name, term) for name, term, _ in controls()] + [("UniformInput", uniform), ("Identity", ("lam", 0))]
    for name, term in cases:
        code, conflicts = program(term)
        if code is None:
            print(f"{name}: linked conflicts; this certificate does not apply.", file=sys.stderr)
            if args.term:
                return 2
            raise ValueError("An acceptance control has a conflict link.")
        subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True, check=True,
                       cwd=WORK.parents[1] / "formal")
        if args.term:
            print(code, end="")
        else:
            print(f"{name}: kernel checked, {conflicts} conflicts.")
    if not args.term:
        two = lam("f x", app("f", app("f", "x")))
        two_two_k = literal(app(two, two, lam("x z", "x")))
        code, conflicts = program(two_two_k)
        if code is not None or conflicts != 4:
            raise ValueError("22K must be outside the unlinked certificate.")
        print("22K: four conflicts, linked, outside this certificate.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
