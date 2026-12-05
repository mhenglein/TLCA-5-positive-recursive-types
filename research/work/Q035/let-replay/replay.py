"""Infer evidence for literal observer bodies with let-polymorphic redexes."""

import argparse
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
        for index, term in enumerate(row.get("remaining", []), 1):
            yield f"S{row['size']}-{index:02d}", term


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="JSONL using the coordinator's remaining lists")
    args = parser.parse_args()
    total = success = 0
    for key, operand in inputs(args.input):
        if operand[0] != "lam":
            raise ValueError(f"{key} is not a marker abstraction")
        total += 1
        run = Inference()
        try:
            _, proof = run.infer(unmark(operand[1]))
        except NoTyping:
            print(f"{key} UNKNOWN")
        else:
            print(key, [len(s.params) for s in run.lets])
            success += 1
    print(f"inferred {success}/{total}")


if __name__ == "__main__":
    main()
