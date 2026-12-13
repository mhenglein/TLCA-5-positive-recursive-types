"""Untrusted proof search. All outputs require Q115SystemFCert.infer."""
import itertools
import json
from pathlib import Path
import sys


class Miss(Exception):
    pass


def arr(a, b):
    return ("arr", a, b)


def all_(i, body):
    return ("all", i, body)


BOT = all_(-1, -1)
IDENT = all_(-1, arr(-1, -1))
FIRST = all_(-1, all_(-2, arr(-1, arr(-2, -1))))


def free(t):
    if type(t) is int:
        return {t}
    tag, a, b = t
    return free(b) - {a} if tag == "all" else free(a) | free(b)


def subst(t, key, val):
    if type(t) is int:
        return val if t == key else t
    tag, a, b = t
    if tag == "all":
        return t if key == a else all_(a, subst(b, key, val))
    return arr(subst(a, key, val), subst(b, key, val))


class Search:
    def __init__(self, choices):
        self.choices = iter(choices)
        self.bindings = {}
        self.fresh = itertools.count().__next__

    def resolve(self, t):
        if type(t) is int:
            if t not in self.bindings:
                return t
            return self.resolve(self.bindings[t])
        tag, a, b = t
        if tag == "all":
            return all_(a, self.resolve(b))
        return arr(self.resolve(a), self.resolve(b))

    def unify(self, a, b):
        a, b = self.resolve(a), self.resolve(b)
        if a == b:
            return
        if type(a) is int:
            if a in free(b):
                raise Miss()
            self.bindings[a] = b
        elif type(b) is int:
            self.unify(b, a)
        elif a[0] == b[0] == "arr":
            self.unify(a[1], b[1])
            self.unify(a[2], b[2])
        else:
            raise Miss()

    def generalize(self, ty, c, env):
        ty = self.resolve(ty)
        new = free(ty)
        for t in env:
            new -= free(self.resolve(t))
        for i in sorted(new):
            ty = all_(i, ty)
            c = ("gen", i, c)
        return ty, c

    def instance(self, ty, c):
        ty = self.resolve(ty)
        while type(ty) is tuple and ty[0] == "all":
            u = self.fresh()
            c = ("inst", c, u)
            ty = subst(ty[2], ty[1], u)
        return ty, c

    def visit(self, t, env):
        if type(t) is int:
            return self.instance(env[t], ("var", t))
        if t[0] == "lam":
            a = next(self.choices)
            if a is None:
                a = self.fresh()
            b, c = self.visit(t[1], [a] + env)
            return arr(a, b), ("lam", a, c)
        _, f, u = t
        a, ca = self.visit(u, env)
        if type(f) is list and f[0] == "lam":
            a, ca = self.generalize(a, ca, env)
            b, cb = self.visit(f[1], [a] + env)
            return b, ("app", ("lam", a, cb), ca)
        tf, cf = self.instance(*self.visit(f, env))
        b = self.fresh()
        self.unify(tf, arr(a, b))
        return b, ("app", cf, ca)

    def render(self, c, scope=()):
        def ty(t, bound):
            if type(t) is int:
                if t in bound:
                    return f"(.var {bound.index(t)})"
                return "ground"
            if t[0] == "all":
                return f"(.all .star {ty(t[2], (t[1], *bound))})"
            return f"(.arr {ty(t[1], bound)} {ty(t[2], bound)})"
        tag = c[0]
        if tag == "var":
            return f"(.var {c[1]})"
        if tag == "gen":
            return f"(.gen {self.render(c[2], (c[1], *scope))})"
        if tag == "inst":
            return f"(.inst {self.render(c[1], scope)} {ty(self.resolve(c[2]), scope)})"
        if tag == "lam":
            return f"(.lam {ty(self.resolve(c[1]), scope)} {self.render(c[2], scope)})"
        return f"(.app {self.render(c[1], scope)} {self.render(c[2], scope)})"


def slots(t):
    if type(t) is int:
        return 0
    if t[0] == "lam":
        return 1 + slots(t[1])
    return slots(t[1]) + slots(t[2]) - int(type(t[1]) is list and t[1][0] == "lam")


def prove(t):
    n = slots(t)
    for k in range(min(2, n) + 1):
        for positions in itertools.combinations(range(n), k):
            for types in itertools.product((BOT, IDENT, FIRST), repeat=k):
                choices = [None] * n
                for i, a in zip(positions, types):
                    choices[i] = a
                s = Search(choices)
                try:
                    _, c = s.visit(t, [])
                except Miss:
                    continue
                return s.render(c)
    return None


def subjects(path):
    return [r["term"] for line in path.read_text().splitlines() if line.startswith("{")
            if (r := json.loads(line))["verdict"] == "positive_recursive"]


if __name__ == "__main__":
    terms = subjects(Path(sys.argv[1]))
    for i, t in enumerate(terms):
        c = prove(t)
        if c is None:
            print(i, json.dumps(t))
