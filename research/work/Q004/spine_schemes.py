"""System F synthesis for closed S/K spines with polymorphic supplied arguments."""

from functools import lru_cache
from itertools import product

BOTTOM = "bottom"


class NoTyping(Exception):
    """This proposed choice of parameter types cannot be unified."""


def spine(tree):
    args = []
    while isinstance(tree, tuple):
        tree, arg = tree
        args.append(arg)
    return tree, args[::-1]


def art(*types):
    t = types[-1]
    for a in reversed(types[:-1]):
        t = (a, t)
    return t


class Unify:
    def __init__(self):
        self.next = 0
        self.sub = {}

    def fresh(self):
        i = self.next
        self.next += 1
        return i

    def norm(self, t):
        if isinstance(t, int):
            if t in self.sub:
                self.sub[t] = self.norm(self.sub[t])
                return self.sub[t]
            return t
        if t == BOTTOM:
            return t
        return self.norm(t[0]), self.norm(t[1])

    def vars(self, t):
        if isinstance(t, int):
            return {t}
        if t == BOTTOM:
            return set()
        return self.vars(t[0]) | self.vars(t[1])

    def unify(self, a, b):
        a, b = self.norm(a), self.norm(b)
        if a == b:
            return
        if isinstance(a, int):
            if a in self.vars(b):
                raise NoTyping
            self.sub[a] = b
        elif isinstance(b, int):
            self.unify(b, a)
        elif a == BOTTOM or b == BOTTOM:
            raise NoTyping
        else:
            self.unify(a[0], b[0])
            self.unify(a[1], b[1])

    def app(self, f, u):
        r = self.fresh()
        self.unify(f, (u, r))
        return r

    def instance(self, s):
        fresh = [self.fresh() for _ in range(s[0])]
        return replace(s[1], fresh), fresh

    def generalized(self, t):
        names = {}

        def rename(a):
            if isinstance(a, int):
                if a not in names:
                    names[a] = len(names)
                return names[a]
            if a == BOTTOM:
                return a
            return rename(a[0]), rename(a[1])

        body = rename(self.norm(t))
        return (len(names), body), names


def replace(t, params):
    if isinstance(t, int):
        return params[t]
    if t == BOTTOM:
        return t
    return replace(t[0], params), replace(t[1], params)


@lru_cache(maxsize=4096)
def synth(tree):
    """Return a map of finite result schemes to a successful literal derivation."""
    head, args = spine(tree)
    argc = 3 if head == "S" else 2
    options = [tuple(synth(a)) for a in args]
    out = {}
    for schemes in product(*options):
        given = min(argc, len(args))
        for marks in product((False, True), repeat=argc - given):
            uni = Unify()
            decls = [None] * given + [BOTTOM if flag else uni.fresh() for flag in marks]
            uses = []

            def use(i):
                if i < given:
                    a, inst = uni.instance(schemes[i])
                    uses.append((i, a, inst))
                    return a
                t = decls[i]
                a = uni.fresh() if t == BOTTOM else t
                uses.append((i, a, None))
                return a

            try:
                if head == "K":
                    result = use(0)
                else:
                    fx = uni.app(use(0), use(2))
                    gx = uni.app(use(1), use(2))
                    result = uni.app(fx, gx)
                body = result
                for d in reversed(decls[given:]):
                    result = (d, result)
                extra = []
                for scheme in schemes[argc:]:
                    a, inst = uni.instance(scheme)
                    result = uni.app(result, a)
                    extra.append((a, inst, result))
                key, names = uni.generalized(result)
                if key not in out:
                    out[key] = (schemes, decls, uses, body, extra, result, names, uni)
            except NoTyping:
                pass
    return out
