"""Construct the closed source tree from named lambda terms; replay its exact graph."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Q004"))
from signed_graph import certificate, classify, term_graph


def app(f, *args):
    for a in args:
        f = ("app", f, a)
    return f


def lam(names, body):
    for name in reversed(names.split()):
        body = ("lam", name, body)
    return body


def literal(t, ctx=()):
    if isinstance(t, str):
        return ctx.index(t)
    if t[0] == "lam":
        return ("lam", literal(t[2], (t[1],) + ctx))
    return ("app", literal(t[1], ctx), literal(t[2], ctx))


empty = lam("p l z", "z")
grow = lam("w p l z", app("p", app("w", "p", "l", app("l", "z"))))
push = lam("r y", "r")
peel = lam("r", app("r", "a"))
observer = lam("w", app("h", app("w", push, peel, "x"), app("w", peel, push, "x")))
advance = lam("b k", app("b", lam("w r", app(lam("u", app("k", "u", app("j", "r", app("c", "u")))),
                                             app("g", "w")))))
seed = lam("k", app("k", empty, app("c", empty)))
last = lam("w r", "r")
machine = lam("g c n j", app(lam("u", app("n", "u", app("u", app("u", seed)), last)), advance))
program = lam("a x h", app(machine, grow, observer))


first = lam("w r", "w")
exit_machine = lam("g c n j", app(lam("u", app("c", app("n", "u", app("u", app("u", seed)), first))), advance))
export_program = lam("n a x h j", app(exit_machine, grow, observer, "n", "j"))


def reaches(nodes, src, dst):
    seen = set()
    stack = [src]
    while stack:
        i = stack.pop()
        if i == dst:
            return True
        if i not in seen:
            seen.add(i)
            stack.extend(nodes[i] or ())
    return False


def numeral(k):
    body = "z"
    for _ in range(k):
        body = app("f", body)
    return lam("f z", body)


def evaluate(t, env):
    if isinstance(t, int):
        return env[t]
    if t[0] == "lam":
        return lambda x: evaluate(t[1], (x,) + env)
    f, x = evaluate(t[1], env), evaluate(t[2], env)
    return f(x) if callable(f) else ("app", f, x)


def quote(value, depth=0):
    if callable(value):
        return ("lam", quote(value(("level", depth)), depth+1))
    if isinstance(value, tuple) and value[0] == "app":
        return ("app", quote(value[1],depth), quote(value[2],depth))
    return value


def observation(k):
    body = "x"
    for _ in range(k):
        body = app(body, "a")
    for _ in range(k):
        body = ("lam", body)
    return app("h", body, "x")


if __name__ == "__main__":
    n, root, ls, fs = term_graph(literal(program))
    cyc = [i for i,p in enumerate(n) if any(reaches(n,j,i) for j in p or ())]
    print("nodes", len(n), "root", root, "status", classify(n)[0], "cycle classes",
          [(i,n[i],i in ls & fs) for i in cyc], flush=True)
    assert classify(n)[0] != "negative_cycle"
    print("verified source certificate for", len(certificate(n)), "classes")
    assert len(n) == 36 and root == 35 and cyc == [30]
    assert n[30] == (26,30) and 30 in ls & fs and not reaches(n,26,30)
    free = ("j", "h", "x", "a")
    for m in range(8):
        raw = literal(app(program, "a", "x", "h", numeral(m), "j"), free)
        expected = observation(0)
        for count in range(1, m+3):
            expected = app("j", expected, observation(count))
        assert quote(evaluate(raw, free)) == expected
    print("all observations match the full beta-normal forms for counts 0 through 7")
    ns, root, ls, fs = term_graph(literal(export_program))
    cyc = [i for i,p in enumerate(ns) if any(reaches(ns,j,i) for j in p or ())]
    assert classify(ns)[0] == "positive_recursive" and len(certificate(ns)) == len(ns)
    assert len(ns) == 37 and root == 36 and cyc == [29]
    assert ns[29] == (25,29) and 29 in ls & fs and not reaches(ns,25,29)
    print("export program", len(ns), root, [(i,ns[i],i in ls & fs) for i in cyc])
    for m in range(8):
        raw = literal(app(export_program, numeral(m), "a", "x", "h", "j"), free)
        assert quote(evaluate(raw, free)) == observation(m+2)
    print("first-field export: all normal forms match for counts 0 through 7")
