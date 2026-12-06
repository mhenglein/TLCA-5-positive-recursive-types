"""Rebuild the full source equations, then normalize every field of the literal triple."""
import importlib.util
from pathlib import Path
import sys

work = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("numeric_controls", work / "Q090/shape-reduction/controls.py")
num = importlib.util.module_from_spec(spec)
spec.loader.exec_module(num)
sys.path.insert(0, str(work / "Q071"))
from graph import quotient, raw

app, lam, church, normal = num.app, num.lam, num.church, num.normal
identity = lam(0)
k = lam(lam(1))
observer = lam(lam(app(lam(app(lam(app(1, k)), app(0, lam(app(0, 2))))), 1)))


def subject(q, m):
    fields = app(app(app(0, app(observer, 1)), app(2, 1)), app(2, app(church(m), 1)))
    return app(lam(app(lam(lam(fields)), church(q))), identity)


def run():
    for q in range(4):
        for m in range(4):
            term = subject(q, m)
            num.certificate(num.term_graph(term)[0])
            root, size, made, _, arrows = raw(term)
            label = quotient(size, made, arrows, full=True)
            edges = {label[f]: (label[a], label[b]) for f, a, b in arrows}
            redex = root.children[0].children[0]
            seed = label[redex.children[1].label]
            fields = redex.children[0].children[0].children[0]
            observe_call = fields.children[0].children[0].children[1]
            step_call = fields.children[1].children[1]
            assert edges[label[observe_call.children[0].label]][0] == seed
            assert edges[label[step_call.children[0].label]] == (seed, seed)
            outputs = [normal(app(term, lam(lam(lam(i))))) for i in range(3)]
            assert outputs[2] == normal(app(observer, church(q)))
            assert outputs[1] == church(q)
            assert outputs[0] == normal(app(church(m), church(q)))
            assert outputs[0] == church(q**m) or (q**m == 1 and outputs[0] == identity)
    print("16 source graphs and 48 output projections passed, including counts zero and one.")


if __name__ == "__main__":
    run()
