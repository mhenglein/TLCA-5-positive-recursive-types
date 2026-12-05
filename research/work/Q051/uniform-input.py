"""Replay the named positive one-conflict control and check its literal Lean term."""
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORK / "Q045"))
from check_controls import app, certificate, check, cyclic_nodes, lam, least_set, literal, omega_filter, profile, raw_lean, term_graph

def main():
    inner = lam("x", app("j", app("f", lam("z", "x")), app("x", "w")))
    term = literal(lam("f q j w", app("j", app("q", "f"), app("q", inner))))
    graph, _, producers, functions = term_graph(term)
    selected, conflicts = least_set(graph, producers, functions)
    assert len(graph) == 10 and conflicts == [5] and cyclic_nodes(graph) == {4}
    assert graph[5] == (4, 4) and graph[4][1] == 4
    assert 4 in producers & functions & selected and 5 in producers & functions
    assert profile(term) == (1, 0)
    assert omega_filter(graph, producers, functions) == "unresolved"
    certificate(graph)
    check("import Problem5.Work.Q051UniformInput\nopen Problem5 Problem5.Work\n"
          + "example : Q051UniformInput.subject = " + raw_lean(term) + " := rfl\n")
    print("10 quotient classes, one selected input conflict, one cyclic class, zero raw conflicts; literal Lean subject verified.")

if __name__ == "__main__":
    main()
