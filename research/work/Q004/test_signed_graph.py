"""Regression and exhaustive small-graph checks for the certificates."""

import itertools
import unittest

from bottom_binders import find_typing, type_with_bottom
from signed_graph import certificate, classify, omega_filter, term_graph, verify
from sk_frontier import at_size, expand, graph


class GraphTests(unittest.TestCase):
    def test_parity_and_certificates_on_all_graphs_through_three_vertices(self):
        for n in range(1, 4):
            edges = [None, *itertools.product(range(n), repeat=2)]
            for nodes in itertools.product(edges, repeat=n):
                status, walk = classify(nodes)
                if status == "negative_cycle":
                    self.assertEqual(walk[0][0], walk[-1][2])
                    self.assertEqual(
                        sum(label == "input" for _, label, _ in walk) % 2, 1
                    )
                    for a, label, b in walk:
                        self.assertEqual(nodes[a][int(label == "output")], b)
                    with self.assertRaises(ValueError):
                        certificate(nodes)
                else:
                    verify(nodes, certificate(nodes))

    def test_binders_free_variables_and_shadowing(self):
        bounds = [("lam", 0), ("lam", ("lam", 0)), ("lam", ("lam", 1)), ("app", 4, 5)]
        for raw in bounds:
            nodes, _, _, _ = term_graph(raw)
            self.assertEqual(classify(nodes)[0], "simple")
            verify(nodes, certificate(nodes))
        for raw in [("lam", ("app", 0, 0)), ("app", 5, 5), ("lam", ("app", 2, 2))]:
            self.assertEqual(classify(term_graph(raw)[0])[0], "negative_cycle")
        # Under the inner lambda, variable 1 still refers to the outer binder.
        mutual = (
            "lam",
            ("lam", ("lam", ("app", ("app", 0, ("app", 2, 1)), ("app", 1, 2)))),
        )
        self.assertEqual(classify(term_graph(mutual)[0])[0], "positive_recursive")
        verify(term_graph(mutual)[0], certificate(term_graph(mutual)[0]))

    def test_keeping_even_mutual_cycles_and_rejecting_a_second_odd_cycle(self):
        self.assertEqual(classify([(1, 2), (0, 2), None])[0], "positive_recursive")
        self.assertEqual(classify([(1, 2), (0, 2), (2, 2)])[0], "negative_cycle")
        with self.assertRaises(ValueError):
            verify([(1, 1), None], [("mu", 0, ("atom", 0)), ("atom", 1)])

    def test_higher_kind_and_mixed_controls(self):
        two = ("lam", ("lam", ("app", 1, ("app", 1, 0))))
        kestrel = ("lam", ("lam", 1))
        target = ("app", ("app", two, two), kestrel)
        nodes, _, lams, calls = term_graph(target)
        self.assertEqual(classify(nodes)[0], "positive_recursive")
        self.assertEqual(omega_filter(nodes, lams, calls), "fold_only")
        verify(nodes, certificate(nodes))
        mixed = ("app", ("app", two, ("lam", ("app", 0, 1))), ("lam", 2))
        nodes, _, lams, calls = term_graph(mixed)
        self.assertEqual(omega_filter(nodes, lams, calls), "unresolved")

    def test_literal_and_compressed_graphs_through_five(self):
        for n in range(1, 6):
            for t in at_size(n):
                a, _, la, fa = graph(t)
                b, _, lb, fb = term_graph(expand(t))
                self.assertEqual(omega_filter(a, la, fa), omega_filter(b, lb, fb))

    def test_rigid_bottom_and_independent_occurrence_instantiation(self):
        t = ("lam", ("app", 0, 0))
        self.assertIsNone(type_with_bottom(t, []))
        self.assertIsNotNone(type_with_bottom(t, [()]))
        incompatible = ("app", t, ("lam", 0))
        self.assertIsNone(type_with_bottom(incompatible, [(0,)]))
        with self.assertRaises(ValueError):
            type_with_bottom(t, [(1,)])
        h = (("S", ("S", "S")), ("K", "K"))
        witness = find_typing(expand((("S", ("S", "K")), h)), 1)
        self.assertEqual(witness["marked"], [(0, 0, 0, 0)])


if __name__ == "__main__":
    unittest.main()
