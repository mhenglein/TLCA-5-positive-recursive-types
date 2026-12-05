# Dependent arguments with internal redexes

All three examples use the same client `λa.(λx.x a) W`. Each has a simple source typing. In the producer-only graph used by Lean's `Q073Reduction.AtMostTwo`, the occurrence of W is selected in all three. A link `(i,j,d)` runs from conflict i to conflict j through d intermediate producer outputs. [Graph definition](../../../../formal/Problem5/Work/Q071Principal.lean) · [Two-head predicate](../../../../formal/Problem5/Work/Q073Reduction.lean)

| W | Conflicting heads | Links |
| --- | --- | --- |
| `λh.h ((λz.z) (h I))`, where `I = λv.v` | 3, 4, 10 | (3,4,0) |
| `λh p.h ((λz.h p) p)` | 3, 4 | (3,4,0) |
| `λp h.h ((λz.h p) p)` | 2, 3 | (3,2,1) |

The first example has independent source and strict System F derivations. It exceeds the theorem's two-head bound. The source derivation assigns the head an endofunction on the identity type. In the target, take `P = ∀X.X → X` and give h type `P → P`. [Direct derivations](../../../../formal/Problem5/Work/Q081DependentControl.lean)

The second example satisfies all premises of C101. The head argument both mentions a leading variable and contains a redex. Lean checks the source judgment, the graph bound, operand selection, the directed link, and the strict System F conclusion for the original literal term. The third example places the distinguished head after the other parameter and its link travels one output further. Its graph counts are computational checks. [Lean control](../../../../formal/Problem5/Work/Q081HeadNormalControl.lean) · [General theorem](../../../claims/C101.md)

Run `python3.12 research/work/Q081/dependent-control/graph_check.py` from the repository root. The `relational` field implements the producer-only equality relation. The `full` field identifies arrow children at additional sites and has four conflicts in each example. Use the producer-only counts when testing C101. [Reproducible check](graph_check.py)
