# Review of the shared iterator

The independent reader checked the statement against c21bf59. The
closure premise recovers both the seed index and scope of B. All
iteration counts are allowed, including zero. The three syntax tests
in Q110TowerFlat follow the indicated variables under lambdas. In
the unary fragment, Special true means that g receives a lambda or
a call to g, while Special false keeps only lambda arguments.
The fourth condition marks the first binder of each lambda passed
to g, including under nested calls. A single marked call suffices
to escape this test.

The reviewer checked the kinds of the two constructors, the handling
of an actual result containing a bound variable, the step at arbitrary
n and the controls for all four conditions. No substantive gap was
found. The reader reproduced both table totals and independently
counted the qualifying syntax. All 398 and 187 qualifying terms fail
one of the tests in the specified order. This is a computational
cross-check. The proof of necessity is independent of those totals.

The clean build, kernel replay and readback of the seven audited
declarations were separate checks.
