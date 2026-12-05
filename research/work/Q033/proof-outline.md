# Q033: small fixed observers

## Question

For the fixed closed observer

```text
L = λk. k I       I = λx. x
```

enumerate the complete class `V = λz.b` of closed, beta-normal, simply
typable terms whose body uses the outer binder `z` exactly once.  Test the
literal application `L V` against the exact positive-source signed graph and
the sound Fω role filters from Q004.

## Scope and size

The raw node size is one for a variable, one for a lambda, and one for an
application.  Thus `size (λx.m) = 1 + size m` and
`size (f a) = 1 + size f + size a`.  The reported size of `V` includes its
outer lambda.  Enumeration uses the standard beta-normal grammar at a
given de Bruijn depth: a normal term is either a neutral term or a lambda
whose body is normal; a neutral term is a variable or an application of a
neutral term to a normal term.  Variables are generated only when their
indices are in scope.  This gives all and only scoped beta-normal terms.

The one-occurrence condition counts index `0` relative to the outer binder
through nested lambdas.  A term is retained only when this count is exactly
one.  `Q004.signed_graph.classify(V) == "simple"` is used as the exact
finite graph test for ordinary simple typeability; positive recursive
typing is not substituted for this filter.

## Certificate boundaries

For each retained candidate, `Q004.signed_graph.term_graph(L V)` and
`omega_filter` are recorded.  `simple` is a direct Fω certificate through
ordinary simple typing.  `negative_cycle` is recorded only as
`source-rejected`: it does not decide the target Fω judgment.  Positive
graphs with an acyclic
lambda role, call role, or lambda/call intersection are retired by the
corresponding Q004 unfold-only, fold-only, or indexed-mixed Fω theorem.
`unresolved` means only that these sound filters do not decide Fω; it is not
a target-typing result.  The search does not infer a negative result from a
failed bounded certificate.

An independent reference counter will enumerate all scoped raw terms with
unrestricted applications at a smaller cutoff, then reject syntax containing
a direct beta-redex.  Its result will be compared with the main generator.
Counts are always separated by
candidate size and by the status of `L V`; unrestricted scoped normal terms
are counted separately from the one-occurrence simply-typable class.

## Intended Lean handoff

If a small unresolved or positive mixed candidate survives, record its exact
de Bruijn tree and graph in `Q033.md` and add a Lean witness module only for
the checked judgment or certificate that is actually available.  The first
unfold-only positive survivor has a checked finite System-F certificate in
`formal/Problem5/Work/Q033SmallObservers.lean`.  No unresolved graph is
presented as an Fω proof or refutation.
