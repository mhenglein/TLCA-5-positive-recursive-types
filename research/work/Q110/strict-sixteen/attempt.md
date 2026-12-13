# Strict System F search at size 16

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7674970915).
Base b5139b440320e6ab1da8b9aaefb2681f2b3dbc26, 13 December 2026.

## Route

Read the exact 1,435 surviving graph-positive terms in the restricted
search. At an immediate application of a lambda, synthesize the argument
first. Generalize variables absent from the environment. Instantiate the
shared declaration separately at each occurrence in the body. At a
lambda used as a value, try a finite set of polymorphic input types
alongside ordinary unification. The search may fail. Count such cases
separately without inferring a negative result.

Render each successful derivation with explicit type binders and
instantiations. Use the existing strict System F certificate checker on
batches. Verify erasure against the original raw inputs by definitional
equality. The search does not prove universal coverage or source typings.

[Expanded scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7674994253).
The search left eight terms. Use Q119Iteration for the callbacks that
place an unused lambda around one or two applications. Give the variants
with zero or one lambda on the initial seed a common argument scheme
∀X.X→T X and result ∀X.X→T (T (pad X)). Instantiate T independently
at each call with a constructor adding the required unused inputs.
No failure of strict System F is inferred from a search miss.

## Result

All 1,435 listed terms have target derivations. The generator checks
the original zero-based ordering, then divides it into 1,427 strict
System F cases and eight direct Fω cases. It checks the SHA-256 of the
compact JSON term lines with final newlines against
`c7e43376a5efd8b52ca8e1a2cf9d1f677df533fa8186ceafb32dc2943d9e546b`.
Independent review found that the first aggregate grouped strict cases
before direct ones without relating them to the original order in Lean.
The [ordered manifest](subjects.jsonl) now fixes the input byte for byte.
The replay compares it with the export, emits the original interleaving
and checks the exact partition of its indexed terms by definitional
equality. The theorem `typable` applies to the original list. Distinctness
and the export comparison are external checks. The unchanged 12 batches
were compared byte for byte before replaying the new aggregate.

The ordinary search uses unification and at most two explicitly
polymorphic lambda inputs, chosen among ∀X.X, ∀X.X→X and the first
projection. Unconstrained variables default to ∀X.X. This search makes
no completeness claim. The proof checker independently infers the
closed strict System F result, and Lean checks that erasing the
certificates gives the exact lists of raw terms.

### The eight other derivations

Write B = ∀X.X, padₙ(X) for n copies of B → in front of X, and
Iₙ = ∀X.X → padₙ(X). Let Sₛ(y) be s unused lambdas followed by y.
Define Fₛ = λg y.g (g Sₛ(y)). The [general lemma](../../../../formal/Problem5/Work/Q110StrictSixteen.lean)
assigns Fₛ the type

```text
∀T : * → *. (∀X.X → T X) → ∀X.X → T (T (padₛ(X))).
```

Indeed, g first consumes Sₛ(y) at padₛ(X), then consumes its own result.
Taking T to add n unused inputs sends Iₙ to Iₛ₊ₙ₊ₙ. Bind Fₛ once
and use the scheme twice, starting either with a parameter of type I₀
or the literal λx.Sₙ(x) at Iₙ. The second call uses a different
constructor instance where needed. No term is reduced.

| Zero-based rows | Proof |
| --- | --- |
| 452, 1005, 1046 | Q119Iteration.outerLambda, with external, internal or identity seed |
| 1050 | Q119Iteration.outerCall, with identity seed |
| 482, 1024, 1052 | F₁ with external, internal or identity seed |
| 1156 | F₀ with the first projection as seed, starting at I₁ |

The raw variable indices are checked by the type of each direct proof.
A direct Fω proof makes no claim about impossibility in strict System F.

### Reproduction

Run from the repository root with Python 3.12 and Lean 4.33.1. Reuse
the [C167 scan](../sixteen/attempt.md) when available. The replay
requires a new output directory outside the repository.

```sh
work=$(mktemp -d)
python3.12 -B research/work/Q110/sixteen/restricted.py 16 --show-terms > "$work/size16"
python3.12 -B research/work/Q110/strict-sixteen/replay.py "$work/size16" "$work/proofs"
```

Twelve strict batches contain eleven groups of 128 and a last group of
19. The first aggregate attempt destructured a left-associated disjunction
as a right-associated one. The generator now uses explicit right nesting.
All strict batch sources were identical after that repair. The replay
builds the general proof, checks every batch and the combined theorem
in the pinned kernel, and checks the exact axiom sets.

The main outstanding implication is that every least separator of size
16 would have to pass the two early tests or occur in one of the checked
lists after redex filtering. Membership in this positive list suffices
for a target typing independently of any graph labels.
