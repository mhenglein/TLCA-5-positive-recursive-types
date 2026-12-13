# Changing the argument inside the peel

13 December 2026, Q110 payload session, starting at
`512e7fe7ff105e71fcb361ee328d7f988ece6deb`.
[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7673254185).

## Question and proof outline

Fix F = λg y.g (λz.g (g y)) and vary V in M(V) = λa.(λf.f (λr.r V)) F.
The de Bruijn context at V is r, f, a in increasing index order. The surrounding
syntax contributes 18 nodes. A shorter subject therefore has at most five
nodes in V. Include every variable assignment, application and lambda,
including unused binders and redexes. No identity argument or second call
to f is required.

Generate raw terms by size at depth three. For each M(V), either derive a
contradiction from the raw source equations or give a strict System F
certificate that erases to the original subject. Check both the proof
and exact syntax in Lean. Compare the entire ordered table against
Q110FiniteTyping.termsAt and use memTermsAt for universal coverage.
Check size and scope directly on M(V). C144 gives the matching upper bound
at V = a (f (λv.v)).

An initial suggestion that merely mentioning f and a suffices to force
a negative cycle is false. Take V = a f. With R = μX.o→X and G = R→R,
f has type G→G and a can have type (G→G)→o. Passing f as a value
makes a real difference. The test must cover this case too.

## Result and evidence

The minimum for this family is exactly **24**. Of the 239 payloads below
six nodes, 165 give source contradictions and the other 74 have checked
strict System F derivations. Their counts by payload size are as follows.

| Nodes in V | All | Source exclusions | Target proofs |
|---:|---:|---:|---:|
| 1 | 3 | 2 | 1 |
| 2 | 4 | 2 | 2 |
| 3 | 14 | 9 | 5 |
| 4 | 46 | 31 | 15 |
| 5 | 172 | 121 | 51 |

The same strict System F construction works for every successful row and
gives a sufficient test at any size. Write O = ∀X.X. Choose D from O,
O→O, O→O→O, and so on. Let P = ∀X.(D→X)→X and Y = D→D→O.
Assign a : O, f : P→Y→O. Introduce a fresh type X and suppose
V has type D with the additional binding r : D→X. Then λr.r V has type
P by generalization. The shared callback F accepts this type. In its body
give y type Y and g type P. Apply g at result D→O to y, then at result O
to that value. Adding λz with z : D makes a D→O argument for one last
call at O. Thus the original M(V) has type O→Y→O. No reduction is used.

For instance, V = a f passes with D = O. Instantiate a at the arrow from
the type of f to O. For V = a (f I) at six nodes, C144 excludes every
target typing. A failed search for D alone would give no exclusion.

## Verification

Run `python3.12 -B research/work/Q110/payload/check.py` at the repository
root with Lean 4.33.1. The [generator](check.py) inserts proof rows into
the [Lean template](Q110Payload.lean.in), builds the combined module in
a fresh directory, replays it with leanchecker and audits four declarations.
Use `--emit` with a new file path to inspect the generated source only.
The SHA-256 of that source is
`b73433ffd3c50722879b12cb39cabcea2aa181f8715b585b83c006e1115d7d02`.

The exact-order comparison and the minimum theorem passed. The initial
audit required extra axioms for count and uniform. The repaired audit
matches their actual smaller sets. See the [review](../../../../reviews/q110-payload.md).

## Limits and next question

This result fixes F and the surrounding λa.(λf.f (λr.r V)) structure.
It does not constrain other placements of f or other callbacks. Can the
same method cover clients with arbitrary arguments to f, including
arguments whose head is not r?
