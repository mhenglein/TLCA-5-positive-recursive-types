# Q115 four-head positive candidates: independent review

Status: READY_FOR_INTEGRATION (independent hard-row checks)

## Scope

Base: `0cb1a5e`  
Branch: `codex/q117-candidates`  
Owned formal file: `formal/Problem5/Work/Q115Four.lean`

The finite residual export at size 14 contains 98 `positive_recursive` rows.
The four-head subset requested for this review is, in emitter order,

```text
33, 66, 67, 69, 70, 73, 75, 77, 78, 79, 80,
84, 86, 90, 91, 93, 95, 96, 97
```

The Lean file records this exact index list as `fourHeadIndices` and checks
`fourHeadIndicesLength : fourHeadIndices.length = 19`.

## Independently checked terms

The four rows that needed a separate explicit derivation are the following
closed raw subjects (de Bruijn JSON):

```text
66 ["app",["lam",["app",0,["lam",0]]],["lam",["lam",["app",1,["lam",["app",2,1]]]]]]
67 ["app",["lam",["app",0,["lam",["lam",1]]]],["lam",["lam",["app",1,["app",1,0]]]]]
96 ["app",["app",["lam",0],["lam",["lam",["app",1,["app",1,0]]]]],["lam",["lam",1]]]
97 ["app",["app",["lam",0],["lam",["lam",["app",1,["lam",["app",2,1]]]]]],["lam",0]]
```

`Q115Four.lean` proves `candidate66Typing`, `candidate67Typing`,
`candidate96Typing`, and `candidate97Typing`, and combines them in
`hardCandidatesTypable`. These are unrestricted kernel proofs, not a
positive-system approximation.

The derivations use the readable schemes

```text
O = ∀X.X
I = ∀X.X→X
K = ∀X.∀Y.X→Y→X
```

The supplied higher-order arguments are typed as follows:

```text
rank2 = λa.λb.a (λc.a b) : I → O → O → O
two   = λa.λb.a (a b)      : K → O → O → O → O
```

Thus rows 66 and 67 are typed by applying a lambda to `rank2` and `two`,
respectively; rows 96 and 97 use the outer identity to preserve those same
types before applying `K` or `I`. The file checks the required kind witnesses
and all context transport directly with `Omega.HasType` constructors.

## Reproduction

From the repository root:

```text
cd formal && lake env lean Problem5/Work/Q115Four.lean
```

This succeeds with the four hard-row theorems and the 19-index length check.
The source index export was generated with:

```text
python3.12 -B research/work/Q110/finite-typing/residual_graphs.py 14 --show-terms
```

## Relation to the remaining 15 rows

The other 15 rows in this 19-row subset are covered by the coordinator's
committed uniform `formal/Problem5/Work/Q115Positive.lean` certificate and its
checked row-table output. This branch deliberately contributes only the
compact, independent hard-row derivations and the exact subset index record;
the coordinator's module is the reproducible source for the remaining rows.

## Limits and handoff

This review proves Fω typability for four of the 19 rows and records the exact
subset. It does not by itself prove the positive typing of all 19, certify a
separator, or establish a size lower bound. The coordinator can merge the
four derivations or use their type schemes when integrating the uniform 98-row
certificate.
