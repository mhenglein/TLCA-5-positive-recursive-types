# End-to-end proof outline

Date / author / session: 2026-12-05 / Codex subject-reduction worker / Q015
Approach and related IDs: A015-SR; Q006 constructor conversion
Base commit: `63a165756cb2e222d7251ff9629bfb9038d3614f`
Status: ordinary proof

## Exact input and conclusion

For lists of kind variables `d`, term types `g`, terms `m,n`, and type `a`,
prove

```text
Good d g → Omega.HasType d g m a → Q013.Beta m n →
  Omega.HasType d g n a.
```

The stronger useful internal result preserves the exact context and type at
each branch. Existential `Omega.Typable` preservation follows by retaining
the original `d`, `g`, and `a` witnesses.

## Construction contracts

`typeSubFull` maps constructor variables with a kind-preserving substitution
and maps every term-context type and result type through `Ty.subst`.
`termSubFull` maps a term context through a typed term substitution while
leaving the result type fixed. `LambdaView d g m t` has exactly two
constructors:

```text
arrow : HasKind d A * → HasType d (A :: g) m B →
        LambdaView d g m (A → B)
all   : LambdaView (K :: d) (map rename-succ g) m B →
        LambdaView d g m (∀K.B)
```

Q006 supplies the conversion contracts for constructor heads. No conversion
normal-form assumption is made in Q015.

## Route

1. `tyRRFull`, `tySRFull`, `tyRSFull`, `tySSFull`, and `instSubFull` prove
   the de Bruijn type equations. **Proved here.**
2. `kindRenFull`, `kindSubFull`, `convSubFull`, and `typeSubFull` lift them to
   kinding, conversion, and typing. **Proved here.**
3. `typeRenameFull` and `termSubLift` handle term-context weakening and
   capture avoidance. **Proved here.**
4. `termSubFull` and `fullBetaRoot` prove the beta root when the function
   body is exposed at an arrow. **Proved here.**
5. `lambdaViewAux` inducts over `HasType`. `gen` adds an all-view; `inst`
   substitutes through an all-view; `conv` composes conversions. **Proved
   here**, using the Q006 facts at the two head-sensitive cases.
6. In an application root, `LambdaView` is split before conversion inversion.
   `arrNotAll` rejects the all branch, and `arrInjective` exposes the domain
   and codomain conversions. **Proved here using Q006.**
7. Induction on the typing derivation handles root, lambda, left, and right
   beta steps and preserves conversion wrappers. **Proved here.**
8. `goodFromMembership` turns the existential typability context invariant
   into `Good`; `typableSubjectReduction` retains the original witnesses.
   `q001BasisSeparation` and `q001ClosedDomainCriterion` instantiate the
   existing basis corollaries with that wrapper. **Proved here.**

## Stronger claims to avoid

Do not claim that an arbitrary conversion from an all-headed type must end in
an all-headed type. A conversion can expose a beta-expanded application. The
proof only invokes head facts after case-splitting the `LambdaView`, so both
endpoints already have the same constructor head.

Do not claim preservation for an arbitrary ill-kinded term context. The exact
judgment theorem takes `Good d g`; the public `Omega.Typable` theorem supplies
that invariant from its witness.

## Discriminating falsification

The critical adversarial cases are a lambda typed through `gen`, then `inst`,
then `conv`, and an application whose function lambda is exposed only after
those wrappers. The `LambdaView` induction covers these cases directly. The
Q006 confluence checker supplies the constructor-head counterexample barrier;
using raw-head preservation would be unsound.

## Review and formalization

The constructor facts are independently checked in
`formal/Problem5/Work/Q006Confluence.lean`. The Q015 module builds with
`lake build Problem5.Work.Q015Reduction`, and `git diff --check` passes. The
remaining integration obligation is a coordinator-owned choice: use these
exported corollaries directly, or remove the old `SubjectReduction` premise
from Q001Basis in the shared file.
