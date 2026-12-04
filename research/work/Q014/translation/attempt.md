# Q014 attempt: type the last identity using stream origins

Same-term research chat, 4 December 2026. Base
`63a165756cb2e222d7251ff9629bfb9038d3614f`. **Completed partial result.**
The whole one-cycle inclusion is **UNKNOWN**.

## Exact question

For every closed literal term whose unique cyclic vertex is a mixed output
self-loop r=d→r, can a target typing be reconstructed for all its folds,
unfolds and higher-order inputs? The data type D obtained at d is simple.
The two conversions at R=μp.D→p leave the pure term unchanged.
[Question](../../../questions/Q014.md)

## Assumptions and method

The coordinator's fixed-identity reduction reifies all folds at R as one
ordinary parameter up:(D→R)→R and all unfolds as down:R→D→R. In that
formulation the remaining application supplies a second literal I=λz.z.
A typing of the prefix and a typing of I separately leave open whether the
prefix accepts a type inhabited by I. This attempt tests the stronger idea
that tracing each output stream to a particular parameter can provide that
same input uniformly. [Coordinator's reification route, #18](https://github.com/mhenglein/positive-recursive-types/issues/18)

Interpret every simple atom as true, every arrow as implication, and R as
false. Any simple D is true. Thus D→false and false imply each other,
which validates both source conversions. Induction on typing proves
`origin`: an environment with all declarations true can produce only a
true type. In particular there is no closed source term at R
(`noClosedStream`). This model works for every simple D, even when D has
no closed lambda inhabitant. A false declaration in an open environment
can be a higher-order parameter such as (R→R)→R. The conclusion gives
neither a particular variable of type R nor one residual stream for all
instantiations of a higher-order input.

## Result and evidence

- **Ruled out.** The fixed selector-independent residual fails even in an
  exact closed one-cycle family. The same positive client can return x or
  apply x to m data arguments after two legal closed substitutions. Under a
  fixed finite rigid tail the required target arrow counts differ for
  every m≥1. The obstruction allows arbitrary finite kinds in the rest of
  the judgment. [Quantifiers and proof](proof.md#why-a-selector-independent-residual-fails)
- **Proved.** A selector quantified over the consumer's constructor F can
  express this change in its result type. The checked translation covers
  arbitrary nesting and shared selectors. The complete closed family Mₘ
  has both a positive source derivation (with any simple D) and an Fω
  typing, for every m. [Theorem](proof.md) · [Lean certificate](../../../../formal/Problem5/Work/Q014Translation.lean)
- **Inference for #18.** A proof may track the type of a selector through
  a higher-order binder before deciding the residual type. The final I
  would still need a type at the actual domain of the prefix, in the same
  target context. The selector theorem discharges that issue only for its
  own selection interface. An arbitrary client may pass a stream program
  into an unknown h:(R→R)→R. The theorem would require a suitable typing
  for h and any closed term later supplied for h.

### The last I on this family

For a *cast-call reification* from #18, let P=∀X:*.X→X. Fix any target
typing of the original M at A. Replay the same typing under two fresh
declarations up:P and down:P. Where the source reifier inserted a call
around an occurrence typed V in the target, specialize that parameter at
V and apply. Nested marks at the same place repeat the step. Under target
generalization both declarations weaken unchanged since P is closed.
Discharging both parameters types the literal reified H at P→P→A.
Consequently H I:P→A and the **last I has the fixed type P**, whichever
parameter is supplied first. This applies to every Mₘ above. In the other
direction, any typing of H I I transfers to M by the coordinator's beta
reduction and ordinary subject reduction.

Thus for this syntactic reification, the general existence question is
equivalent to finding an A with H:P→P→A. The hard direction is to produce
that derivation for an arbitrary source body. The replay argument assumes
a typing of M as input. It uses the cast variables at marked calls; an
arbitrary client that passes a cast variable as a bare value has different
interface requirements. This corollary is an ordinary application of the
earlier mark-replay argument to the coordinator's H.
[Earlier sharing argument](../../Q012/sharing.md) · [First-class identity distinction](../../Q012/round-three/clients.md)

## Boundary checks

**C007.** Close its context as λx a.(2 (λr.r a)) (λy.x), with the nearest
binder a. The exact graph has one mixed self-loop. The step receives
∀X.(Q→X)→X. At the two calls choose X=Q→B and X=B. With a:Q and x:Q→B
the seed λy.x has Q→Q→B and the body has B. The outer abstraction closes
these assignments. The numeral is a higher-order iterator outside the
push/peel/selection grammar; its direct System F typing supplies the
control. [C007](../../../claims/C007.md)

**The 17-leaf S/K control.** Its single self-loop is a lambda result and
is never the function operand of an application. Thus this particular
principal graph falls outside the mixed-cycle hypothesis on #16. The
literal tree has a direct fold-only/Fω proof. Its System F exclusion uses
the published result on 22K and System F subject reduction. Using a
System F-only search to diagnose the current proof gap would miss that
distinction. [Checked control](../../Q012/round-three/sk-numeral-control.md)

`python3.11 research/work/Q014/translation/check_controls.py` reconstructs
the two controls and M₁ through M₄. It checks positive classification, the
set of all cyclic vertices, the self-loop edge, the atom domain and both
role bits. C007 gives r=4,d=0; the 17-leaf control gives r=42,d=43;
all four M examples give r=7,d=6. These six fixed inputs are the entire
computational scope. The general typing and origin results use induction.
[Replay script](check_controls.py)

## Limits and next question

The fixed-judgment failure does not provide a separator. The independent
ordinary graph argument gives exact membership of Mₘ for m≥1; Lean proves
the source and target typings for every m including zero. The general
expression theorem assumes target typings for its seeds, data and
selectors in one shared context. It does not synthesize such a context for
every higher-order source client.

Can the return index of an unknown input of type (R→R)→R be abstracted
over its argument's own input/output relation, so that the last I can be
typed after either identity is supplied first? The projection family tests
a proposed rule at two incompatible residual depths without requiring a
new census.

## Verification and review

Direct compilation, the targeted build and `lake env leanchecker
Problem5.Work.Q014Translation` replayed the module. The twelve public
theorems use only `propext` and, for eight, `Quot.sound`. The four using
only `propext` are the two selector inhabitants, `origin` and
`noClosedStream`. The residual-type obstruction and the graph argument
for every m≥1 are ordinary proofs. The coordinator owns independent
mathematical review and integration.
