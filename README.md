# Positive recursive types versus System Fω

**Yes. A closed lambda term has a positive recursive type and no Curry-style Fω typing. The smallest verified witness currently has 24 nodes.** The original 28-node witness below proves the proposition `Problem5.Target.Separation`. [Proof and witness](research/work/Q109/unequal-gaps/separation.md) · [Lean theorem](formal/Problem5/Solution.lean) · [Published question](https://tlca.di.unito.it/opltlca/opltlcasu12.html)

The [four-page paper](paper/separation.pdf) gives the argument and maps each lemma to Lean. Run `./standalone/check.sh` to check both the direct proof and the original theorem. [Lean package](standalone/README.md) · [Paper source](paper/separation.tex)

```text
K  = λr z. r
Lₐ = λr. r a
F  = λg y. g (λz. g (g y))
M  = λa x. (λf. (f Lₐ) ((f K) x)) F
```

With R=μX.o→X, the identical M has type o→R→R. Any Fω typing would have to supply both K and Lₐ to instances of one shared parameter declaration. The body of F calls that parameter across gaps of zero and one lambda. The four possible cases for its polymorphic arrow endpoints all contradict a required call. [Calculus comparison](research/work/Q006/normal-assignment/result.md) · [Reproduction](formal/README.md)

A shorter witness has **24 nodes**. One call to the shared function occurs inside the argument passed to the other. Every closed separator has at least **15 nodes**. The exact minimum remains open. [Lower-bound proof](research/claims/C155.md) · [Shorter witness](research/claims/C144.md) · [Size question](research/questions/Q110.md)

Start with the [current state](STATE.md), the [source guide and bibliography](sources/README.md), and the [hypothesis index](research/INDEX.md). Each [open research issue](https://github.com/mhenglein/positive-recursive-types/issues) gives an independent first task, its source material, write scope and evidence needed to finish it.

The positive system admits one type Θ for three judgments involving just two closed terms. The observer O consumes Θ, and Church two both inhabits Θ and maps Θ to itself. In Fω every pair of these judgments is possible. All three together are impossible at every finite constructor kind. The Church triple containing these terms still has a typing with independent fields. The open problem is to force the shared Θ in a single term. [Minimal shared-interface obstruction](research/claims/C112.md)

A closed family now forces a cycle of recursive types used in both directions in **every possible positive typing**. Binding a Church numeral once and using it with both push and peel admits a cycle-free certificate exactly at counts zero and one. From two onward the cycle is unavoidable, and higher-kinded type projections still give the original term an Fω typing at every count. [Exact cutoff and target construction](research/claims/C108.md)

Every positive certificate of a separator needs a cycle through an arrow among the types both folded and unfolded below its first application. Without one, the same raw term has a Curry Fω typing, even if the fold-only and unfold-only graphs each contain cycles. [Mixed-cycle theorem and controls](research/claims/C107.md)

Every positive certificate of a separator needs a cycle through an arrow among the recursive types actually folded. Without one, the original term has a strict System F derivation. [Fold-cycle theorem](research/claims/C106.md)

Any separator must have two distinct linked conflicts. A conflict is a selected lambda whose input is itself selected for use as a function. The link runs from the first input to the second head, following outputs of selected lambdas. A variable can accept different argument types at separate calls. When this test finds no link, it gives a strict System F typing of the original term. No alternative graph labeling or choice of the two levels can remove a surviving link. [Proof from the raw term](research/claims/C081.md) · [Exact scope of the test](research/claims/C082.md) · [Literal examples](research/claims/C080.md)

Three is the exact minimum for opposite links in a closed positive term. The three-head witness also types in strict System F. [Witness and lower bound](research/claims/C111.md) If any literal redex has a selected **closed** operand, Lean constructs a strict System F typing of the original term. This includes arbitrary redexes inside that operand. A two-head separator must therefore have a free variable in every selected explicit operand. Every context and client can also share the selected open supplier λp.(λz.y) U, with arbitrary U and captured y. [Captured-operand theorem](research/claims/C117.md) A supply across intervening syntax also remains possible. The canonical H K representation needs two links on four distinct heads. [Closed-operand theorem](research/claims/C110.md) · [Two-head theorem](research/claims/C087.md) · [Canonical bound](research/claims/C102.md) · [One-way question](research/questions/Q068.md)

Every possible separator has a representative H K, where K=λx z.x and H is closed, β-normal, simply typable and uses its parameter once. The positive input to this representation depends on the term. At the separate fixed stream input R→R, with R=μX.D→X for any simple D, **every normal positive H accepts K in System F**. A counterexample on that route must use a nonnormal operator. Lean now also characterizes exactly which Fω types admit K, at arbitrary finite constructor kinds. [Representation](research/claims/C062.md) · [Stream theorem](research/claims/C065.md) · [Exact K types](research/claims/C060.md) · [Open operator search](https://github.com/mhenglein/positive-recursive-types/issues/52) Every normal client at that stream input also accepts (num m num n) K, including the unreduced 22K, in Fω. [Church suppliers](research/claims/C071.md)

## Check the workspace

For a change confined to `paper/`, CI rebuilds the four-page PDF, checks its Lean links, and replays the standalone proof. To run these checks locally, install Tectonic 0.17.0, Poppler, Python 3.11+, and Lean 4.33.1 with Lake. Run both commands from the repository root.

```sh
python3 scripts/check_paper.py
./standalone/check.sh
```

CI runs the full audit for changes elsewhere, mixed changes, and manual runs. You can run the main checks locally.

```sh
python3 scripts/check.py
python3 scripts/check_formal.py
```

Every separator has a closed S/K witness. Two independent enumerations and checked target typings rule out all 5,840,806 trees through ten leaves. The graph criterion decides positive typability, and a mixed cycle of lambda results used as functions is necessary for separation. [Reduction](research/claims/C009.md) · [Exact source test](research/claims/C010.md) · [Finite search](experiments/records/E001.md) · [Lean guide](formal/README.md)

The full search now has one fixed Fω judgment. Put P=∀X.X→X. A failure at P→P for a marked positive client certifies a separator. Lean now proves both directions using its own Fω subject reduction. With one recursive body a simply typed test at P→P→P suffices. [Exact fixed test](research/claims/C018.md) · [Fourth review](reviews/fourth-parallel-pass.md)

Lean also characterizes every closed type of the literal identity by constructor specialization. It rejects every index of one mixed stream selector interface and accepts the stream consumer’s separate identity input. [Complete identity criterion](research/claims/C028.md)

One open route is to force conflicting choices for a single type constructor within a positive application. Lean already rules out a specific identity domain by this method. A separate route targets a single recursive output cycle shared between abstraction and application. [Matching result and next test](research/questions/Q022.md) · [Issue #16](https://github.com/mhenglein/positive-recursive-types/issues/16) · [Research plan](research/PLAN.md)

The repository was generated from [frontier-research-template](https://github.com/mhenglein/frontier-research-template/tree/d1d207edf44fa5545d032655e00a71f520f3d2f6). Follow [AGENTS.md](AGENTS.md) for worktree ownership, evidence and independent review. The repository license applies to original project material. Linked and archived third-party sources retain their original rights.
