# Publication and integration review, 13 December 2026

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/13#issuecomment-7673894182).
Starting main was `3f64fb8457c4128a87b11eb6f0dc9af0df6f3ebe`.

## Reading copy

The [four-page PDF](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/85c491dd891ff87f93a9b8f4d5cd02b80efaa638/paper/separation.pdf) was the reading copy. Its
[LaTeX source](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/85c491dd891ff87f93a9b8f4d5cd02b80efaa638/paper/separation.tex) contained the bibliography. The
repository links now use the current project name. The original line
references remain pinned to the checked Lean revision. A clean Tectonic
0.17.0 build produced four pages. Visual inspection covered all four,
including the equations, proof table and references. Run
`python3 scripts/check_paper.py` to compare the published version to a
fresh build with Poppler and verify the source links.

There is one current paper. The [original argument](../research/work/Q109/unequal-gaps/separation.md)
also documents the proof development and is still linked as evidence.
The [24-node proof](../research/work/Q110/compact/identity.md) concerns a
different term. Both are supporting notes. The PDFs under sources are
third-party references. None was regenerated or republished as our paper.

## Branches

At the initial review, 121 of the 126 non-default remote heads were
ancestors of main. There were no open pull requests. The five remaining
heads were compared by path and theorem, since a different commit hash
alone does not show whether a result is missing.

| Head | Disposition |
| --- | --- |
| Q006, `bc5151b` | The Lean file is identical. The main [rule comparison](../research/work/Q006/published/rule-correspondence.md) distinguishes appending an older declaration from inserting a fresh one. |
| Q081, `d5f7d26` | Keep the branch. The [independent replay](../research/work/Q081/quiet-body/attempt.md) fetches it explicitly. |
| Q090, `83840ae` | The alternative construction left a conversion under two universal binders open. [C129](../research/claims/C129.md) proves the numerical scheme pointwise, including zero and both bracketings. The earlier observer used the existing treeObserver theorem. |
| Q108, `66ed6d4` | Integrate the captured-result proof and its limits. See below. |
| Q109, `ca5eeee` | The telescope views are identical. The separate generic decision splits zero and positive spines. [Q109Separation](../formal/Problem5/Work/Q109Separation.lean) handles those cases with a more general seed and supplies the original theorem. |

The additional local Q094 merge does not add a missing theorem. Its
Q091 open-marked work is already represented in main. Retain local
worktrees and all changes in them. For remote cleanup require an exact
ancestor of main, a completed investigation, no live consumer or open
pull request, and no conflicting local progress. Keep branch tips with
uncertain ownership. Active size work remains separate.

### Cleanup readback

The remote inventory went from 127 to 43 branches. All 84 removed tips
were ancestors of the starting main, attached to closed investigations
without open PRs. Local branches and worktrees were preserved. Two
merged branches still have live links in issue discussions (Q082
rebuild and Q091 captured), and the Q099 client-protocol checkout has
local changes. Those branches were retained. The atomic deletion
required each reviewed tip to match. A second remote listing confirmed
the exact difference and unchanged surviving tips.
[Retired refs and commits](retired-branches.tsv)

## Q108

[Integration scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/110#issuecomment-7674030543).
The [source](../formal/Problem5/Work/Q108UnaryReserve.lean) and
[handoff](../research/work/Q108/unary-reserve/result.md) come from
`66ed6d43e408722ff9aa0f91b9a915b543410556`. The program must pass
the effect check with peel and push. The closure ignores its parameter
and returns its captured seed. The rigid derivation assigns the supplied
client D → ∀X.X→X. The reserve pair (0,0) is for the whole client.
The discarded program may have a different effect, for example (0,2)
in the duplicated control. The separate bottom typing alone would not
establish the rigid result. Arbitrary unary closures remain open. In the original handoff,
“ground seed” describes the role in the simple source derivation.
The target proof assigns that seed the fresh type X. Independent
review confirmed the scope and the distinction between the two typings.

From formal, `LEAN_NUM_THREADS=1 lake build Problem5.Work.Q108UnaryReserve`
and `lake env leanchecker Problem5.Work.Q108UnaryReserve` passed from
a clean dependency directory. All nine public theorems report propext
and Quot.sound on Lean 4.33.1.

## Issue review

The starting inventory had 23 open issues. The existence coordination
task [#13](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/13)
and the request for a sound unrestricted negative invariant
[#4](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/4)
are answered by [C139](../research/claims/C139.md), [C140](../research/claims/C140.md)
and [C141](../research/claims/C141.md). The fixed-observer variant remains
in [Q033](../research/questions/Q033.md). The ledger also had Q051 open
after issue 58 closed. [C059](../research/claims/C059.md) answers its
direct question and [Q045](../research/questions/Q045.md) explains the
general one-conflict result.

Keep the other investigations open. In particular, replacing a specific
piece of the published counterexample, the reverse rule comparisons,
the literal-family proof and the full mixed-deletion classification
have distinct obligations. The [size-15 investigation](../research/questions/Q118.md)
still requires all finite decisions and the final universal theorem.

## Follow-up on the two older working copies

[Review scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/13#issuecomment-7680383239)
and [excerpt scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/13#issuecomment-7680413694).
Compared with `608c917`. Both originals and their branches remain intact.

**Q090.** The untracked outline on `83840ae` proposes an arbitrary-kind
unary induction followed by a two-sided induction on the original
tree, with the same declaration used at both calls. Its three-leaf
control is ((2 3) 2), of value 512. It lists the application conversion
as an obligation. The branch's observer delegates to the general
tree observer. On main [C127](../research/claims/C127.md) supplies the
unary step. [C129](../research/claims/C129.md) proves the stronger
exact declaration by pointwise conversion, including zero, 512
and the opposite bracketing of value 64. See
[treeBidir, common and observer](../formal/Problem5/Work/Q090PointwiseTree.lean).
The plan adds no missing result. Its file digest is
`3b00a65ea09722827bde10a2695b059c65f4aa5c6ff66b87c0cd5136a208ef89`.

**Q099.** The protocol implementation at `f499cfc` and main has identical
Git blob `fa45b5a36f30688a3e981a6a75e82366fd732f63`.
[consume](../formal/Problem5/Work/Q100ProtocolPending.lean) uses both
steps. [rule](../formal/Problem5/Work/Q100TwoHeadTyping.lean) supplies
a stable, proper declaration for arbitrary typed heads and pending
operands. Main's [open proof](../formal/Problem5/Work/Q091OpenMarked.lean)
uses EnvBy, MarkedBy and Rule. This is the route used by
[C125](../research/claims/C125.md) and [C126](../research/claims/C126.md).

The local edit instead augments the original environment with a second
admissible family. It retains the protected-binder condition. At fixed
selection and demand predicates it assumes closure under renaming,
replay for selected **variables** and transfer of every original
supplier typing to the enlarged environment. Under these assumptions
typingWithExtra gives a proper System F type in the given open context
at zero pending arguments. The transfer assumption is substantial.
Rule quantifies over arbitrary typed heads and requires stability,
so the two interfaces have different hypotheses.

The original file's SHA-256 is
`3c6fbc01a466a811638a8beff0d6da22bf26d1f746c345bed27259430a0644cd`.
An isolated copy passed Lean 4.33.1 and kernel replay against its
existing dependencies. The [review excerpt](q099-extra.lean.inc)
retains only the five extra declarations. It omits the draft's
visibility edits and leaves the audited module unchanged. The excerpt
is outside the formal imports and awaits independent review before
any use. It makes no change to the status of Q099 or the minimum.
A fresh source archive of `540d51d` built the dependencies and
passed kernel replay of the excerpt with the current module.
Both versions of typingWithExtra used propext, Classical.choice
and Quot.sound. Both original file hashes matched after the checks.
For a separate replay from a clean source archive, use the following
commands inside its `formal` directory.

```sh
export LEAN_NUM_THREADS=1
cat Problem5/Work/Q091OpenMarked.lean ../reviews/q099-extra.lean.inc > Extra.lean
lake build Problem5.Work.Q080DelayedTyping
lake env lean -DwarningAsError=true Extra.lean -o .lake/build/lib/lean/Extra.olean
lake env leanchecker Extra
printf '%s\n' 'import Extra' '#print axioms Problem5.Work.Q091OpenMarked.typingWithExtra' | lake env lean --stdin
```

**Separate ongoing work.** The size-15 question in the earlier
snapshot was resolved by [C172](../research/claims/C172.md) and
the marked-call family by [C173](../research/claims/C173.md).
The size-16 coverage development at `641b567` and size-17 unary
and table work at `631d97e` and `696e3e1` were in active verification
at this comparison. The [size-17 scan](../research/work/Q110/seventeen/attempt.md)
on main is experimental. The older drafts supply no size bound.

## Follow-up after the exact minimum, 14 December 2026

[4f64f43](https://github.com/mhenglein/TLCA-5-positive-recursive-types/commit/4f64f43acc279ca6cc76c1b076a05a93ea4b2b0e)
published the minimum theorem, proof and matching nine-page paper.
The size-16 and size-17 work listed above is now integrated. See
[C176](../research/claims/C176.md), [C180](../research/claims/C180.md)
and [C183](../research/claims/C183.md). The GitHub contents of the
README, TeX, PDF, ZIP, new proof links, claim and replay were checked
against the integration tree. [Q110](../research/questions/Q110.md)
is resolved. The classification of all minimizers is separate.

[Cleanup scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7685478057).
After closure of #112 and #120 the final five refs in the
[retirement record](retired-branches.tsv) qualified for removal.
The [lower and finite proof releases](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7465468072),
[compact and shorter term releases](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7465022320)
and [negative replay release](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/120#issuecomment-7484561062)
predate the final integration. The five tips were ancestors of main.
All corresponding local checkouts were clean at those same commits.
There were no open PRs or live branch dependencies. A dry run and
atomic deletion used exact expected tips. Readback verified just
those five removals, from 43 to 38 remote branches, and unchanged
local tips. No local checkout was removed. Eighteen other issues
remain open, including the mixed edits of the 24-node witness.
