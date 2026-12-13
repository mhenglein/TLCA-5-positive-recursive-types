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
