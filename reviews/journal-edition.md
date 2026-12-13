# Manuscript and source package review

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/13#issuecomment-7676135408).
The starting revision was `0c44dbb02d1f3452427df36433407c214011602d`.
The [preceding edition](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/0c44dbb02d1f3452427df36433407c214011602d/paper/separation.pdf)
had four pages. The new [reading copy](../paper/separation.pdf) keeps the
same public path. The [source](../paper/separation.tex) includes the
bibliography. The [archive](../paper/separation-source.zip) includes
that file and instructions. No custom style files or figures are needed.

## Scope and fidelity

There is one paper. The derivation notes and third-party references
remain separate. The previous paper had no author byline. The software
credit follows CITATION.cff and does not assign paper authorship.

The comparison covers the four literal expressions and their binder
scopes, the 28-node count and positive recursive derivation, the named
target judgment in arbitrary finite contexts, the shared declaration
and independent substitutions, the zero and one gaps, and both endpoint
case splits. The example with a unary type constructor explains how
substitution can increase the count. The separate 24-node example agrees
with [the formal witness](../formal/Problem5/Work/Q110Identity.lean).
No provisional minimum enters the proof. All five references and all
33 distinct external destinations in the earlier PDF are retained.

## Checks

The [paper checker](../scripts/check_paper.py) builds in a fresh directory
using only the archived source. Tectonic 0.17.0 and Poppler check the PDF
against a new build. Text and link positions by page must match. Pinned
Lean line references must point to their declarations. The checker rejects
a stale archive, different page counts, missing glyphs, unresolved
references and overfull boxes. It does not prescribe a page count.

An early draft left two references alone on the last page. The final
verification section removes redundant subheadings. The checker caught
an overfull reproduction paragraph during revision. The final six A4
pages passed inspection, including the rules, arrow counts, table,
commands, references and page transitions. The source file and the
archive member match byte for byte. The problem statement is unchanged.
Only the link caption in its formal status section lost a page count.

The earlier clean standalone run replayed the 28-node proof and verified
14 axiom sets. No Lean source changed in this edition. The two source
trees used by that run and this edition agree throughout `standalone/`.
Run `./standalone/check.sh` and `python3 scripts/check_paper.py` from
the repository root. To typeset without Lean or Git, extract the source
ZIP and run `tectonic separation.tex`.

Independent internal reading checked the shared declaration, endpoint
bounds and named versus indexed scope against Lean. The final text makes
the quantifiers explicit, defines exactness, and distinguishes the
standalone proof from the newly linked 24-node declaration. A separate
reader checked layout, attribution and the standalone package. The
last changes were rebuilt and all six pages inspected again.

The first clean reproduction at `27e6f42` passed the paper and repository
checks. Experiment E003 reached its 600-second wall limit on a busy
machine, so that run was inconclusive. The final replay keeps the same
limit and inputs.
