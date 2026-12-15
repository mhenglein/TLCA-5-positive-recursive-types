# Positive recursive types versus System Fω

[Read the paper (PDF)](paper/separation.pdf) · [Editable LaTeX](paper/separation.tex) · [Standalone source (ZIP)](paper/separation-source.zip) · [Lean proof](formal/Problem5/Solution.lean)

**Can positive recursive types type a pure lambda term that unrestricted Curry-style System Fω cannot type?** Yes. Among closed terms the minimum is **18 nodes**, with **exactly two** examples up to renaming bound variables. Lean checks the classification for arbitrary finite kind orders.

Paweł Urzyczyn [posed TLCA Problem 5 in 1993](https://tlca.di.unito.it/opltlca/opltlcasu12.html). His earlier example 22K separates positive recursive types from System F, but admits an Fω typing. [Sources and prior work](sources/README.md)

The [28-node argument](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/55fa3d61ce62e64aee808d738212f4a0bb5561e7/research/claims/C141.md) is recorded in this repository’s history on 6 December 2026. [Xuyang Peng’s separate solution](https://hexagonmath.org/2612.01529v1), dated 13 December, uses a different term and proves optimal counts of redexes, folds and unfolds. The classification below minimizes total syntax nodes among closed terms. These dates alone do not establish priority of public disclosure.

## The two smallest separators

```text
B = λg y.g (y (g (λz.y)))
W = λa.(λx.x (x a)) B
V = (λx a.x (x a)) B
```

These are **all** the closed 18-node separators up to renaming bound variables. W starts with a lambda and V with an application. Each takes one β-step to λa.B (B a). The typing comparison always uses the original term. [Classification](research/claims/C186.md) · [Both witnesses](formal/Problem5/Work/Q120Pair.lean) · [Lean theorem](research/work/Q120/Q120Complete.lean)

Each term has seven variable occurrences, six applications and five lambdas. With R = μX.o→X and H = R→o, both have positive type H→H. The two calls to g use y in opposite ways. The argument λz.y adds an arrow. The call y (…) consumes one. Passing the result of x a back to x prevents polymorphic instantiation from resolving that conflict. [Proof for W](research/claims/C183.md) · [Moving the binder](research/claims/C184.md)

**Why the list is complete.** After any initial lambdas, the first redex of a least closed separator must use its parameter at least twice. This and other necessary conditions restrict the terms to check. Lean verifies every remaining case in [one traversal at size 18](research/work/Q120/simplification/README.md#argument). If a smaller closed separator existed, a least one could be extended to size 18 by adding unused outer lambdas. It would still occur in the traversal. V has no outer lambda and W uses its outer binder. Neither can be such an extension.

The [original minimum proof](research/claims/C183.md) works up from [size 15](research/claims/C172.md) through [16](research/claims/C176.md) and [17](research/claims/C180.md). A [separate computer-assisted classification](research/claims/C185.md) starts from that bound. Two enumerators agree on all 30,985 subjects left after the graph tests in that approach.

**Starting with the identity requires 20 nodes** in the family (λx.x (x I)) U with I = λv.v and U closed. Lean rules out all 31,092 choices of U at size 11. The two 18-node separators have different syntax, and [C182](research/claims/C182.md) attains 20. [Family minimum](research/claims/C187.md) · [Lean exclusion and replay](research/work/Q120/identity19/README.md)

## Check the proof and paper

**Check the full 18-node classification** from the repository root with Lean 4.33.1, Lake and Python 3.11 or later.

```sh
python3 -Bu scripts/check_q120.py
```

The default [smaller proof](research/work/Q120/simplification/README.md#reproduction) checks the two witnesses and excludes every other case. It runs the general audit and controls, generates 120 modules, checks each with Lean and leanchecker, then checks the final statements and their axioms. The command prints the directory containing the results. It uses four workers. Use `--jobs 1` to limit memory.

For an independent run of the [original 754-module proof](research/work/Q120/kernel.md#reproduction), use `python3 -Bu scripts/check_q120.py --original`. Both paths use the same final theorem and coverage proof. See the [independent review](research/work/Q120/simplification/review.md) for the coverage and axiom checks.

For the general proofs and witnesses alone, run `python3 -B research/work/Q120/audit.py`. This omits the generated classification. The [earlier minimum proof](research/work/Q110/residual18/attempt.md) has a separate replay. Run `./standalone/check.sh` for the original 28-node solution.

**Check the paper** with Tectonic 0.17.0 and Poppler. Run `python3 scripts/check_paper.py` to rebuild the paper from the source archive and compare the text, links and pinned Lean references.

To build the paper alone, unpack the [source archive](paper/separation-source.zip) and run `tectonic separation.tex`. The bibliography is included. After editing the source in this repository, run `python3 scripts/check_paper.py --build` to refresh the PDF and ZIP.

[Standalone instructions](standalone/README.md) · [Full Lean audit](formal/README.md) · [Current results and open questions](STATE.md) · [Research index](research/INDEX.md) · [Reviews](reviews/) · [Contributing](CONTRIBUTING.md)

This project started from the [research template](https://github.com/mhenglein/frontier-research-template/tree/d1d207edf44fa5545d032655e00a71f520f3d2f6). Please cite the [repository revision](CITATION.cff) and original sources separately. The [license](LICENSE) covers project material. Third-party sources retain their own rights.
