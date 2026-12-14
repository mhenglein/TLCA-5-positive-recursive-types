# Positive recursive types versus System Fω

[Read the paper (PDF)](paper/separation.pdf) · [Editable LaTeX](paper/separation.tex) · [Standalone source (ZIP)](paper/separation-source.zip) · [Lean proof](formal/Problem5/Solution.lean)

**Can positive recursive types type a pure lambda term that unrestricted Curry-style System Fω cannot type?** Yes. The paper gives a closed 28-node example. Lean checks both the positive typing and the impossibility of any Fω typing for that same term, at every finite kind order.

Paweł Urzyczyn [posed TLCA Problem 5 in 1993](https://tlca.di.unito.it/opltlca/opltlcasu12.html). His earlier example 22K separates positive recursive types from System F, but admits an Fω typing. [Sources and prior work](sources/README.md)

## How small can the term be?

The [smallest verified example](research/claims/C144.md) has **24 nodes**. Count each variable occurrence, application and lambda once, after expanding the abbreviations below.

```text
I = λv.v
F = λg y.g (λz.g (g y))
M = λa.(λf.f (λr.r (a (f I)))) F
```

With R = μX.o→X and G = R→R, M has positive type (G→o)→G. Both calls to f must share one declaration. The two ways F calls its input impose incompatible requirements on that declaration in Fω. [24-node proof](formal/Problem5/Work/Q110Identity.lean)

**The minimum is between 17 and 24 nodes.** Lean rules out every size through 16. The [size-15 proof](research/claims/C172.md) covers all in-scope variable choices using two tests and the exact tables of 642 typings and 27,724 exclusions. At [size 16](research/claims/C176.md), any separator would be a smallest one. Structural restrictions then reduce the proof to two tests and 28,430 checked cases.

**Why the call to r matters.** Suppose both bodies of (λf.C) (λg.B) use only variables as functions, and f takes only variables or lambdas. Even with arbitrary leading lambdas, separation [requires a call](research/claims/C174.md) to the first binder of some lambda passed to f. The example above makes exactly one such call. The [four marked calls](research/claims/C173.md) in that construction already force a minimum of 24 in their family.

**What remains open.** The [size-17 tables](research/claims/C175.md) rule out all 34,503 listed terms. The [coverage proof](research/work/Q110/coverage-seventeen/attempt.md) still needs the remaining finite checks. [Other restrictions and searches](research/questions/Q110.md)

## Check the proof and paper

Use Lean 4.33.1 with Lake, Python 3.11 or later, Tectonic 0.17.0 and Poppler. From the repository root run

```sh
./standalone/check.sh
python3 scripts/check_paper.py
```

The first command replays both Lean proofs. The second checks the source archive, compiles it in a clean directory and compares the text, links and pinned Lean references with the published PDF.

To build the paper alone, unpack the [source archive](paper/separation-source.zip) and run `tectonic separation.tex`. The bibliography is included. After editing the source in this repository, run `python3 scripts/check_paper.py --build` to refresh the PDF and ZIP.

[Standalone instructions](standalone/README.md) · [Full Lean audit](formal/README.md) · [Current results and open questions](STATE.md) · [Research index](research/INDEX.md) · [Reviews](reviews/) · [Contributing](CONTRIBUTING.md)

This project started from the [research template](https://github.com/mhenglein/frontier-research-template/tree/d1d207edf44fa5545d032655e00a71f520f3d2f6). Please cite the [repository revision](CITATION.cff) and original sources separately. The [license](LICENSE) covers project material. Third-party sources retain their own rights.
