# Positive recursive types versus System Fω

[Read the paper (PDF)](paper/separation.pdf) · [Editable LaTeX](paper/separation.tex) · [Standalone source (ZIP)](paper/separation-source.zip) · [Lean proof](formal/Problem5/Solution.lean)

**Can positive recursive types type a pure lambda term that unrestricted Curry-style System Fω cannot type?** Yes. The paper gives a closed 28-node example. Lean checks both the positive typing and the impossibility of any Fω typing for that same term, at every finite kind order.

Paweł Urzyczyn [posed TLCA Problem 5 in 1993](https://tlca.di.unito.it/opltlca/opltlcasu12.html). His earlier example 22K separates positive recursive types from System F, but admits an Fω typing. [Sources and prior work](sources/README.md)

## How small can the term be?

The [smallest verified example](research/claims/C182.md) has **20 nodes**. Count each variable occurrence, application and lambda once.

```text
I = λv.v
U = λg y.g (λz.g (g (y z)))
N = (λx.x (x I)) U
```

With R = μX.o→X and G = R→R, N has positive type G. The key step is that **the result of x I is the next input to x**. Tracking its domain back to y forces an impossible arrow count in the case the earlier proof handled with a separate argument. [Source typing](formal/Problem5/Work/Q110Double.lean) · [Fω exclusion](formal/Problem5/Work/Q110DoubleBound.lean)

**The minimum is between 18 and 20 nodes.** Lean covers every size through 17. The [size-15 proof](research/claims/C172.md) covers all in-scope variable choices with two tests, 642 typings and 27,724 exclusions. The [size-16 proof](research/claims/C176.md) uses 28,430 further certificates. At [size 17](research/claims/C180.md), Lean checks every remaining split against two tests and 34,503 certified terms.

**What remains open.** Does a separator exist at 18 or 19 nodes? Removing the middle call to g gives an [18-node term with both typings](formal/Problem5/Work/Q110DoubleControl.lean). The earlier [24-node construction](research/claims/C144.md) is still minimal within its [four-call family](research/claims/C173.md). [Structural results and open cases](research/questions/Q110.md)

## Check the proof and paper

Use Lean 4.33.1 with Lake, Python 3.11 or later, Tectonic 0.17.0 and Poppler. From the repository root run

```sh
./standalone/check.sh
python3 scripts/check_paper.py
```

The first command replays the two standalone proofs for 28 nodes. The second checks the source archive, compiles it in a clean directory and compares the text, links and pinned Lean references with the published PDF.

For the 20-node result, run `cd formal && LEAN_NUM_THREADS=1 lake build Problem5.Work.Q110DoubleBound` in a separate shell. See the [kernel and axiom checks](research/work/Q110/double/attempt.md) and [dedicated lower-bound replay](research/work/Q110/coverage-seventeen/attempt.md).

To build the paper alone, unpack the [source archive](paper/separation-source.zip) and run `tectonic separation.tex`. The bibliography is included. After editing the source in this repository, run `python3 scripts/check_paper.py --build` to refresh the PDF and ZIP.

[Standalone instructions](standalone/README.md) · [Full Lean audit](formal/README.md) · [Current results and open questions](STATE.md) · [Research index](research/INDEX.md) · [Reviews](reviews/) · [Contributing](CONTRIBUTING.md)

This project started from the [research template](https://github.com/mhenglein/frontier-research-template/tree/d1d207edf44fa5545d032655e00a71f520f3d2f6). Please cite the [repository revision](CITATION.cff) and original sources separately. The [license](LICENSE) covers project material. Third-party sources retain their own rights.
