# Positive recursive types versus System Fω

[Read the paper (PDF)](paper/separation.pdf) · [Editable LaTeX](paper/separation.tex) · [Standalone source (ZIP)](paper/separation-source.zip) · [Lean proof](formal/Problem5/Solution.lean)

**Can positive recursive types type a pure lambda term that unrestricted Curry-style System Fω cannot type?** Yes. The smallest closed example has **18 nodes**. Lean checks both the positive typing and the impossibility of any Fω typing for that same term, at every finite kind order.

Paweł Urzyczyn [posed TLCA Problem 5 in 1993](https://tlca.di.unito.it/opltlca/opltlcasu12.html). His earlier example 22K separates positive recursive types from System F, but admits an Fω typing. [Sources and prior work](sources/README.md)

## The two smallest separators

```text
B = λg y.g (y (g (λz.y)))
W = λa.(λx.x (x a)) B
V = (λx a.x (x a)) B
```

These are **all** the closed 18-node separators up to renaming bound variables. W starts with a lambda and V with an application. Each takes one β-step to λa.B (B a). The typing comparison always uses the original term. [Classification](research/claims/C185.md) · [Both witnesses in Lean](formal/Problem5/Work/Q120Pair.lean)

Each term has seven variable occurrences, six applications and five lambdas. With R = μX.o→X and H = R→o, both have positive type H→H. The two calls to g use y in opposite ways. The argument λz.y adds an arrow. The call y (…) consumes one. Passing the result of x a back to x prevents polymorphic instantiation from resolving that conflict. [Proof for W](research/claims/C183.md) · [Moving the binder](research/claims/C184.md)

**Why 18 is minimal.** Every smaller closed term with a positive typing also has an Fω typing. At [size 15](research/claims/C172.md), Lean covers every in-scope variable choice with two tests, 642 typings and 27,724 exclusions. [Size 16](research/claims/C176.md) uses 28,430 further certificates. At [size 17](research/claims/C180.md), Lean checks all remaining splits against two tests and 34,503 certified terms. [Exact minimum](research/work/Q110/residual18/Q110ExactMinimum.lean)

**Why the list is complete.** A Lean proof reduces the question to a finite test. The [computer-assisted check](research/work/Q120/coverage.md) passes all 176 splits. Two enumerations agree on the entire set of 30,985 terms remaining after graph tests. Lean checks a typing or a match with W or V for every one of them. The [next question](research/questions/Q120.md) concerns a 19-node term with an identity seed.

## Check the proof and paper

Use Lean 4.33.1 with Lake, Python 3.11 or later, Tectonic 0.17.0 and Poppler. From the repository root run

```sh
(cd formal && LEAN_NUM_THREADS=1 lake build Problem5.Work.Q110Minimum && lake env leanchecker Problem5.Work.Q110Minimum)
python3 scripts/check_paper.py
```

The first command builds and kernel-checks the 18-node witness. The [minimum replay](research/work/Q110/residual18/attempt.md) also requires the [separate finite proof](research/work/Q110/coverage-seventeen/attempt.md). The second command rebuilds the paper from the source archive and compares the text, links and pinned Lean references. Run `./standalone/check.sh` for the original 28-node solution.

To build the paper alone, unpack the [source archive](paper/separation-source.zip) and run `tectonic separation.tex`. The bibliography is included. After editing the source in this repository, run `python3 scripts/check_paper.py --build` to refresh the PDF and ZIP.

[Standalone instructions](standalone/README.md) · [Full Lean audit](formal/README.md) · [Current results and open questions](STATE.md) · [Research index](research/INDEX.md) · [Reviews](reviews/) · [Contributing](CONTRIBUTING.md)

This project started from the [research template](https://github.com/mhenglein/frontier-research-template/tree/d1d207edf44fa5545d032655e00a71f520f3d2f6). Please cite the [repository revision](CITATION.cff) and original sources separately. The [license](LICENSE) covers project material. Third-party sources retain their own rights.
