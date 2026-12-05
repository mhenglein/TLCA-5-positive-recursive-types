# Independent check of the closed head-normal theorem

Two implementations type the possibly nonnormal arguments of the bound head. The independent implementation carries the residual type after the current stack of applications. Both give the same whole-term statement when combined with the argument scopes, local quietness and client reconstruction used in C101. [Production theorem](../../../../formal/Problem5/Work/Q081HeadNormal.lean) · [Independent Lean source](https://github.com/mhenglein/positive-recursive-types/blob/d5f7d26c1ffef704ba3ac79ab56f2993c6ec1c40/formal/Problem5/Work/Q081QuietBody.lean) · [Author's derivation notes](https://github.com/mhenglein/positive-recursive-types/blob/d5f7d26c1ffef704ba3ac79ab56f2993c6ec1c40/research/work/Q081/quiet-body/attempt.md)

Run the following from this checkout. The fetch makes the independent commit available to a fresh clone.

```sh
git fetch origin codex/q081-quiet-body
python3.12 research/work/Q081/quiet-body/replay.py
```

The replay reads the outer theorem and the second argument proof at their recorded Git revisions. It instantiates the same wrapper with the independent context predicate and synthesis lemma, then asks Lean to check it from source. The whole theorem reports `propext`, `Classical.choice` and `Quot.sound`. The shared outer construction remains the same in both checks. [Replay script](replay.py)
