# Kernel verification of all 18-node cases

[Argument](../../claims/C186.md) · [Final statements](Q120Complete.lean) ·
[Independent review](../../../reviews/q120-kernel.md) ·
[Different traversal](coverage.md)

The conclusion is `Problem5.Work.Q120Complete.classification`.
Its sole argument is a pure term. It takes no table, test outcome
or lower bound as a hypothesis. The file is the **last** module of
the replay. To see the smaller general proofs alone run [audit.py](audit.py).

## Reproduction

Use the pinned Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Lake and Python 3.13.13.
The general modules are from
`6153bfdf0c9d02a0465fd1e00272125221961737`. The replay sources are
from `30f02a86226d0bb12d1f2d49699eb7259f860b6c`. Run from the repository root.

```sh
set -eu
export LEAN_NUM_THREADS=1
dir=research/work/Q120
out=$(mktemp -d)
nice -n 16 python3 -B "$dir/audit.py"
(
  cd formal
  nice -n 16 lake env lean --run "../$dir/export.lean" > "$out/export"
)
nice -n 16 python3 -B -u "$dir/replay.py" all "$out/export" "$out/full"
cat "$out/full/axioms.log"
```

This is a long serial check. The generated Lean sources are deterministic. Each
generated module has a separate 1,800-second limit for compilation
and for leanchecker. Keep the source checkout and toolchain unchanged.
A fresh run can also use `generate`, `prove`, then `join` instead of
`all`, in that order, with the same paths. For interruption recovery
within a single run, use `all` with `--resume` at the end of the command.
The runner compares the Lean version, regenerated source and saved
object hashes. These local receipts are only for resuming the same
build. Start in a fresh directory for independent verification.
No generated sources or binary imports are required from another run.

## Why these decisions suffice

### Whole shapes

First apply the same [syntax restrictions](../../claims/C185.md#proof).
On a shape, try the [depth test](../../../formal/Problem5/Work/Q118CoverageDepth.lean)
and two further tests, each proved for every filling in scope.

* [Q120Flexible](../../../formal/Problem5/Work/Q120Flexible.lean)
  uses a family of finite schemes. Bottom, I, the first projections
  on two and three arguments, and constants returning family members
  accept arbitrary arguments. Applying a member to another member
  returns a member. A successful shape calculation witnesses finite
  inference. Its Boolean payload says whether family membership is
  also guaranteed. For one, two or three lambdas followed by one
  variable, a reference to the outermost of those binders gives I, K or the three-argument
  projection. Otherwise the outermost binder is unused.
* [Q120Arity](../../../formal/Problem5/Work/Q120Arity.lean) uses a
  common lower bound r for the declarations in a context. Power
  zero holds at any type. Power n+1 at ∀X.X→T requires power n at T.
  This is preserved by substitution, so each application consumes
  one unit at any well-kinded argument type. At a redex give the
  binder the argument type and use the smaller bound. At an
  abstraction first try a fresh type variable with common bound zero.
  Generalization then adds one. Otherwise use a fixed input of power
  r and assign zero as the resulting bound. The empty context allows
  any initial r. This check uses 18. The number does not bound the
  permitted kinds, types or derivations of Fω.

The [remaining list](../../../formal/Problem5/Work/Q120Kernel.lean)
tries finite inference on actual terms and leaves ordinary typing
to explicit certificates. For a closed separator in the original candidate
list, the three shape tests and the individual inference must fail.
Thus it occurs in this new list. This implication only needs to hold
for separators. The two residual lists differ.

### Equality and evidence

1. [export.lean](export.lean) supplies possible shapes and terms.
   [partition.py](partition.py) arranges them into batches of weight
   at most 570 or a single heavier shape, with at most 144 shapes per
   batch and ten batches per module. Weight is two plus the number of
   enumerated assignments. The kernel decides that flattening the
   traversal over the literal shapes gives exactly the literal term
   list. The check also covers an empty list.
2. [hints.py](hints.py) proposes a hint per term. The
   [checker](../../../formal/Problem5/Work/Q120Hints.lean) checks every
   selected merge using the current equations. Two arrow heads must
   coincide before the indicated pair of children can be identified.
   Every original solution must still solve the changed equations.
   Each move names an equation and one of its edges. Require the
   current site to be its head, a return to the start and an odd
   count of input edges. Soundness needs closure, obtained from the
   separator hypothesis. For the other hints use the strict, unary
   or direct checks of [C185](../../claims/C185.md). Each proof batch
   covers at most 72 pairs. The kernel compares the term list of the
   joined evidence with the first step's actual list.
3. [join.py](join.py) combines the blocks. For long operators
   the [piece generator](../../../formal/Problem5/Work/Q120Parts.lean)
   splits the enumeration along the initial lambdas and by application left
   size, to depth max(i−12,0). The flattened list is proved equal
   to the original shape traversal. Each nonempty split requires
   the actual piece count and one list equality per piece, including
   empty pieces. Every entirely empty split requires equality of the
   original shape list to the empty list. The final rectangular
   statement includes all k from 0 to 10 and i from 0 to 15.
4. [Q120Padding](../../../formal/Problem5/Work/Q120Padding.lean)
   converts the rectangle to a proof for each original candidate
   list. Its `minimum` theorem uses a least smaller separator and
   unused outer binders to derive the lower bound. The original
   [coverage theorem](../../../formal/Problem5/Work/Q120Coverage.lean)
   now applies to every closed separator of size 18. The [last module](Q120Complete.lean)
   also gives the [named result](names.md) and the equivalence with
   global leastness.

The generated proofs use `decide +kernel` for the finite equalities.
The Python code chooses data and arranges proofs. Changing a proposed
list cannot change what its equality is required to prove. No compiler
evaluation axiom is used. The formal proof is independent of the
C++ census, the numerical controls below and the old generated
lower-bound tables.

## Run controls

The deterministic export has SHA-256
`dbeb9610163d110a6276e6c9427cca69ca486f07fa0c5e806e313be6db9278dc`.
The export includes 117,979 shapes before the uniform tests. After
those tests and the surface restrictions there are 944,608 assignments.
There are 393 pieces, including 165 nonempty ones. Of the 176 splits,
62 are nonempty. The first 345 modules check 2,485
batches. The next 345 check 2,756 batches of hints.

| Verdict in the second traversal | Subjects |
|---|---:|
| Odd walk | 108,473 |
| Strict System F proof | 79,876 |
| Unary proof | 261 |
| Literal list of C184 | 25 |
| **Total** | **188,635** |

The optional [comparison](crosscheck.py) requires the raw scan and
evidence files from [the first evaluation](coverage.md). Set `first`
to that run's output directory. Use `out` from the replay above.

```sh
nice -n 16 python3 -B research/work/Q120/crosscheck.py "$first/raw18" "$first/evidence" "$out/export"
```

This diagnostic checks closure, size and distinctness of the
188,635 exported terms. It compares them by literal syntax with
the already verified first-run data. It only reads the verdict tag
of each earlier certificate. The second traversal skips 6,323 earlier odd cases and 3,109 earlier strict
cases on uniformly handled shapes. It retains a further 52,286
subjects since it omits the ordinary test. It keeps all 261 unary
and 25 direct cases. W occurs at (1,6) in block 0123 and V at (0,7)
in block 0226. In export order the 188,635 prefix words, one per line
with LF, have SHA-256
`902baeabcd76c1cd43bbf4e95f5fe9e4ecedbab0bcc1809bd20b06dc8c5041ab`.

### Replay and axiom audit

**PASS, 14 December 2026.** The 345 generation modules ran first.
The runner then regenerated their source, checked those local receipts
and finished the proof and join stages in the same directory. The
corresponding commands are `generate` and `all` with `--resume` on the
second command. All **754** modules compiled with warnings as errors
and passed leanchecker. The recorded times for these modules add to
about 107 minutes compiling and 83 minutes in leanchecker. The
generated source and library used about 3.7 GB together on this run.
Times and sizes are machine-dependent.

| Completed stage | Cumulative modules | Cumulative source SHA-256 |
|---|---:|---|
| Generation | 345 | `2fd08f5d15b843739344bb6b0be9144c7db12b41b3a620c140642b1f9ad66d2c` |
| Certificates | 690 | `b63198d027c9bf21a4a755957138ce0429c24969e62e1249cfee73612bb70f32` |
| Splits, rows and final theorem | 754 | `604081c69b20a538fd53d941079a5e5d987c5a1dfe57d7a2850f16972d400f4f` |

For each generated source in module order concatenate its file name
including `.lean`, a zero byte and its bytes. Hash this stream with
SHA-256. The digests cover the generated sources including the copy
of Q120Complete. The general library and scripts are pinned by the
commits above. Re-reading the 754 sources and compiled objects
matched every receipt. The generated files contain 6,041 finite
decisions with `decide +kernel`.

[replay.py](replay.py) reads the actual statements and axiom lists
after the last module. The following declarations use exactly
propext, Classical.choice and Quot.sound.

* `Q120Rows.rows` and `Q120Complete.exhaustive`.
* `Q120Complete.minimum`, `classification`, `named` and `least`.
* `Q120Complete.two` and `profile`.

`Q120Complete.common` uses no axioms. The first equivalence is
literally the following in the open namespaces of the last module.

```lean
theorem classification (m : Term) :
    (InScope 0 m ∧ nodes m = 18 ∧ Positive.Typable m ∧ ¬ Omega.Typable m) ↔
      m = witness ∨ m = second
```

The only variable is m. Here witness is W, second is V, and
`Least` compares the given term with every closed separator.
[Q120Pair.pair](../../../formal/Problem5/Work/Q120Pair.lean) supplies
the two assignments and the two unrestricted impossibility proofs.

### Clean source check

A fresh checkout at `30f02a86226d0bb12d1f2d49699eb7259f860b6c`
rebuilt the general proofs from source. All 160 project objects of
that build matched the corresponding imports used by the full replay
byte for byte. The 16 module replays, the 42 exact axiom comparisons,
the controls and the 145,781-case executable sweep passed again.
The export matched byte for byte. Regenerating all 754 source files
from this fresh export and the committed generators matched every
file compiled above, in the same order. The clean check compared
those sources with the replayed ones. It did not repeat three hours
of identical generated-module compilation and kernel replay.

### Pilots

A large direct kernel decision was stopped for memory use. Its result
is unknown. An early negative batch of 100 terms passed but used
about 3.54 GB. Splitting shape lists and supplying just the needed
merges avoids relying on either pilot. The controls in
[controls.lean](controls.lean) check short lists, incorrect merges,
wrong start sites and lengths of the largest splits. They also
recompute the two winning shapes without the generated lists,
confirm W among 46 residuals and V among 15, and check that deleting
either changes the corresponding list.
