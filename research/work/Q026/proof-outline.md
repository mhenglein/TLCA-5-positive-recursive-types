# Q026 proof outline · Finite telescope and rigid-head cases

1. Use `literalArrowElim` to reduce the literal identity at an arrow whose output is itself an arrow to an `Elim` path for the declared variable.
2. Induct on the finite `Elim` derivation. Conversion composes with the induction hypothesis. Instantiation has a preceding path ending at a universal. The induction hypothesis then contradicts the rigid-input predicate.
3. Build the converse by the zero-length `Elim.base` path followed by a single constructor conversion.
4. For the indexed selector family, open its three universal binders. The remaining domain is a variable application in β-normal form. `normalAllView` proves its `NoUniversal` predicate, while `normalArrView` rejects the conversion required by `rigidMatch`.

## Many-binder arrow theorem

1. Define `allTelescope ks body` recursively. The body is renamed by
   `Nat.succ` at each binder, preserving de Bruijn scope for arbitrary kinds.
2. Define `OuterInst d ks u v` recursively. A nonempty entry stores a
   conversion to one universal, its ambient kind, one kinded argument, and the
   residual relation after `instantiate`.
3. Prove `exposeInst`: every `Elim` is either conversion-only, or has a first
   genuine `inst` after conversion to an outer universal. Carry the kind of the
   conversion-only endpoint; this avoids assuming a general converse for
   constructor beta typing.
4. For a nonempty telescope whose normal template body is an arrow, the
   conversion-only branch cannot reach the arrow endpoint (`allNotArr`). In the
   genuine branch, `allBinderKind` fixes the kind and body conversion. `convSub`
   transports that conversion through the argument substitution.
5. `telescopeOpen` proves that instantiating a shifted telescope removes the
   outer shift. The residual `Elim` is first expressed at the canonical
   telescope, then `outerInstConvLeft` restores the exact instantiated source
   expected by the witness tuple.
6. `manyArrow` combines the forward extraction with the converse constructor
   build. It is quantified over an arbitrary `List Kind`, not just one or two
   binders.

The remaining theorem must inspect the terminal normal head. A rigid free
head should preserve its constructor and arguments; a bound head can be
instantiated by a constant constructor, including outputs with fresh free
variables. The current branch does not claim either classification.
