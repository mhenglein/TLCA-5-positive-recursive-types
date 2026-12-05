# Q029 proof outline: a beta-normal ordinary head

## Target

Starting from a `Q016Identity.Typed` closed client `c`, construct a new typed
client `protect c` with the same erased term and result type. Every explicit
application in `protect c` has a cast marker at its function position. Filling
all cast markers with fresh bound variables and abstracting those variables
should produce an ordinary closed head whose applications have variable-headed
spines. The result should therefore be beta-normal while retaining the Q016
positive and recovery arguments.

## Local construction

If a typed application has function type `A = a -> b`, lift `A` under a fresh
recursive binder to `A↑`. The vacuous positive recursive type
`R = μX.A↑` unfolds definitionally back to `A`. Insert two legal casts around
the protected function:

```text
unfold (fold f) : A
```

Both casts erase to `f`. In the filled term the outer cast is a fresh variable,
so the application head starts with a variable even when `f` is a lambda. The
inner cast is in an argument position and is protected recursively. Original
Q016 call nodes already fill to a variable-headed marker application.

## Proof layers

1. Prove that lifting a valid positive type gives a valid vacuous recursive
   body and that unfolding the lifted body recovers the original type.
2. Define a typed `Guarded` client derivation that wraps each application
   function in the fold/unfold pair and preserves `Client.erase`.
3. Prove a structural predicate `TermNormal` for filled guarded clients.
   Every `Client.app` has a variable-headed function, and every `Client.call`
   is already a marker application. Prove `TermNormal m -> ∀n, ¬Beta m n` by
   induction over `Beta`.
4. Reuse `headOrdinary` and `recoverSource` for the protected client. The
   final theorem should give a closed beta-normal ordinary head and the same
   source/target separation implication as Q016.

## Boundary

The first milestone may prove only the unconditional transformation and
normality of the filled head. A complete equivalence still needs the existing
`SubjectReduction` premise when transporting a target typing across
`recoverSource`. The theorem must not claim that the ordinary head itself is
the original separator; it is a constructed same-subject witness with the
Q016 positive client and full-target negative prefix preserved.
