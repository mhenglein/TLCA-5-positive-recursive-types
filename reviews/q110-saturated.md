# Independent review of projection sharing

A reader checked the plan first, then the Lean source at f035d04.
The two polymorphic declarations select the intended arguments. For K
the derivation of the fresh lambda can end in generalization,
instantiation or conversion. The induction handles each of those cases
before using the actual types from lambda introduction. Undoing the
index shift removes the unused binder. Only one argument to K is
required. No assumption of full application to two inputs enters the
proof.

The review followed every marking constructor and all four context
constructors. The lifting theorem retains the exact Fω result and
contexts. The minimality contradiction separately uses positive subject
reduction and closure. The reader found no conflict with C091, where
the collector includes bare uses. The test for a bare occurrence agrees
with failure of the Q036 erasure algorithm.

The reviewer checked the measurement predicate and export validation.
The reader noted that the second implementation was only in local
scratch at the time of review. It is now included as
[independent.py](../research/work/Q110/saturated/independent.py).
The two counts are computational checks. The Lean theorem is independent
of both. The reader performed a source review. The clean compilation,
kernel replay and five axiom checks were separate.
