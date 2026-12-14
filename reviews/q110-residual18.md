# Independent review of the smallest witness

The reader examined the proposed term before reading the formal
exclusion, and compared it with the fifth row in the
[25-subject list](../research/work/Q110/residual18/subjects.jsonl).
The binder indices, closedness and count agree. With R = μX.o→X,
the two outer parameters a and g both have type R→o. Inside the
callback y has type R and z has type o. The term therefore has
type (R→o)→(R→o) with a single positive recursion.

The reader traced the link from the first output to the second input,
including weakening at the declaration of y. The outer call consumes
an arrow of y and the inner argument adds one. The proof separates
prefix-bound, ambient and internal heads. For a declaration of length
zero, the ambient case fails at a call of g and the quantified case
fails because the output comes from the abstraction over y. The
exclusion covers all well-formed target contexts, result types and
finite kinds, on the same subject.

The reader found no blocking issue and confirmed both conclusions
in the aggregate readback. The numerical theorem gives attainment
at 18 and a lower bound of 18 on every separating size. The second
theorem compares the particular witness with every closed separator.
The reader inspected source and replay logs. The integrator ran the
clean builds and kernel checks recorded in the [reproduction
notes](../research/work/Q110/residual18/attempt.md).

A second independent reader confirmed the exact comparison theorem,
its use of C180, the fifth subject, and the unrestricted quantifiers.
An earlier draft tried induction on a view indexed directly by the
fixed body. Lean rejected that tactic. The committed strip lemma
generalizes the body and carries its equality explicitly. The two
clean proof runs used the corrected source. Both the separate
size-17 replay and its intermediate objects remain prerequisites
of the combined proof.
