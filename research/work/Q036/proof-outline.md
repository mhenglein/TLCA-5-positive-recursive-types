# Exact type of an erased marker

Q036, base `b7e516332310acf2285bc9217239b3f17e54516d`. Work from the inductive relation `Q012.Marked`. For every finite marking, prove the exact-result equivalence in a fixed kind context and well-formed term context.

1. Generalize the substitution under binders. Require σ(r i)=var i and σ(c)=I. Prove by induction on the marking that σ(t) reduces to m. The application case reduces both children. A mark contracts the literal identity applied to its child. A lambda lifts both indices and σ.
2. Contract the fixed observer and the marker binder to reach the substitution. Use Fω subject reduction at the original type and contexts.
3. Use `Q012.marksType` in the other direction under the additional declaration z:P. Abstract z, apply the literal observer, and preserve the original result type.
4. Test nested and disjoint marks under binders. Check the positive direction separately: reduction transports an existing source typing forward. A common source type for independently marked occurrences requires its own proof.
