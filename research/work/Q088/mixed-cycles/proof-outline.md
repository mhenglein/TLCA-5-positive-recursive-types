# Mixed recursive bodies in a finite source certificate

Coordinator. Base `7b8fc15ff957b49354a6757cd6f2a563265f9fd1`. [Issue #90 and initial argument](https://github.com/mhenglein/positive-recursive-types/issues/90).

Take the intersection of the fold and unfold lists for one marked source derivation. Preserve arrows at the level of shapes. Give a fold-only body the store family, which accepts a proper target type as its index. Give an unfold-only body the constant family at ∀X.X. At bodies in the intersection, solve the equations for the shapes of the recursive type and its unfolding.

A mixed body may be an alias. An alias chain ending outside the intersection must point at the actual store or empty leaf there. A cycle consisting entirely of aliases may receive the empty leaf. For all mixed heads that reach an arrow through aliases, use the finite decreasing rank from C106. An arrow must descend only at those heads.

Translate by induction on the literal marked source judgment. A variable reads its binder's single index. A lambda abstracts over the input index. An application specializes the function and applies its output index to the input index. No change to a raw variable, lambda or application is permitted. A counterexample to finite shapes may still have a target typing. Check this with separate real source derivations for the very same observer.
