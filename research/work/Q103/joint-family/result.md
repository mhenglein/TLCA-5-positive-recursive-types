# No total push and peel actions on one family

Suppose P:k→* gives types to every index of one finite kind. K would send P X to P(f X), while λr.r a would send P X to P(g X). The constructors f and g can differ. At a fresh X the second action lets a variable r:P X take n copies of a for every n. The first action builds a term with n leading lambdas at P(fⁿ X) for every n. [Operational derivations](../../../../formal/Problem5/Work/Q103JointOperations.lean)

Normalize the proper declaration P X and follow universal bodies and arrow results. The head at the end is a variable. If it is free, its rigidity gives a finite bound on the number of arguments r can accept. If it is locally quantified, substituting for X preserves a finite bound on the number of leading lambdas. The operational derivations contradict the applicable bound. [Both cases](../../../../formal/Problem5/Work/Q103JointFamily.lean) · [Typed operators and separate controls](../../../../formal/Problem5/Work/Q103JointFamilyObstruction.lean)

The structural lemma works in any finite kind context and under arbitrary constructor substitutions. A finite list of declarations at which a generic variable accepts arbitrarily many term arguments has one bound for leading lambdas across every substitution instance. For the concrete total-action test the binder a has the closed element type D from the observer. The two operations individually have total profiles. A fixed finite client can also have a term-specific typing while every total joint profile fails. [Two calls to an ordinary client](../../../claims/C128.md)

From `formal/`, run `lake build Problem5.Work.Q103JointFamilyObstruction` and `lake env leanchecker Problem5.Work.Q103JointFamilyObstruction`.
