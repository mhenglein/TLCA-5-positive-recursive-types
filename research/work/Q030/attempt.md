# One simultaneous context for a full spine

Master thread, Q030, base `d505f9e`. Completed for the repository target.

Let b have n abstracted term variables and supply n closed literal arguments u₁,…,uₙ. The whole expression has some Fω type iff there are closed types for all the actual arguments under which b has some type. Lists in Lean put the innermost binder first. There is no bound on constructor kinds. The result covers n=0 and repeated or different arguments.

An inner application can generalize types that mention a still-open constructor variable. Discarding that binder immediately would lose the agreement between earlier arguments and the body. `Collected` retains each such binder. On instantiation it substitutes in the earlier declarations, their argument typings, and the body at once. Both constructor conversion cases use the checked injectivity of universals or arrows. Looking through the next syntactic lambda now adds one argument to the list. Closing any leftover kind variables with well-kinded seeds produces one list in the empty kind context. The reverse implication uses syntax-directed abstraction and application to that list.

`simultaneousInputs` is the general result. `identityAssignments` checks every literal I using the constructor-only `IdentitySpectrum.admissible` and leaves one term judgment, for the open body b. It concerns the existence of a result type. The collecting proof can specialize unused outer generalizations, so it makes no promise to preserve an externally prescribed result type in that direction.

[Lean module](../../../formal/Problem5/Work/Q030SpineAssignments.lean). Run `cd formal && lake build Problem5.Work.Q030SpineAssignments`. The remaining obligation is to show that a positive body has no such simultaneous assignment, or produce one for all positive bodies in the relevant class.
