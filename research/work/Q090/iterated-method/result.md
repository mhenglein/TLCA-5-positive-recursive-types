# One iterator type for a whole application tree

The leaf case is the higher-kinded literal typing in C118. For an application f u, let the two values be m and r. Interpret f one kind higher, with each constructor H represented by its one-step method ∀x.P x→P(H x). Instantiate f with the operation taking H to its rth power. The argument u has exactly the required method type by induction. On any index x the result is H iterated rᵐ times. The proof applies constructors to x explicitly so it also covers zero repetitions and η-short functions under β-conversion alone. [Lean source](../../../../formal/Problem5/Work/Q090IteratedMethod.lean)

The induction generalizes over the actual kind, surrounding constructor context, and base family. No bound on tree depth, arity of kinds, or numeric value enters the statement. Use `lake build Problem5.Work.Q090IteratedMethod` and `lake env leanchecker Problem5.Work.Q090IteratedMethod` from `formal/`.
