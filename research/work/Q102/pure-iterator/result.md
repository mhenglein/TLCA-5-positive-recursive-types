# Closed ordinary Church programs as stream suppliers

For every closed ordinary program W at (o→o)→o→o there is a natural n, independent of D, such that the original W K has Fω type ∀X.X→E(D)ⁿ→X for each simple D. Every closed β-normal positive client at input (R→R), where R=μX.D→X, can use W K. The theorem retains the client's positive result and gives a target type for the same raw application. [Lean proof](../../../../formal/Problem5/Work/Q102PureIterator.lean)

The type-level image of an ordinary derivation contains only variables, abstraction and application. At the base kind, interpret constructors by those convertible to F iterated some finite number of times at X. Interpret function kinds by preservation of this property. Apply the induction to the closed image, then to variable F and X. Substituting the push constructor yields one stack depth shared across all choices of D. This argument uses only constructor β-conversion. The program may contain higher-order redexes, duplication or erasure. Kernel controls include η-short identity and a program erasing an arbitrary number of calls to its step.

The hypotheses require an ordinary Church typing of W and positive normality of the enclosing client H. The unrestricted inclusion and the client with both operations require separate arguments.
