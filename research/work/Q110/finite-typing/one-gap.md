# A 22-node one-gap term admits both typings

Let I = λx.x and F₁ = λg y.g (λz.g y). The closed term λa.(λf.f (λr.r (a (f I)))) F₁ has 22 nodes. It admits both a positive recursive typing and a Curry Fω typing. The checked 24-node example has an extra occurrence of g in the inner argument. [Same-term Fω proof](../../../../formal/Problem5/Work/Q110OneGapTarget.lean) · [Size, positive typing and callback typing](../../../../formal/Problem5/Work/Q110Shorter.lean)

Fix O and write S X = O→X. For a constructor T of kind *→*, set

```text
G(T) = ∀X. (O→T X) → T(S X)
H(T) = ∀X. (O→T X) → T(S(S X))
```

F₁ has type ∀T. G(T)→H(T). Given y:O→T X, the inner call g[X] y returns T(S X). Adding an ignored O argument makes λz.g[X] y acceptable to g[S X].

For the inner f I use T X = X. Its parameter must implement ∀X.(O→X)→(O→X), which identity does. Give a the type H(identity)→O. For the outer f use the constant constructor T X = O. Both its input and its output now have type ∀X.(O→O)→O. The supplied λr.r (a (f I)) has that type because a (f I) returns O. The application sites share a single declaration for f and take different legal constructor instances.

`shortWitnessOmega` checks the unrestricted target typing, and `bothAt22` combines it with syntactic closure, the exact count and positive typability. Run `lake build Problem5.Work.Q110OneGapTarget` and `lake env leanchecker Problem5.Work.Q110OneGapTarget` from `formal/`.
