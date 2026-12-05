# One declaration types both uses of B

Q055 · obstruction research chat · 2026-12-05 · base `703bb844f949da4a37a271f1b65cbae3591ea329`. Proved in Curry Fω.

## Literal subject and judgments

    B = λf g z.(f (f g)) (g z)
    U = λg z.p (g z)             V = λg z.l (g z)
    W = λp l x.(λd.(d U (d V p)) x) B
    S(W) = λa.W (λr y.r) (λr.r a)

The original application binds d once and looks it up twice. The inner result serves as the outer seed. For D=∀A.A→A, H X=D→X, and R=μX.o→X, the checked judgments are

    ⊢simple W : (o→o)→(o→o)→o→o
    ⊢positive S(W) : o→R→R
    ⊢Fω S(W) : D→∀X.X→H²X.

The raw positive graph has 12 classes. Its only cyclic class is 10=(9,10), both a lambda result and a function operand. [Graph replay](graph.py)

## The shared declaration

Let C:*→*→*. Quantifiers on T,X,Y below have proper kind.

    F(C) = ∀T X Y.(T→C(H X,Y)) → T→C(X,H Y)
    G(C) = ∀X Y.C(X,Y) → C(H X,Y)
    J(C) = ∀X Y.C(X,Y) → C(X,H²Y)
    type(d) = ∀C.F(C)→G(C)→J(C)

To type B itself, start at fresh X,Y with z:C(X,Y). The seed g sends z to T=C(H X,Y). Its second instance has type T→C(H²X,Y). Applying f sends that second instance first to T→C(H X,H Y), then to T→C(X,H²Y). The last function accepts the original g z. Generalize X,Y and C at their respective binding sites. This establishes B:type(d) before either call is considered.

- At the inner call, take C(X,Y)=X. Then V postcomposes with peel and p supplies G(C). The result has type ∀X Y.X→X.
- At the outer call, take C(X,Y)=Y. Now U postcomposes with push. Its seed needs ∀X Y.Y→Y. Open two fresh parameters and instantiate the whole literal inner call at Y,Y, then generalize. This changes only implicit type operations. The outer result is ∀X Y.Y→H²Y and instantiation at the actual x type completes the judgment.

Both calls are instances of the same variable at `Shared.sharedType`. The proof neither contracts the let nor duplicates B. It reaches the zero-reserve result of the reduced word, which is two pushes. The general two-operator client question remains open. A distinct restriction on attempts to combine arbitrary derivations of the same inhabitant is under review for the identity itself. [Issue #64](https://github.com/mhenglein/positive-recursive-types/issues/64)

## Verification

Check `Shared.callbackTyping`, `Shared.sharedTarget`, `Shared.subjectSimple`, and `Shared.sharedPositive` in the [Lean module](../../../formal/Problem5/Work/Q055PushPeel.lean). From `formal/`, build `+Problem5.Work.Q055PushPeel` with Lake and run `lake env leanchecker Problem5.Work.Q055PushPeel`. No additional axiom or normalization theorem is used to type this subject.
