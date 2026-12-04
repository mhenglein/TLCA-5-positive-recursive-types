# When do alternating applications force polymorphism?

**Result.** For any finite graph of literal applications, we classify exactly which vertex declarations can have a fixed first domain in one Curry Fω typing. The necessary condition holds at arbitrary finite constructor kinds. Its converse already works in System F, even with specified closed suppliers. A different condition characterizes positive typability of the same literal subjects. The two conditions differ even on an acyclic four-vertex example.

## The subject and its positive typings

Fix distinct term variables h and x₁,…,xₙ. For each directed edge i→j, put the *literal* application xᵢ xⱼ in an argument slot of h. Call the resulting left-associated application G. The Lean definition visits the edge list in reverse order. Loops, repetitions, unused vertices, and the empty list (G = h) are allowed. Each typing system chooses its own well-formed context and result type.

**Lean theorem.** G is positive-recursive typable iff there is a Boolean colouring with opposite colours at the ends of every edge. G is System F typable for every edge list. [graphPositiveIff and graphOmega](../../../../formal/Problem5/Work/Q005Domains.lean)

For necessity, interpret a type variable by its assigned bit, an arrow by the complement of its domain bit, and a positive μ by the least fixed point of its body on the two-element chain. For a monotone endomap f on that chain, f(false) is its least fixed point. Induction on types proves signed monotonicity in a free variable and compatibility with substitution. Thus unfolding a valid μ preserves its bit. Induction on an actual typing assigns opposite bits to function and argument at every application. The rule for the result bit imposes no constraint. Using the bit of the declared type of each xᵢ gives the colouring. The Lean proof verifies validity of the result of each typing, including the unfold rule. [positiveColored and unfoldValue](../../../../formal/Problem5/Work/Q005Domains.lean)

For sufficiency take q = a→a for a free type atom a. Set A = μp.(p→q)→q and B = A→q. The bound p occurs below two domains. Unfolding A gives B→q. Assign A and B to opposite colours and give h one q argument per edge, with final result q. For System F instead take P = ∀X:*.X→X. Give every xᵢ type P and instantiate its head occurrence at P. Every edge has result P, including a self-loop. This last derivation also shows why a variable occurrence graph by itself cannot transfer Urzyczyn's exclusion.

## An exact all-kinds restriction on the context

Call a declaration *fixed* when its constructor β-normal form is ∀ū.A→B and no member of ū occurs free in the normal expression A. B may depend on ū, and the quantified parameters may have arbitrary finite kinds. The empty prefix is allowed. Fix any subset S of the vertices.

**Ordinary theorem.** There exists a well-formed Curry Fω typing of G with every vertex in S fixed iff there are integers lᵢ for i in S such that lᵢ = lⱼ + 1 for every edge i→j internal to S. In the constructed typing every vertex outside S has a genuinely varying first domain. If a depth mᵢ is specified at every vertex, the same declaration can also type the closed supplier Fₘᵢ defined below. The necessity is an ordinary proof using constructor normalization. The sufficiency and the supplier typings are checked in Lean.

**Necessity.** Compute d on finite β-normal forms. Skip a leading ∀ of any kind, set d(A→B) = 1+d(A), and set d to zero at every other head. It is invariant under fresh weakening and alpha-renaming. For a fixed declaration i, the fixed-domain generation lemma gives *every* retyping of its bare variable normal form ∀v̄.Aᵢ→B′. In particular its depth always equals 1+d(Aᵢ). To see the invariant through an instantiation, the eliminated binder is outside the displayed arrow and its variable is absent from Aᵢ. Substitution and normalization can change B′ and the residual prefix, but preserve Aᵢ. Freshly generalized variables do not occur in the declaration. Conversion preserves the normal form. This reasoning allows intermediate nonvacuous quantification of the result. [Fixed-domain invariant](../../Q002/fixed-domains.md) · [BLRU97, lemmas 2.8 and 2.17](../../../../sources/originals/BLRU97.pdf)

At an application rule for xᵢ xⱼ, the head occurrence consumes Aᵢ and the argument occurrence has that very type in the same local environment. When both are fixed, d(Aᵢ) = 1+d(Aⱼ). Take lᵢ = d(Aᵢ). The argument applies wherever these occurrences appear under further applications or binders, provided they denote the same declarations, up to weakening. It quantifies over all actual Fω typings. It does not require the target context to match a source context.

**Sufficiency.** Write H(X) = X→P and H⁰X = X. Define Rₘ = ∀X:*.H^(2m+1)X. Give each fixed vertex H^(Lᵢ+1)P and each other vertex Rₘᵢ. Shift all prescribed integer levels by one common constant so every Lᵢ is a natural number at least maxⱼ(2mⱼ+1). Unconstrained vertices can use any dummy level above that bound. For zero vertices no bound is needed. Assign h one P slot per edge and final result P. Each edge has result P by these rules.

| Head and argument | Typing of the edge |
| --- | --- |
| Both fixed | Lᵢ = Lⱼ+1 makes the head domain the argument type. |
| Fixed, varying | Specialize the argument to H^Lᵢ P. |
| Varying, fixed | Specialize the head to H^(Lⱼ+2) P. |
| Both varying, at depths m,n | Instantiate the head at H^(2n+1)P and the argument at H^(2m)P. The two domain expressions coincide by addition of exponents. |

Every Rₙ specializes to H^k P for k ≥ 2n+1. Its first domain H^(2n)X contains the quantified variable, including when n=0. This constructs a single System F context for the *entire* graph. No simultaneous choice of instantiations across distinct occurrences is required. [graphPlanned](../../../../formal/Problem5/Work/Q005Domains.lean)

**Test.** Take a→b, b→c, c→d, a→d. The alternating colouring makes G positive. Fixed declarations at all four vertices would give both lₐ = l_d+3 and lₐ = l_d+1. Thus *every* Fω typing has a vertex outside the fixed class, even though this graph has no directed cycle. The theorem supplies a System F typing with just a varying a, for example. A declaration outside the fixed class can also have a neutral head after its prefix in an arbitrary typing. For the two-cycle f→g→f, the two level equations already contradict each other.

## Closed suppliers in Urzyczyn's outer context

Take I = λu.u, F₀ = λz.I, Fₙ₊₁ = λz.z Fₙ. Every Fₙ is closed and β-normal. It inhabits both A and B in the positive system. Inductively, at A unfold the goal to B→q and apply z:B to Fₙ:A. At B the body uses z:A, unfolded, on Fₙ:B. The base uses I:q. In System F, Fₙ has Rₙ. For arbitrary proper X, the base has H X. If Fₙ has H^(2n+1)X, the next z can consume it and return P, giving Fₙ₊₁ type H^(2n+3)X. Generalize X. These are derivations of the literal suppliers, so they can also be used as arguments of literal lambda applications. [supplierPlanned and graphPlanned](../../../../formal/Problem5/Work/Q005Domains.lean)

Use T = λf s.f s, J = λq g.g q, C[M] = (λr.h (r T) (r J)) M, with h free. KW-FSD's published subject is U = C[λo.(o o) o]. The following is a different subject for every m,n ≥ 0.

    Mₘₙ = λo c.(λf g.c (o f g) (f g) (g f)) Fₘ Fₙ

**Lean theorem.** Both systems type the literal C[Mₘₙ] for all m,n. For the positive judgment set X=A, Y=B, Z=q. For the System F judgment set X=Rₘ, Y=Rₙ, Z=P. In either derivation put O=X→Y→Z, K=Z→Z→Z→Z and V=K→Z. With only h:V→V→Z free, C[Mₘₙ] has result Z. Both T and J take O. The body uses f:X, g:Y, o:O, c:K. Each of its three arguments to c has type Z. The two supplied lambdas have types X and Y, giving Mₘₙ:O→V. This derivation uses one declared arrow for r at both calls. [clientOuterPositive and clientOuterOmega](../../../../formal/Problem5/Work/Q005Domains.lean) · [KW-FSD §4.2](../../../../sources/originals/KW-FSD.pdf)

## For Q002 and the next contributor

- **Proved special case.** A common arrow type F→G→Z for T and J forces F and G to be incompatible with both being fixed. Even different result types Z and Z′ suffice when both first and second domains align in the same well-formed kind context. Invert the two lambdas and read the opposite edges.
- **Inference to test.** A pair of outer calls can use this restriction if their schemes have compatible specializations aligning the first two domains. Separate choices with no such alignment do not justify treating the edges as one graph.
- **Ruled out.** Alternating variable applications alone, even with arbitrary closed supplier depths and both calls in C, cannot give an Fω exclusion for the displayed families. A mismatch of path lengths can force a varying declaration while the *whole* term still has a System F typing.
- **UNKNOWN.** Does a positively typable change to M force the consumer to use one of the varying declarations at a type outside all its legal specializations? The [direct attempt](direct-replacement.md) fails already in the source. The next test is an adapter between the two calls which retains a Fω type constraint without reintroducing that signed source cycle. For a proposed separator, the [fold/unfold test](../../../../formal/Problem5/Work/MixedApplications.lean) is an additional derivation-wide requirement.

The full inclusion in TLCA Problem 5 remains open here. The new arguments are independent derivations. They neither reconstruct U97's theorem for U nor transfer it to an altered subject.
