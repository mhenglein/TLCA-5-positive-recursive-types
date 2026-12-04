# Typing the six-leaf S tree

**Formal result.** Let S = λf g x.f x (g x). For every term H, every kind context Δ, term context Γ, and well-kinded proper types D,A,B,C, the following rule holds in Curry Fω. The derivation uses System F rules apart from whatever is used to type H.

    Δ;Γ ⊢ H : D→A→B
    ───────────────────────────────────────────
    Δ;Γ ⊢ (S S) H : (∀X:*.X) → A → C

Let U = A→B→C, V = D→A→B and F = U→(A→B)→A→C. The second S has its simple type F. For the first S take f:F, g:V, x:∀X:*.X. Instantiate the x passed to f at U and the x passed to g at D. Thus f x : (A→B)→A→C and g x : A→B. The application in the body has result A→C. Abstracting and applying twice gives the judgment for the literal redex. The bottom type occurs as a binder assumption; the construction requires no term inhabiting it in the empty context. [doubleSHead](../../../../formal/Problem5/Work/Q005Domains.lean)

**Application to #2.** Set p = ∀X:*.X→X, (D₀,A₀,B₀) = (p→p→p, p→p, p→p), and (Dᵢ₊₁,Aᵢ₊₁,Bᵢ₊₁) = (Dᵢ→Aᵢ,Dᵢ,Bᵢ). The simple S rule takes Y:Dᵢ→Aᵢ→Bᵢ to S Y:Dᵢ₊₁→Aᵢ₊₁→Bᵢ₊₁. Start with Y=S at the index-zero type and use the rule three times. This gives S(S(S S)) : D₃→A₃→B₃. The displayed judgment gives the closed System F derivation

    ⊢ (S S) (S (S (S S))) : (∀X:*.X) → A₃ → p.

This retires the specific positive candidate reported by the coordinator. The proof applies regardless of the claimed minimality or the search bound. When screening for another separator with left child S S, one target typing of its right child exposing two arrows suffices to eliminate it. [sixSTypable](../../../../formal/Problem5/Work/Q005Domains.lean) · [Independent issue checkpoint](https://github.com/mhenglein/positive-recursive-types/issues/2#issuecomment-7425628399)
