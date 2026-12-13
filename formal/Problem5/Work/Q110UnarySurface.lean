import Problem5.Work.Q110Unary

namespace Problem5.Work.Q110UnarySurface
open Q110Unary Q001Basis

/-- Ordinary binders can be called. The input of a lambda passed to f is
    rigid. Its value may appear as a leaf but cannot itself be called
    or passed directly to f. -/
inductive Mark where
  | ordinary
  | rigid
  | callback

/-- A syntax-only sufficient condition, with the nearest binder first. -/
inductive Safe : List Mark → Term → Prop where
  | leaf : Γ[i]? = some tag → Safe Γ (.var i)
  | lam : Safe (.ordinary :: Γ) m → Safe Γ (.lam m)
  | call : Γ[i]? = some .ordinary → Safe Γ u → Safe Γ (.app (.var i) u)
  | pass : Γ[i]? = some .callback → Γ[j]? = some .ordinary →
      Safe Γ (.app (.var i) (.var j))
  | supply : Γ[i]? = some .callback → Safe (.rigid :: Γ) u →
      Safe Γ (.app (.var i) (.lam u))

private def role (r : Role) : Mark → Role
  | .ordinary => .uniform
  | .rigid => .plain
  | .callback => .shared r

private theorem lookup (r : Role) {Γ : List Mark} {i : Nat} (h : Γ[i]? = some t) :
    (Γ.map (role r))[i]? = some (role r t) := by simp [h]

private theorem translate (h : Safe Γ m) (r : Role) :
    ∃ s, Derive (Γ.map (role r)) m s := by
  induction h with
  | leaf v => exact ⟨_,.var (lookup r v)⟩
  | lam _ ih =>
    obtain ⟨_,b⟩ := ih
    exact ⟨_,.lam b⟩
  | call v _ ih =>
    obtain ⟨_,u⟩ := ih
    exact ⟨_,.call (.var (lookup r v)) u⟩
  | pass f v => exact ⟨_,.feed (.var (lookup r f)) (.var (lookup r v))⟩
  | supply f _ ih =>
    obtain ⟨_,u⟩ := ih
    exact ⟨_,.feed (.var (lookup r f)) (.uniform u)⟩

private theorem close {k : Nat} (h : Derive (List.replicate k .uniform) m s) :
    Omega.Typable (closeTerm k m) := by
  induction k generalizing m s with
  | zero => exact sound h
  | succ k ih =>
    rw [List.replicate_succ] at h
    exact ih (.lam h)

/-- A separating redex in this unary fragment must violate at least one
    client condition, even with unlimited calls and captures. -/
theorem typable {k : Nat}
    (body : Safe (.ordinary :: List.replicate k .ordinary) b)
    (client : Safe (.callback :: List.replicate k .ordinary) c) :
    Omega.Typable (closeTerm k (.app (.lam c) (.lam b))) := by
  obtain ⟨r,hb⟩ := translate body .plain
  obtain ⟨s,hc⟩ := translate client r
  simp only [List.map_cons, List.map_replicate, role] at hb hc
  exact close (.bind (.shared hb) hc)

end Problem5.Work.Q110UnarySurface
