import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q040UniformShape

open Q001Basis Q013 Q016Identity
open Q027NormalTest (Normal normalVar normalLam normalApp)
open Q031FixedObserver (SimplyTyped)

/-- The six labels used by the uniform-shape argument.  A variable has label
`d`, a lambda has label `r`, and an application has label `t`; the labels of
the function, body, and argument positions are respectively `f`, `c`, and
`u`. -/
inductive Uniform {S : Type} (r f d c u t : S) : Term → S → Prop where
  | var (i : Nat) : Uniform r f d c u t (.var i) d
  | lam {b : Term} : Uniform r f d c u t b c → Uniform r f d c u t (.lam b) r
  | app {fn arg : Term} :
      Uniform r f d c u t fn f →
      Uniform r f d c u t arg u →
      Uniform r f d c u t (.app fn arg) t

theorem normal_of_different {S : Type} {r f d c u t : S} {m : Term} {v : S}
    (h : Uniform r f d c u t m v) (different : r ≠ f) : Normal m := by
  induction h with
  | var => exact normalVar
  | lam hb ih => exact normalLam ih
  | app hf hu ihf ihu =>
      apply normalApp ihf
      · intro b eq
        cases eq
        cases hf
        exact different rfl
      · exact ihu
  
private theorem root_label {S : Type} {r f d c u t : S} {m : Term} {v : S}
    (scope : InScope 0 m) (h : Uniform r f d c u t m v)
    (body_to_lam : c = r) (app_to_lam : c = t) : v = r := by
  cases m with
  | var i =>
      change i < 0 at scope
      omega
  | lam b =>
      cases h
      rfl
  | app fn arg =>
      cases h
      exact app_to_lam.symm.trans body_to_lam

private theorem follow_r {S : Type} {r f d c u t : S} {n : Nat} {m : Term}
    (scope : InScope n m) (h : Uniform r f d c u t m r)
    (same_rf : r = f) (body_to_r : c = r) : d = r := by
  induction m generalizing n with
  | var i =>
      cases h
      rfl
  | lam b ih =>
      cases h with
      | lam hb =>
          apply ih (n := n + 1) scope
          · simpa [body_to_r] using hb
  | app fn arg ihf ihu =>
      cases h with
      | app hf hu =>
          apply ihf scope.1
          · simpa [same_rf] using hf

private theorem simple_pair {S : Type} {r f d c u t : S} {m : Term} {v : S}
    (h : Uniform r f d c u t m v)
    (same_rf : r = f) (same_du : d = u) (same_ct : c = t)
    (not_d_r : d ≠ r) (not_c_r : c ≠ r) :
    ∀ n, InScope n m →
      (v = r → SimplyTyped (List.replicate n (.atom 0)) m (.arr (.atom 0) (.atom 0))) ∧
      (v ≠ r → SimplyTyped (List.replicate n (.atom 0)) m (.atom 0)) := by
  induction h with
  | var i =>
      intro n scope
      constructor
      · intro vr
        exact False.elim (not_d_r vr)
      · intro _
        apply SimplyTyped.var
        simp only [List.getElem?_replicate]
        exact Option.some.inj (by simp [show i < n from scope])
  | lam hb ih =>
      intro n scope
      constructor
      · intro _
        apply SimplyTyped.lam
        simpa [List.replicate_succ] using (ih (n + 1) scope).2 not_c_r
      · intro vr
        exact False.elim (vr rfl)
  | app hf hu ihf ihu =>
      intro n scope
      constructor
      · intro vt
        exact False.elim (not_c_r (same_ct.trans vt))
      · intro _
        apply SimplyTyped.app
        · exact (ihf n scope.1).1 same_rf.symm
        · exact (ihu n scope.2).2 (fun ur => not_d_r (same_du.trans ur))

theorem dichotomy {S : Type} {r f d c u t : S} {m : Term} {v : S}
    (scope : InScope 0 m) (annotated : Uniform r f d c u t m v)
    (same : r = f → d = u ∧ c = t) (not_d_r : d ≠ r) :
    Normal m ∨ ∃ j, SimplyTyped [] m j := by
  by_cases different : r = f
  · obtain ⟨same_du, same_ct⟩ := same different
    by_cases body_to_r : c = r
    · have root : v = r := root_label scope annotated body_to_r same_ct
      have at_root : Uniform r f d c u t m r := by simpa [root] using annotated
      exact False.elim (not_d_r (follow_r scope at_root different body_to_r))
    · right
      have pair := simple_pair annotated different same_du same_ct not_d_r body_to_r 0 scope
      by_cases root : v = r
      · exact ⟨.arr (.atom 0) (.atom 0), pair.1 root⟩
      · exact ⟨.atom 0, pair.2 root⟩
  · exact Or.inl (normal_of_different annotated different)

end Problem5.Work.Q040UniformShape
