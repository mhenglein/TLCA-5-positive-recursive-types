import Problem5.Work.Q012

namespace Problem5.Work.Q110Thirteen

open Omega

/-- The two placements of the argument binder in the size-thirteen residuals. -/
def outside (c : Term) : Term :=
  .lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) c)

def projection : Term := .lam (.lam (.lam (.lam (.var 3))))
def continuation : Term := .lam (.lam (.app (.var 0) (.var 1)))

private def ground : Ty := .all .star (.var 0)
private theorem groundKind : HasKind d ground .star := .all (.var rfl)
private def family (b : Ty) := Ty.all .star (.arr (.var 0) b)

private theorem twiceUse (hf : HasType d g f (family b)) (hx : HasType d g x a) :
    HasType d g (.app f (.app f x)) (instantiate b (instantiate b a)) := by
  have inner : HasType d g (.app f x) (instantiate b a) := .app (.inst hf (Q012.resultKind hx)) hx
  exact .app (.inst hf (Q012.resultKind inner)) inner

private theorem twoForms (hc : ∀ g, HasType [] g c (family b)) :
    Typable (.app Term.two c) ∧ Typable (outside c) := by
  have ks := Q012.resultKind (hc [])
  let result := Ty.arr ground (instantiate b (instantiate b ground))
  constructor
  · refine ⟨[], [], result, by simp, .app (.lam ks (.lam (a := ground) groundKind ?_)) (hc [])⟩
    exact twiceUse (.var rfl ks) (.var rfl groundKind)
  · refine ⟨[], [], result, by simp, .lam (a := ground) groundKind (.app (.lam ks ?_) (hc [ground]))⟩
    exact twiceUse (.var rfl ks) (.var rfl groundKind)

/-- The projection can pick the same arbitrary closed type for its three ignored binders. -/
theorem projectionBoth : Typable (.app Term.two projection) ∧ Typable (outside projection) := by
  apply twoForms (b := .arr ground (.arr ground (.arr ground (.var 0))))
  intro g
  exact .gen (.lam (.var rfl) (.lam groundKind (.lam groundKind (.lam groundKind (.var rfl (.var rfl))))))

/-- Applying a continuation changes A into (A → O) → O. The change can be iterated twice. -/
theorem continuationBoth : Typable (.app Term.two continuation) ∧ Typable (outside continuation) := by
  apply twoForms (b := .arr (.arr (.var 0) ground) ground)
  intro g
  exact .gen (.lam (.var rfl) (.lam (.arr (.var rfl) groundKind)
    (.app (.var rfl (.arr (.var rfl) groundKind)) (.var rfl (.var rfl)))))

/-- All four raw terms identified after the ordinary type check at size thirteen. -/
def four : List Term :=
  [outside projection, outside continuation, .app Term.two projection, .app Term.two continuation]

theorem fourTypable (mem : m ∈ four) : Typable m := by
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact projectionBoth.2
  · exact continuationBoth.2
  · exact projectionBoth.1
  · exact continuationBoth.1

end Problem5.Work.Q110Thirteen
