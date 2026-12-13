import Problem5.Work.Q110UnarySurface
import Problem5.Work.Q038SourceSemantics

namespace Problem5.Work.Q110UnaryPositive
open Q038SourceSemantics (Value arrow arrowInj Equations sourceEquations)
open Q110UnarySurface Q001Basis

/-- The callback may receive any variable. Only a call headed by a marked
    input is forbidden among the variable heads. -/
inductive Client : List Mark → Term → Prop where
  | leaf : Γ[i]? = some tag → Client Γ (.var i)
  | lam : Client (.ordinary :: Γ) m → Client Γ (.lam m)
  | call : Γ[i]? = some .ordinary → Client Γ u → Client Γ (.app (.var i) u)
  | pass : Γ[i]? = some .callback → Γ[j]? = some tag →
      Client Γ (.app (.var i) (.var j))
  | supply : Γ[i]? = some .callback → Client (.rigid :: Γ) u →
      Client Γ (.app (.var i) (.lam u))

private theorem impossible (eq : a = arrow a b) : False := by
  have loop : a (fun _ => false) = ¬ a (fun _ => false) :=
    congrFun eq (fun _ => false)
  exact (fun hn => hn (loop.mpr hn)) (fun ha => loop.mp ha ha)

private def MatchValue (d : Value) (v : Value) : Mark → Prop
  | .ordinary => True
  | .rigid => ∃ y, d = arrow v y
  | .callback => ∃ y, v = arrow d y

private def Tracks (d : Value) (g : List Value) (Γ : List Mark) :=
  ∀ (i : Nat) v t, g[i]? = some v → Γ[i]? = some t → MatchValue d v t

private theorem push (ok : Tracks d g Γ) (h : MatchValue d v t) :
    Tracks d (v :: g) (t :: Γ) := by
  intro i x m hi hm
  cases i with
  | zero =>
    have e : v = x := Option.some.inj hi
    have f : t = m := Option.some.inj hm
    exact e ▸ f ▸ h
  | succ i => exact ok i _ _ hi hm

private theorem domain {i : Nat} (ok : Tracks d g Γ) (fn : g[i]? = some (arrow a v))
    (cb : Γ[i]? = some .callback) : a = d := by
  obtain ⟨_,e⟩ := ok i _ _ fn cb
  exact (arrowInj e).1

private theorem tighten (h : Client Γ m) (src : Equations g m v) (ok : Tracks d g Γ) :
    Safe Γ m := by
  induction h generalizing g v with
  | leaf e => exact .leaf e
  | lam _ ih =>
    obtain ⟨_,_,_,b⟩ := src
    exact .lam (ih b (push ok True.intro))
  | call e _ ih =>
    obtain ⟨_,_,u⟩ := src
    exact .call e (ih u ok)
  | @pass _ i j t cb arg =>
    obtain ⟨a,fn,u⟩ := src
    have e := domain ok fn cb
    subst e
    have hv := ok _ _ _ u arg
    cases t with
    | ordinary => exact .pass cb arg
    | rigid | callback =>
      obtain ⟨_,bad⟩ := hv
      exact (impossible bad).elim
  | supply cb _ ih =>
    obtain ⟨a,fn,x,y,eq,b⟩ := src
    have e := domain ok fn cb
    subst e
    exact .supply cb (ih b (push ok ⟨_,eq⟩))

private theorem unclose (k : Nat) (src : Equations g (closeTerm k m) v) :
    ∃ e w, Equations e m w := by
  induction k generalizing m with
  | zero => exact ⟨_,_,src⟩
  | succ k ih =>
    obtain ⟨_,_,_,_,_,b⟩ := ih (m := .lam m) src
    exact ⟨_,_,b⟩

/-- For a positive term, passing a marked variable to f is impossible
    already. Hence a separator in this fragment must call a marked input. -/
theorem typable {k : Nat}
    (body : Safe (.ordinary :: List.replicate k .ordinary) b)
    (client : Client (.callback :: List.replicate k .ordinary) c)
    (pos : Positive.Typable (closeTerm k (.app (.lam c) (.lam b)))) :
    Omega.Typable (closeTerm k (.app (.lam c) (.lam b))) := by
  obtain ⟨_,_,_,h⟩ := pos
  obtain ⟨g,_,a,fn,arg⟩ := unclose k (sourceEquations h (fun _ _ => False))
  obtain ⟨d,t,rfl,_⟩ := arg
  obtain ⟨p,q,eq,hc⟩ := fn
  have outer : Tracks d g (List.replicate k .ordinary) := by
    intro i x tag _ e
    have same : tag = Mark.ordinary := List.mem_replicate.mp (List.mem_of_getElem? e) |>.2
    subst tag
    trivial
  apply Q110UnarySurface.typable body
  exact tighten client hc (push outer ⟨t,(arrowInj eq).1.symm⟩)

end Problem5.Work.Q110UnaryPositive
