import Lean.PrivateName
import Problem5.Work.Q110UnaryNecessary
import Problem5.Work.Q110OuterCall

namespace Problem5.Work.Q110Tower
open Omega Q001Basis Q110Unary Q110UnarySurface
open Q025UniversalDomains (bottom bottomKind)

local macro "reuse%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

/-- The prefix parameter is j outside the binder for the iterator. -/
def chain (j : Nat) : Nat → Term
  | 0 => .var (j+1)
  | n+1 => .app (.var 0) (chain j n)

private abbrev K := Kind.arr .star .star
private abbrev L := Kind.arr K .star
private abbrev generic := Ty.all .star (.arr (.var 0) (.app (.var 1) (.var 0)))
private abbrev H (b : Ty) := Ty.all K (.arr generic b)
private abbrev input := H (.app (.var 1) (.var 0))
private abbrev step (b : Ty) := Ty.all L (.arr input (H b))
private abbrev idTy := Ty.all .star (.arr (.var 0) (.var 0))

private theorem genericKind : HasKind (K :: d) generic .star :=
  .all (.arr (.var rfl) (.app (.var rfl) (.var rfl)))

private theorem inputKind : HasKind (L :: d) input .star :=
  .all (.arr genericKind (.app (.var rfl) (.var rfl)))

private theorem argument (h : HasType d g u (H b)) :
    HasType d g u (instantiate input (.abs K b)) := by
  have kb : HasKind (K :: d) b .star := by
    cases Q012.resultKind h with
    | all ha => cases ha with | arr _ hb => exact hb
  have kr : HasKind (K :: d) ((Ty.abs K b).rename Nat.succ) L :=
    kindRen (.abs kb) (fun _ _ e => e)
  have e : instantiate (b.rename (upRen Nat.succ)) (.var 0) = b := by
    unfold instantiate
    rw [Q006Confluence.tySR]
    refine Eq.trans ?_ (Q006Confluence.tyIdentity b)
    congr 1
    funext i
    cases i <;> rfl
  have c : Conv (.app ((Ty.abs K b).rename Nat.succ) (.var 0)) b := by
    have red := Conv.beta (k := K) (b := b.rename (upRen Nat.succ)) (a := .var 0)
    rw [e] at red
    exact red
  exact .conv h (.all (.arr .refl c.sym)) (.all (.arr genericKind (.app kr (.var rfl))))

private theorem run (op : HasType d g (.var 0) (step b)) (start : g[j+1]? = some bottom)
    (n : Nat) : ∃ a, HasType d g (chain j n) (H a) := by
  induction n with
  | zero =>
    have k : HasKind d (H bottom) .star := .all (.arr genericKind bottomKind)
    exact ⟨bottom,.inst (.var start bottomKind) k⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := ih
    have ka : HasKind (K :: d) a .star := by
      cases Q012.resultKind h with
      | all ha => cases ha with | arr _ hb => exact hb
    let s : Nat → Ty := fun | 0 => .abs K a | i+1 => .var i
    exact ⟨b.subst (liftSub s),.app (.inst op (.abs ka)) (argument h)⟩

private theorem build (p : Derive (.shared .plain :: List.replicate k .uniform) u (.shared r)) :
    ∃ b, HasType [] (List.replicate k bottom) (.lam u) (step b) := by
  have env : (reuse% Q110Unary Env) [L] (input :: List.replicate k idTy)
      (.shared .plain :: List.replicate k .uniform) := by
    intro i t e
    cases i with
    | zero =>
      have eq : Role.shared .plain = t := Option.some.inj e
      subst t
      exact ⟨input,rfl,inputKind,_,rfl,True.intro⟩
    | succ i =>
      simp [List.getElem?_replicate] at e
      obtain ⟨lt,rfl⟩ := e
      exact ⟨idTy,by simp [lt],.all (.arr (.var rfl) (.var rfl)),_,rfl⟩
  obtain ⟨_,typed,w,rfl,_⟩ := (reuse% Q110Unary realize) p env
  refine ⟨w,.gen (.lam inputKind ?_)⟩
  rw [List.map_replicate]
  apply (reuse% Q039LinearExpansion replaceByBottom) typed
  intro i a loc
  cases i with
  | zero => exact .inl loc
  | succ i =>
    have lt := (List.getElem?_eq_some_iff.mp loc).choose
    simp at lt
    exact .inr (by simp [lt]; rfl)

/-- A single declaration for the supplied lambda serves every finite iterate. -/
theorem iterate (p : Derive (.shared .plain :: List.replicate k .uniform) u (.shared r))
    (seed : j < k) (n : Nat) :
    Omega.Typable (closeTerm k (.app (.lam (chain j n)) (.lam u))) := by
  obtain ⟨b,h⟩ := build p
  have kb := Q012.resultKind h
  have loc : (step b :: List.replicate k bottom)[j+1]? = some bottom := by simp [seed]
  obtain ⟨_,t⟩ := run (.var rfl kb) loc n
  exact (reuse% Q110OuterCall closeBottom) (.app (.lam kb t) h)

open Q110UnaryNecessary Q110UnaryPositive
open Q038SourceSemantics (sourceEquations)

theorem safeIteration (h : Safe (.callback :: List.replicate k .ordinary) (.lam b))
    (seed : j < k) (n : Nat) :
    Omega.Typable (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b)))) := by
  cases h with
  | lam body =>
    obtain ⟨r,p⟩ := (reuse% Q110UnarySurface translate) body .plain
    simp only [List.map_cons,List.map_replicate] at p
    exact iterate (.shared p) seed n

open Q038SourceSemantics (Value arrow Equations)

private def Inactive (g : List Value) (Γ : List Mark) :=
  ∀ (i : Nat) d t, g[i]? = some (arrow d t) → Γ[i]? ≠ some .callback

private theorem weaken (h : Inactive g Γ) : Inactive (x :: g) (.ordinary :: Γ) := by
  intro i d t e
  cases i with
  | zero => simp
  | succ i => exact h i d t e

private theorem inactiveSafe (h : Client Γ u) (src : Equations g u v) (off : Inactive g Γ) :
    Safe Γ u := by
  induction h generalizing g v with
  | leaf e => exact .leaf e
  | lam _ ih =>
    obtain ⟨_,_,_,body⟩ := src
    exact .lam (ih body (weaken off))
  | call e _ ih =>
    obtain ⟨_,_,arg⟩ := src
    exact .call e (ih arg off)
  | pass e _ | supply e _ _ =>
    obtain ⟨d,fn,_⟩ := src
    exact (off _ d _ fn e).elim

/-- For a unary callback with only variable and lambda inputs to g,
separation at any iteration count requires a call to a marked parameter. -/
theorem necessary (un : Unary (.lam b)) (ins : Inputs 0 (.lam b))
    (sc : InScope 0 (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b)))))
    (pos : Positive.Typable (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b)))))
    (neg : ¬ Omega.Typable (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b))))) :
    Calls (.callback :: List.replicate k .ordinary) (.lam b) := by
  apply Classical.byContradiction
  intro off
  have scope := (reuse% Q110UnaryNecessary unclose) k sc
  have seed : j < k := by
    have bound : InScope (k+1) (chain j n) := scope.1
    clear scope pos neg sc
    induction n with
    | zero => exact Nat.lt_of_succ_lt_succ bound
    | succ n ih => exact ih bound.2
  have client : Client (.callback :: List.replicate k .ordinary) (.lam b) := by
    apply (reuse% Q110UnaryNecessary translate) (.lam b) _ _ un ins off
    · simpa using (show InScope (k+1) (.lam b) from scope.2)
    · intro i
      cases i with
      | zero => simp
      | succ i => simp [List.getElem?_replicate]
  obtain ⟨_,_,_,src⟩ := pos
  obtain ⟨g,_,_,_,a,q,_,body⟩ := (reuse% Q110UnaryPositive unclose) k
    (sourceEquations src (fun _ _ => False))
  apply neg
  apply safeIteration _ seed
  by_cases op : ∃ d t, a = arrow d t
  · obtain ⟨d,t,e⟩ := op
    have outer : (reuse% Q110UnaryPositive Tracks) d g (List.replicate k .ordinary) := by
      intro i x tag _ atTag
      have same : tag = Mark.ordinary := List.mem_replicate.mp (List.mem_of_getElem? atTag) |>.2
      subst tag
      trivial
    exact (reuse% Q110UnaryPositive tighten) client body
      ((reuse% Q110UnaryPositive push) outer ⟨t,e⟩)
  · apply inactiveSafe client body
    intro i d t eq atTag
    cases i with
    | zero => exact op ⟨d,t,Option.some.inj eq⟩
    | succ i => simp [List.getElem?_replicate] at atTag

end Problem5.Work.Q110Tower
