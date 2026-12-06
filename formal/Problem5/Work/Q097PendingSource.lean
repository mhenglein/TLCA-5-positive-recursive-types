import Problem5.Work.Q097PendingSupply

namespace Problem5.Work.Q097PendingSource

open Positive Q062SpineReplay Q097PendingSupply
open Q013 (renameTerm)

private inductive Exposes : Ty → Ty → Ty → Prop where
  | arr : Exposes (.arr a b) a b
  | mu : Exposes (unfoldBody t) a b → Exposes (.mu t) a b

private theorem bodyOf (h : HasType g w t) (eq : w = .lam m) (view : Exposes t a b) :
    valid a = true ∧ HasType (a :: g) m b := by
  induction h with
  | var | app => cases eq
  | lam pa body => cases eq; cases view; exact ⟨pa,body⟩
  | fold _ _ ih => cases view with | mu v => exact ih eq v
  | unfold _ ih => exact ih eq (.mu view)

private theorem rename (h : HasType g m a) (keep : ∀ i, e[r i]? = g[i]?) :
    HasType e (renameTerm r m) a := by
  induction h generalizing e r with
  | var loc ok => exact .var ((keep _).trans loc) ok
  | lam ok _ ih =>
    apply HasType.lam ok (ih _)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact keep i
  | app _ _ hf hu => exact .app (hf keep) (hu keep)
  | fold ok _ ih => exact .fold ok (ih keep)
  | unfold _ ih => exact .unfold (ih keep)

/-- A source derivation of a let can perform head folds or unfolds after the
    application. Perform those same casts on its body in the saved environment. -/
private theorem expose (h : HasType g w t) (eq : w = .app (.lam b) u) :
    ∃ a, valid a = true ∧ HasType g u a ∧ HasType (a :: g) b t := by
  induction h with
  | var | lam => cases eq
  | app f v =>
    cases eq
    obtain ⟨ok,body⟩ := bodyOf f rfl .arr
    exact ⟨_,ok,v,body⟩
  | fold ok _ ih =>
    obtain ⟨a,pa,hu,hb⟩ := ih eq
    exact ⟨a,pa,hu,.fold ok hb⟩
  | unfold _ ih =>
    obtain ⟨a,pa,hu,hb⟩ := ih eq
    exact ⟨a,pa,hu,.unfold hb⟩

private def Saved (g : List Ty) (b u : Term) (vs : List Term) (t : Ty) :=
  ∃ a, valid a = true ∧ HasType g u a ∧ HasType (a :: g) (apps b (vs.map (renameTerm Nat.succ))) t

private theorem extend (h : HasType g w t) (eq : w = .app (apps (.app (.lam b) u) vs) v)
    (prev : ∀ {g t}, HasType g (apps (.app (.lam b) u) vs) t → Saved g b u vs t) :
    Saved g b u (vs ++ [v]) t := by
  induction h with
  | var | lam => cases eq
  | app f x =>
    cases eq
    obtain ⟨a,pa,hu,hb⟩ := prev f
    refine ⟨a,pa,hu,?_⟩
    simpa only [List.map_append,List.map_singleton,apps_append,apps_cons,apps_nil] using
      HasType.app hb (rename (r := Nat.succ) x (fun _ => rfl))
  | fold ok _ ih =>
    obtain ⟨a,pa,hu,hb⟩ := ih eq
    exact ⟨a,pa,hu,.fold ok hb⟩
  | unfold _ ih =>
    obtain ⟨a,pa,hu,hb⟩ := ih eq
    exact ⟨a,pa,hu,.unfold hb⟩

private theorem save (vs : List Term) :
    ∀ {g t}, HasType g (apps (.app (.lam b) u) vs) t → Saved g b u vs t := by
  apply reverseInduction (P := fun xs => ∀ {g t}, HasType g (apps (.app (.lam b) u) xs) t → Saved g b u xs t)
  · intro g t typed
    exact expose typed rfl
  · intro xs v ih g t typed
    rw [apps_append] at typed
    exact extend typed rfl @ih

private theorem under (typed : HasType g m t) (c : Q039LinearExpansion.Context)
    (eq : m = c.fill a) (replace : ∀ {g t}, HasType g a t → HasType g b t) :
    HasType g (c.fill b) t := by
  induction typed generalizing c with
  | var loc ok =>
    cases c <;> cases eq
    exact replace (.var loc ok)
  | lam ok body ih =>
    cases c <;> cases eq
    · exact replace (.lam ok body)
    · exact .lam ok (ih _ rfl)
  | app f u ihf ihu =>
    cases c <;> cases eq
    · exact replace (.app f u)
    · exact .app (ihf _ rfl) u
    · exact .app f (ihu _ rfl)
  | fold ok _ ih => exact .fold ok (ih c eq)
  | unfold _ ih => exact .unfold (ih c eq)

private theorem forward (step : Move m n) (typed : HasType g m t) : HasType g n t := by
  induction step generalizing g t with
  | root b u vs =>
    obtain ⟨a,pa,hu,hb⟩ := save vs typed
    exact .app (.lam pa hb) hu
  | lam _ ih => exact under typed (.lam .hole) rfl @ih
  | left _ ih => exact under typed (.left .hole _) rfl @ih
  | right _ ih => exact under typed (.right _ .hole) rfl @ih

/-- Moving any finite list of pending arguments under binders preserves every
    positive typing, including its original environment and result type. -/
theorem sourceForward (steps : Moves m n) (typed : HasType g m t) : HasType g n t := by
  induction steps with
  | refl => exact typed
  | next step _ ih => exact ih (forward step typed)

end Problem5.Work.Q097PendingSource
