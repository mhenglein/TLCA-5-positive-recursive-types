import Problem5.Work.Q062SpineReplay
import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q097PendingSupply

open Omega Q043ConsumerSets Q006Confluence Q062SpineReplay
open Q013 (renameTerm)
open Q039LinearExpansion (Context)

/-- Move pending applications under a lambda binder. A lifted operand keeps
    exactly its original free variables. Context rules allow the move anywhere. -/
inductive Move : Term → Term → Prop where
  | root (b u : Term) (vs : List Term) :
      Move (apps (.app (.lam b) u) vs)
        (.app (.lam (apps b (vs.map (renameTerm Nat.succ)))) u)
  | lam : Move m n → Move (.lam m) (.lam n)
  | left : Move f g → Move (.app f u) (.app g u)
  | right : Move u v → Move (.app f u) (.app f v)

theorem inContext (c : Context) (step : Move m n) : Move (c.fill m) (c.fill n) := by
  induction c with
  | hole => exact step
  | lam _ ih => exact .lam ih
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

private abbrev Sub (d d' : List Kind) (s : Nat → Ty) :=
  ∀ i, d[i]? = some .star → Proper d' (s i)

private theorem underSub (ok : Sub d d' s) : Sub (.star :: d) (.star :: d') (liftSub s) := by
  intro i loc
  cases i with
  | zero => exact .var rfl
  | succ j => exact properRen (ok j loc) (fun _ eq => eq)

private theorem subProper (p : Proper d t) (ok : Sub d d' s) : Proper d' (t.subst s) := by
  induction p generalizing d' s with
  | var loc => exact ok _ loc
  | arr _ _ a b => exact .arr (a ok) (b ok)
  | all _ ih => exact .all (ih (underSub ok))

private theorem subContext (g : List Ty) (s : Nat → Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (liftSub s)) =
      (g.map (Ty.subst s)).map (Ty.rename Nat.succ) := by
  simp only [List.map_map]
  congr 1
  funext t
  simp [tySR,tyRS,liftSub]

private theorem subTyping (h : SystemF d g m t) (ok : Sub d d' s) :
    SystemF d' (g.map (Ty.subst s)) m (t.subst s) := by
  induction h generalizing d' s with
  | var loc pt => exact .var (by simp [loc]) (subProper pt ok)
  | lam pa _ ih => exact .lam (subProper pa ok) (ih ok)
  | app _ _ hf hu => exact .app (hf ok) (hu ok)
  | gen _ ih => exact .gen (subContext _ _ ▸ ih (underSub ok))
  | inst _ pa ih => rw [instSub]; exact .inst (ih ok) (subProper pa ok)

private inductive View : List Kind → List Ty → Term → Ty → Prop where
  | arr : Proper d a → SystemF d (a :: g) b t → View d g b (.arr a t)
  | all : View (.star :: d) (g.map (Ty.rename Nat.succ)) b t → View d g b (.all .star t)

private theorem subView (h : View d g m t) (ok : Sub d d' s) :
    View d' (g.map (Ty.subst s)) m (t.subst s) := by
  induction h generalizing d' s with
  | arr pa hb => exact .arr (subProper pa ok) (subTyping hb ok)
  | all _ ih => exact .all (subContext _ _ ▸ ih (underSub ok))

private theorem lambdaView (h : SystemF d g v t) (eq : v = .lam m) : View d g m t := by
  induction h with
  | var | app => cases eq
  | lam p b => cases eq; exact .arr p b
  | gen _ ih => exact .all (ih eq)
  | @inst d g _ t a _ pa ih =>
    cases ih eq with
    | all view =>
      let s : Nat → Ty := fun | 0 => a | i+1 => .var i
      have ok : Sub (.star :: d) d s := by
        intro i loc
        cases i with
        | zero => exact pa
        | succ i => exact .var loc
      have context : (g.map (Ty.rename Nat.succ)).map (Ty.subst s) = g := by
        simp only [List.map_map]
        have same : Ty.subst s ∘ Ty.rename Nat.succ = id := by
          funext z
          change (z.rename Nat.succ).subst s = z
          rw [tySR]
          exact tyIdentity _
        simp [same]
      exact context ▸ subView view ok

/-- An arrow-typed lambda has a body derivation at that actual domain
    and codomain, including when the last step was an instantiation. -/
theorem strictLambdaBody (h : SystemF d g (.lam b) (.arr a t)) : SystemF d (a :: g) b t := by
  cases lambdaView h rfl with
  | arr _ typed => exact typed

private theorem back (typed : SystemF d g n t) (step : Move m n) : SystemF d g m t := by
  induction typed generalizing m with
  | var => cases step
  | lam pa body ih => cases step with | lam sub => exact .lam pa (ih sub)
  | app fn arg ihf ihu =>
    cases step with
    | root b u vs =>
      cases lambdaView fn rfl with
      | arr pa body => exact spineReplay body arg pa
    | left sub => exact .app (ihf sub) arg
    | right sub => exact .app fn (ihu sub)
  | gen _ ih => exact .gen (ih step)
  | inst _ pa ih => exact .inst (ih step) pa

inductive Moves : Term → Term → Prop where
  | refl : Moves m m
  | next : Move m n → Moves n k → Moves m k

/-- Any finite sequence transports a strict System F derivation back to the
    original raw term, in exactly the same context and at the same result type. -/
theorem strictOriginal (steps : Moves m n) (typed : SystemF d g n t) :
    SystemF d g m t := by
  induction steps with
  | refl => exact typed
  | next step _ ih => exact back (ih typed) step

end Problem5.Work.Q097PendingSupply
