import Problem5.Work.Q026Telescope

namespace Problem5.Work.Q047SpineVariable

open Problem5
open Problem5.Omega
open Problem5.Work.Q001Basis
open Problem5.Work.Q006Confluence
open Problem5.Work.Q024OrderedInstances

/-! # Q047: a declared finite-spine variable

`U 0` is `forall X.X`, and every successor adds one arrow below the
universal.  The theorem at the end is indexed by an arbitrary term context
entry, so it does not assume a singleton context or a first de Bruijn index.
-/

def spine : Nat -> Ty
  | 0 => .all .star (.var 0)
  | n + 1 => .all .star (.arr (.var 0) (spine n))

private theorem singleton (h : HasType d g m t) (subject : m = .var i)
    (entry : g[i]? = some a) :
    HasType d [a] (.var 0) t := by
  induction h generalizing a with
  | var found k =>
      cases subject
      rw [entry] at found
      cases found
      exact .var rfl k
  | lam | app => cases subject
  | gen _ ih => exact .gen (ih subject (by simp [entry]))
  | inst _ k ih => exact .inst (ih subject entry) k
  | conv _ eq k ih => exact .conv (ih subject entry) eq k

private theorem proper (n : Nat) : HasKind d (spine n) .star := by
  induction n generalizing d with
  | zero => exact .all (.var rfl)
  | succ n ih => exact .all (.arr (.var rfl) (ih (d := .star :: d)))

private theorem spineSub (n : Nat) (s : Nat -> Ty) :
    (spine n).subst s = spine n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [spine, Ty.subst, liftSub, ih]

private theorem normal (n : Nat) : Q020Spine.BetaNormal (spine n) := by
  induction n with
  | zero => exact .all .var
  | succ n ih => exact .all (.arr .var ih)

private theorem amount (n : Nat) : Q020Spine.arrowSpine (spine n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spine, Q020Spine.arrowSpine, ih]

private theorem distinguish {i j : Nat} (e : Conv (spine i) (spine j)) :
    i = j := by
  obtain ⟨_, left, right⟩ := Q006Confluence.convJoin e
  have leftNormal := Q020Spine.normalStarEq (normal i) left
  have rightNormal := Q020Spine.normalStarEq (normal j) right
  exact (amount i).symm.trans
    ((congrArg Q020Spine.arrowSpine (leftNormal.symm.trans rightNormal)).trans
      (amount j))

/-! Matching one outer binder of `U_(i+1)` against an arrow target leaves
exactly the codomain conversion `U_i ~ U_j`. -/
private theorem tail (i j : Nat)
    (h : HasType d [spine (i + 1)] (.var 0)
      (.arr (spine 0) (spine j))) :
    i = j := by
  have matched :=
    (Q026Telescope.manyArrow d [.star] (.var 0) (spine i)
      (spine 0) (spine j) (proper (i + 1)) (proper 0) (proper j)).mp
      (.lam (proper (i + 1)) h)
  obtain ⟨x, _, _, endpoint⟩ := matched
  change Conv ((spine i).subst _) (spine j) at endpoint
  rw [spineSub] at endpoint
  exact distinguish endpoint

/-- Exact arbitrary-context reuse criterion for the finite-spine family. -/
theorem spineVariable (d : List Kind) (g : List Ty) (x i j : Nat)
    (entry : g[x]? = some (spine i)) :
    HasType d g (.var x) (spine j) ↔ i = 0 ∨ i = j := by
  constructor
  · intro h
    cases i with
    | zero => exact .inl rfl
    | succ i =>
        apply Or.inr
        have v := singleton h rfl entry
        cases j with
        | zero =>
            -- Instantiate the assumed `U₀` target at an arrow whose
            -- codomain is the declared positive spine.
            have arrow := HasType.inst v
              (HasKind.arr (proper 0) (proper (i + 1)))
            have impossible : i = i + 1 := tail i (i + 1) arrow
            omega
        | succ j =>
            have arrow := HasType.inst v (proper 0)
            have endpoint :
                HasType d [spine (i + 1)] (.var 0)
                  (.arr (spine 0) (spine j)) := by
              simpa [spine, instantiate, Ty.subst, spineSub] using arrow
            exact congrArg Nat.succ (tail i j endpoint)
  · rintro (rfl | rfl)
    · exact .inst (.var entry (proper 0)) (proper _)
    · exact .var entry (proper _)

theorem spineVariableBottom (j : Nat) :
    HasType [] [spine 0] (.var 0) (spine j) :=
  (spineVariable [] [spine 0] 0 0 j rfl).2 (.inl rfl)

theorem spineVariableRejectsPositiveDistinct
    (d : List Kind) (g : List Ty) (x i j : Nat)
    (entry : g[x]? = some (spine i))
    (positive : i ≠ 0) (different : i ≠ j) :
    ¬HasType d g (.var x) (spine j) := by
  intro h
  rcases (spineVariable d g x i j entry).mp h with h0 | hij
  · exact positive h0
  · exact different hij

end Problem5.Work.Q047SpineVariable
