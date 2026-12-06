import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q110OrdinaryEleven

open Omega
open Q039LinearExpansion (nodes)

/-! The equation solver proposes simple types. The verifier checks every binder and
application on the original subject; its soundness is independent of the solver. -/

private inductive Simple where
  | base
  | arr (dom cod : Simple)
  deriving DecidableEq

private def Simple.code : Simple → Ty
  | .base => .all .star (.var 0)
  | .arr a b => .arr a.code b.code

private theorem simpleKind (s : Simple) : HasKind d s.code .star := by
  induction s with
  | base => exact .all (.var rfl)
  | arr _ _ a b => exact .arr a b

private def verify (hint : Nat → Simple) (g : List Simple) (path : Nat) : Term → Option Simple
  | .var i => g[i]?
  | .lam b => (verify hint (hint (2*path) :: g) (2*path+1) b).map (.arr (hint (2*path)))
  | .app f u => do
    let .arr a b ← verify hint g (2*path) f | none
    if (← verify hint g (2*path+1) u) = a then some b else none

private theorem verifySound (ok : verify hint g path m = some s) :
    HasType d (g.map Simple.code) m s.code := by
  induction m generalizing path g s with
  | var i =>
    change g[i]? = some s at ok
    exact .var (by simp [List.getElem?_map, ok]) (simpleKind s)
  | lam body ih =>
    cases hb : verify hint (hint (2*path) :: g) (2*path+1) body with
    | none => simp [verify, hb] at ok
    | some b =>
      simp [verify, hb] at ok
      subst s
      exact .lam (simpleKind _) (ih hb)
  | app f u hf hu =>
    cases fn : verify hint g (2*path) f with
    | none => simp [verify, fn] at ok
    | some z =>
      cases z with
      | base => simp [verify, fn] at ok
      | arr a b =>
        cases arg : verify hint g (2*path+1) u with
        | none => simp [verify, fn, arg] at ok
        | some z =>
          by_cases same : z = a
          · subst z; simp [verify, fn, arg] at ok; subst s; exact .app (hf fn) (hu arg)
          · simp [verify, fn, arg, same] at ok

private inductive Expr where
  | v (name : Nat)
  | arr (dom cod : Expr)
  deriving DecidableEq

private abbrev Constraints := List (Expr × Expr)
private abbrev Assignments := List (Nat × Expr)

/-- Binary tree paths give each binder input and each node a distinct unknown. -/
private def constraints (g : List Nat) (path : Nat) : Term → Constraints
  | .var i => [(.v path, .v (g[i]?.getD 0))]
  | .lam b => (.v path, .arr (.v (2*path)) (.v (2*path+1))) ::
      constraints (2*path :: g) (2*path+1) b
  | .app f u => (.v (2*path), .arr (.v (2*path+1)) (.v path)) ::
      (constraints g (2*path) f ++ constraints g (2*path+1) u)

private def occurs (i : Nat) : Expr → Bool
  | .v j => i == j
  | .arr a b => occurs i a || occurs i b

private def replace (i : Nat) (t : Expr) : Expr → Expr
  | .v j => if i = j then t else .v j
  | .arr a b => .arr (replace i t a) (replace i t b)

/-- Fuel bounds the proposal stage. Exhaustion leaves a residual obligation. -/
private def solve : Nat → Constraints → Assignments → Option Assignments
  | 0, _, _ => none
  | _+1, [], assignment => some assignment
  | fuel+1, (left, right) :: rest, assignment =>
    if left = right then solve fuel rest assignment else
    match left, right with
    | .arr a b, .arr c d => solve fuel ((a,c) :: (b,d) :: rest) assignment
    | .v i, t | t, .v i =>
      if occurs i t then none else
      let sub := replace i t
      solve fuel (rest.map (fun (x,y) => (sub x, sub y)))
        ((i,t) :: assignment.map (fun (j,y) => (j, sub y)))

private def finish : Expr → Simple
  | .v _ => .base
  | .arr a b => .arr (finish a) (finish b)

private def candidate (m : Term) : Option Simple := do
  let assignment ← solve (4 * (nodes m + 1)^2) (constraints [] 1 m) []
  let hint := fun i => finish ((assignment.lookup i).getD (.v i))
  verify hint [] 1 m

/-- A successful check returns a Curry Fω derivation with an empty context. -/
def ordinary (m : Term) : Bool := (candidate m).isSome

theorem ordinarySound (ok : ordinary m = true) : Omega.Typable m := by
  unfold ordinary candidate at ok
  cases found : solve (4 * (nodes m + 1)^2) (constraints [] 1 m) [] with
  | none => simp [found] at ok
  | some assignment =>
    let hint := fun i => finish ((assignment.lookup i).getD (.v i))
    rw [found] at ok
    change (verify hint [] 1 m).isSome = true at ok
    cases typed : verify hint [] 1 m with
    | none => simp [typed] at ok
    | some s => exact ⟨[], [], s.code, by simp, verifySound (d := []) typed⟩

end Problem5.Work.Q110OrdinaryEleven
