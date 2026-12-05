import Problem5.Work.Q012
import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q035LetReplay
open Omega

/-- Type abstractions and instantiations erase. A mark remembers the original
    application of the outer variable, before abstracting it at P. -/
inductive Evidence where
  | var (i : Nat)
  | lam (a : Ty) (body : Evidence)
  | app (fn arg : Evidence)
  | gen (body : Evidence)
  | inst (fn : Evidence) (a : Ty)
  | mark (arg : Evidence)

def Evidence.term : Evidence → Term
  | .var i => .var i
  | .lam _ b => .lam b.term
  | .app f u => .app f.term u.term
  | .gen b | .inst b _ | .mark b => b.term

def Evidence.restore (c : Evidence) (r : Nat → Nat) (z : Nat) : Term :=
  match c with
  | .var i => .var (r i)
  | .lam _ b => .lam (b.restore (upRen r) (z+1))
  | .app f u => .app (f.restore r z) (u.restore r z)
  | .gen b | .inst b _ => b.restore r z
  | .mark b => .app (.var z) (b.restore r z)

theorem Evidence.marked (c : Evidence) (r : Nat → Nat) (z : Nat) :
    Q012.Marked r z c.term (c.restore r z) := by
  induction c generalizing r z with
  | var => exact .var
  | lam _ _ ih => exact .lam (ih _ _)
  | app _ _ ihf ihu => exact .app (ihf _ _) (ihu _ _)
  | gen _ ih | inst _ _ ih => exact ih _ _
  | mark _ ih => exact .mark (ih _ _)

/-- The certificate language uses only proper type variables, arrows, and
    quantification at kind star. Each successful kind check supplies its proof. -/
private def proper (d : List Kind) (t : Ty) : Option (PLift (HasKind d t .star)) :=
  match t with
  | .var i => if h : d[i]? = some .star then some ⟨.var h⟩ else none
  | .arr a b => do
    let ka ← proper d a
    let kb ← proper d b
    return ⟨.arr ka.down kb.down⟩
  | .all .star b => do
    let kb ← proper (.star :: d) b
    return ⟨.all kb.down⟩
  | _ => none

def Evidence.infer (c : Evidence) (d : List Kind) (g : List Ty) :
    Option {a : Ty // HasType d g c.term a} :=
  match c with
  | .var i => do
    match h : g[i]? with
    | none => none
    | some a =>
      let ka ← proper d a
      return ⟨a, .var h ka.down⟩
  | .lam a b => do
    let ka ← proper d a
    let ⟨v, hv⟩ ← b.infer d (a :: g)
    return ⟨.arr a v, .lam ka.down hv⟩
  | .app f u => do
    let ⟨.arr a b, hf⟩ ← f.infer d g | none
    let ⟨t, hu⟩ ← u.infer d g
    if h : t = a then return ⟨b, .app hf (h ▸ hu)⟩ else none
  | .gen b => do
    let ⟨t, h⟩ ← b.infer (.star :: d) (g.map (Ty.rename Nat.succ))
    return ⟨.all .star t, .gen h⟩
  | .inst f a => do
    let ⟨.all .star b, hf⟩ ← f.infer d g | none
    let ka ← proper d a
    return ⟨instantiate b a, .inst hf ka.down⟩
  | .mark u => u.infer d g

/-- Use one ambient proper type variable for the residual monotype parameters. -/
def Evidence.accepts (c : Evidence) (operand : Term) : Bool :=
  (c.infer [.star] []).isSome && decide (Term.lam (c.restore Nat.succ 0) = operand)

theorem Evidence.operandAtP (c : Evidence) (ok : c.accepts operand = true) :
    ∃ a, HasType [] [] operand (.arr Q027NormalTest.P a) := by
  obtain ⟨checked, same⟩ := Bool.and_eq_true_iff.mp ok
  cases found : c.infer [.star] [] with
  | none => simp [found] at checked
  | some result =>
    obtain ⟨a, typed⟩ := result
    have kp : HasKind [.star] Q027NormalTest.P .star := .all (.arr (.var rfl) (.var rfl))
    have marked := Q012.marksType (g' := [Q027NormalTest.P]) typed (c.marked Nat.succ 0)
      (by intro i t e; simp at e) rfl
    have body := HasType.lam kp marked
    have supplied : HasType [.star] [] operand (.arr Q027NormalTest.P a) := of_decide_eq_true same ▸ body
    have closed := HasType.gen (g := []) supplied
    exact ⟨instantiate a Q027NormalTest.P, .inst closed (.all (.arr (.var rfl) (.var rfl)))⟩

theorem observerAtP (typed : HasType [] [] operand (.arr Q027NormalTest.P a)) :
    HasType [] [] (.app Q031FixedObserver.observer operand) a :=
  .app (.lam (Q012.resultKind typed)
    (.app (.var rfl (Q012.resultKind typed)) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))) typed

-- BEGIN REPLAY TABLE
private def rows : List (Term × Evidence) := [
  -- S17-01
  ((.lam (.lam (.lam (.app (.app (.app (.var 2) (.lam (.app (.var 0) (.app (.var 0) (.var 1))))) (.lam (.lam (.var 1)))) (.var 1))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.app (.inst (.inst (.var 0) (.arr (.var 0) (.var 0))) (.var 0)) (.app (.inst (.inst (.var 0) (.var 0)) (.var 0)) (.var 1))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1)))))) (.var 1))))),
  -- S17-02
  ((.lam (.lam (.lam (.app (.app (.app (.var 2) (.lam (.app (.var 0) (.app (.var 0) (.var 2))))) (.lam (.lam (.var 1)))) (.var 0))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.app (.inst (.inst (.var 0) (.arr (.var 0) (.var 0))) (.var 0)) (.app (.inst (.inst (.var 0) (.var 0)) (.var 0)) (.var 2))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1)))))) (.var 0))))),
  -- S17-03
  ((.lam (.lam (.lam (.app (.app (.app (.var 2) (.lam (.app (.var 0) (.lam (.app (.var 1) (.var 2)))))) (.lam (.var 0))) (.var 1))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.inst (.var 0) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 1) (.var 0)) (.var 2)))))) (.gen (.lam (.var 0) (.var 0)))) (.var 1))))),
  -- S17-04
  ((.lam (.lam (.lam (.app (.app (.app (.var 2) (.lam (.app (.var 0) (.lam (.app (.var 1) (.var 3)))))) (.lam (.var 0))) (.var 0))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.inst (.var 0) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 1) (.var 0)) (.var 3)))))) (.gen (.lam (.var 0) (.var 0)))) (.var 0))))),
  -- S17-05
  ((.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.var 0) (.app (.var 0) (.lam (.var 2)))))) (.lam (.app (.var 0) (.var 2))))))),
   (.lam (.var 0) (.lam (.arr (.var 0) (.var 0)) (.app (.mark (.lam (.all .star (.arr (.arr (.var 1) (.var 0)) (.var 0))) (.app (.inst (.var 0) (.var 0)) (.app (.inst (.var 0) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 2)))))) (.gen (.lam (.arr (.var 1) (.var 0)) (.app (.var 0) (.var 2)))))))),
  -- S17-06
  ((.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.var 0) (.app (.var 0) (.lam (.var 3)))))) (.lam (.app (.var 0) (.var 1))))))),
   (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.arr (.var 1) (.var 0)) (.var 0))) (.app (.inst (.var 0) (.var 0)) (.app (.inst (.var 0) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 3)))))) (.gen (.lam (.arr (.var 1) (.var 0)) (.app (.var 0) (.var 1)))))))),
  -- S17-07
  ((.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.app (.var 0) (.app (.var 0) (.var 1))) (.var 2)))) (.lam (.lam (.var 1))))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.app (.app (.inst (.inst (.var 0) (.arr (.var 0) (.var 0))) (.var 0)) (.app (.inst (.inst (.var 0) (.var 0)) (.var 0)) (.var 1))) (.var 2)))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1))))))))),
  -- S17-08
  ((.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.app (.var 0) (.app (.var 0) (.var 2))) (.var 1)))) (.lam (.lam (.var 1))))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.app (.app (.inst (.inst (.var 0) (.arr (.var 0) (.var 0))) (.var 0)) (.app (.inst (.inst (.var 0) (.var 0)) (.var 0)) (.var 2))) (.var 1)))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1))))))))),
  -- S17-09
  ((.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.app (.var 0) (.lam (.app (.var 1) (.var 2)))) (.var 2)))) (.lam (.var 0)))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.app (.inst (.var 0) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 1) (.var 0)) (.var 2)))) (.var 2)))) (.gen (.lam (.var 0) (.var 0))))))),
  -- S17-10
  ((.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.app (.var 0) (.lam (.app (.var 1) (.var 3)))) (.var 1)))) (.lam (.var 0)))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.app (.inst (.var 0) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 1) (.var 0)) (.var 3)))) (.var 1)))) (.gen (.lam (.var 0) (.var 0))))))),
  -- S17-11
  ((.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.var 0) (.app (.app (.var 0) (.lam (.var 2))) (.var 2))))) (.lam (.var 0)))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.inst (.var 0) (.var 0)) (.app (.app (.inst (.var 0) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 2))) (.var 2))))) (.gen (.lam (.var 0) (.var 0))))))),
  -- S17-12
  ((.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.var 0) (.app (.app (.var 0) (.lam (.var 3))) (.var 1))))) (.lam (.var 0)))))),
   (.lam (.var 0) (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.inst (.var 0) (.var 0)) (.app (.app (.inst (.var 0) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 3))) (.var 1))))) (.gen (.lam (.var 0) (.var 0))))))),
  -- S17-13
  ((.lam (.lam (.app (.app (.app (.var 1) (.lam (.app (.var 0) (.app (.var 0) (.var 1))))) (.lam (.lam (.var 1)))) (.lam (.var 0))))),
   (.lam (.var 0) (.app (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.app (.inst (.inst (.var 0) (.arr (.var 0) (.var 0))) (.arr (.var 0) (.var 0))) (.app (.inst (.inst (.var 0) (.var 0)) (.var 0)) (.var 1))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1)))))) (.lam (.var 0) (.var 0))))),
  -- S17-14
  ((.lam (.lam (.app (.app (.app (.var 1) (.lam (.app (.var 0) (.lam (.app (.var 1) (.var 2)))))) (.lam (.var 0))) (.lam (.var 0))))),
   (.lam (.var 0) (.app (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.inst (.var 0) (.arr (.arr (.var 0) (.var 0)) (.var 0))) (.lam (.arr (.var 0) (.var 0)) (.app (.inst (.var 1) (.var 0)) (.var 2)))))) (.gen (.lam (.var 0) (.var 0)))) (.lam (.var 0) (.var 0))))),
  -- S17-15
  ((.lam (.lam (.app (.app (.var 1) (.lam (.app (.var 0) (.app (.var 0) (.lam (.var 2)))))) (.lam (.app (.var 0) (.lam (.var 0))))))),
   (.lam (.arr (.arr (.var 0) (.var 0)) (.var 0)) (.app (.mark (.lam (.all .star (.all .star (.arr (.arr (.arr (.var 1) (.var 1)) (.var 0)) (.var 0)))) (.app (.inst (.inst (.var 0) (.var 0)) (.var 0)) (.app (.inst (.inst (.var 0) (.var 0)) (.arr (.arr (.var 0) (.var 0)) (.var 0))) (.lam (.arr (.var 0) (.var 0)) (.var 2)))))) (.gen (.gen (.lam (.arr (.arr (.var 1) (.var 1)) (.var 0)) (.app (.var 0) (.lam (.var 1) (.var 0))))))))),
  -- S17-16
  ((.lam (.lam (.app (.app (.var 1) (.lam (.lam (.app (.var 1) (.app (.var 1) (.lam (.var 1))))))) (.lam (.app (.var 0) (.var 1)))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.arr (.var 1) (.var 0)) (.var 0))) (.lam (.arr (.var 0) (.var 0)) (.app (.inst (.var 1) (.var 0)) (.app (.inst (.var 1) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 1))))))) (.gen (.lam (.arr (.var 1) (.var 0)) (.app (.var 0) (.var 1))))))),
  -- S17-17
  ((.lam (.lam (.app (.app (.var 1) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.var 2))))) (.lam (.lam (.var 1)))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.lam (.var 0) (.app (.app (.inst (.inst (.var 1) (.arr (.var 0) (.var 0))) (.var 0)) (.app (.inst (.inst (.var 1) (.var 0)) (.var 0)) (.var 0))) (.var 2))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1)))))))),
  -- S17-18
  ((.lam (.lam (.app (.app (.var 1) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 2))) (.var 0))))) (.lam (.lam (.var 1)))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.lam (.var 0) (.app (.app (.inst (.inst (.var 1) (.arr (.var 0) (.var 0))) (.var 0)) (.app (.inst (.inst (.var 1) (.var 0)) (.var 0)) (.var 2))) (.var 0))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1)))))))),
  -- S17-19
  ((.lam (.lam (.app (.app (.var 1) (.lam (.app (.app (.var 0) (.app (.var 0) (.var 1))) (.lam (.var 0))))) (.lam (.lam (.var 1)))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.app (.app (.inst (.inst (.var 0) (.arr (.var 0) (.var 0))) (.arr (.var 0) (.var 0))) (.app (.inst (.inst (.var 0) (.var 0)) (.var 0)) (.var 1))) (.lam (.var 0) (.var 0))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1)))))))),
  -- S17-20
  ((.lam (.lam (.app (.app (.var 1) (.lam (.lam (.app (.app (.var 1) (.lam (.app (.var 2) (.var 1)))) (.var 2))))) (.lam (.var 0))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.app (.inst (.var 1) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 2) (.var 0)) (.var 1)))) (.var 2))))) (.gen (.lam (.var 0) (.var 0)))))),
  -- S17-21
  ((.lam (.lam (.app (.app (.var 1) (.lam (.lam (.app (.app (.var 1) (.lam (.app (.var 2) (.var 3)))) (.var 0))))) (.lam (.var 0))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.app (.inst (.var 1) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 2) (.var 0)) (.var 3)))) (.var 0))))) (.gen (.lam (.var 0) (.var 0)))))),
  -- S17-22
  ((.lam (.lam (.app (.app (.var 1) (.lam (.lam (.app (.var 1) (.app (.app (.var 1) (.lam (.var 1))) (.var 2)))))) (.lam (.var 0))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 1) (.var 0)) (.app (.app (.inst (.var 1) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 1))) (.var 2)))))) (.gen (.lam (.var 0) (.var 0)))))),
  -- S17-23
  ((.lam (.lam (.app (.app (.var 1) (.lam (.lam (.app (.var 1) (.app (.app (.var 1) (.lam (.var 3))) (.var 0)))))) (.lam (.var 0))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 1) (.var 0)) (.app (.app (.inst (.var 1) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 3))) (.var 0)))))) (.gen (.lam (.var 0) (.var 0)))))),
  -- S17-24
  ((.lam (.lam (.app (.app (.var 1) (.lam (.app (.app (.var 0) (.lam (.app (.var 1) (.var 2)))) (.lam (.var 0))))) (.lam (.var 0))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.app (.inst (.var 0) (.arr (.arr (.var 0) (.var 0)) (.var 0))) (.lam (.arr (.var 0) (.var 0)) (.app (.inst (.var 1) (.var 0)) (.var 2)))) (.lam (.var 0) (.var 0))))) (.gen (.lam (.var 0) (.var 0)))))),
  -- S17-25
  ((.lam (.lam (.app (.app (.var 1) (.lam (.app (.var 0) (.app (.app (.var 0) (.lam (.var 2))) (.lam (.var 0)))))) (.lam (.var 0))))),
   (.lam (.var 0) (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.app (.inst (.var 0) (.var 0)) (.app (.app (.inst (.var 0) (.arr (.arr (.var 0) (.var 0)) (.var 0))) (.lam (.arr (.var 0) (.var 0)) (.var 2))) (.lam (.var 0) (.var 0)))))) (.gen (.lam (.var 0) (.var 0)))))),
  -- S17-26
  ((.lam (.app (.app (.var 0) (.lam (.lam (.app (.var 1) (.app (.var 1) (.lam (.var 1))))))) (.lam (.app (.var 0) (.lam (.var 0)))))),
   (.app (.mark (.lam (.all .star (.all .star (.arr (.arr (.arr (.var 1) (.var 1)) (.var 0)) (.var 0)))) (.lam (.arr (.arr (.var 0) (.var 0)) (.var 0)) (.app (.inst (.inst (.var 1) (.var 0)) (.var 0)) (.app (.inst (.inst (.var 1) (.var 0)) (.arr (.arr (.var 0) (.var 0)) (.var 0))) (.lam (.arr (.var 0) (.var 0)) (.var 1))))))) (.gen (.gen (.lam (.arr (.arr (.var 1) (.var 1)) (.var 0)) (.app (.var 0) (.lam (.var 1) (.var 0)))))))),
  -- S17-27
  ((.lam (.app (.app (.var 0) (.lam (.lam (.lam (.app (.app (.var 2) (.app (.var 2) (.var 0))) (.var 1)))))) (.lam (.lam (.var 1))))),
   (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.lam (.var 0) (.lam (.var 0) (.app (.app (.inst (.inst (.var 2) (.arr (.var 0) (.var 0))) (.var 0)) (.app (.inst (.inst (.var 2) (.var 0)) (.var 0)) (.var 0))) (.var 1)))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1))))))),
  -- S17-28
  ((.lam (.app (.app (.var 0) (.lam (.lam (.lam (.app (.app (.var 2) (.app (.var 2) (.var 1))) (.var 0)))))) (.lam (.lam (.var 1))))),
   (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.lam (.var 0) (.lam (.var 0) (.app (.app (.inst (.inst (.var 2) (.arr (.var 0) (.var 0))) (.var 0)) (.app (.inst (.inst (.var 2) (.var 0)) (.var 0)) (.var 1))) (.var 0)))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1))))))),
  -- S17-29
  ((.lam (.app (.app (.var 0) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.lam (.var 0)))))) (.lam (.lam (.var 1))))),
   (.app (.mark (.lam (.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))) (.lam (.var 0) (.app (.app (.inst (.inst (.var 1) (.arr (.var 0) (.var 0))) (.arr (.var 0) (.var 0))) (.app (.inst (.inst (.var 1) (.var 0)) (.var 0)) (.var 0))) (.lam (.var 0) (.var 0)))))) (.gen (.gen (.lam (.var 1) (.lam (.var 0) (.var 1))))))),
  -- S17-30
  ((.lam (.app (.app (.var 0) (.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.var 3) (.var 1)))) (.var 1)))))) (.lam (.var 0)))),
   (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.lam (.var 0) (.app (.app (.inst (.var 2) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 3) (.var 0)) (.var 1)))) (.var 1)))))) (.gen (.lam (.var 0) (.var 0))))),
  -- S17-31
  ((.lam (.app (.app (.var 0) (.lam (.lam (.lam (.app (.app (.var 2) (.lam (.app (.var 3) (.var 2)))) (.var 0)))))) (.lam (.var 0)))),
   (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.lam (.var 0) (.app (.app (.inst (.var 2) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 3) (.var 0)) (.var 2)))) (.var 0)))))) (.gen (.lam (.var 0) (.var 0))))),
  -- S17-32
  ((.lam (.app (.app (.var 0) (.lam (.lam (.lam (.app (.var 2) (.app (.app (.var 2) (.lam (.var 1))) (.var 1))))))) (.lam (.var 0)))),
   (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.lam (.var 0) (.app (.inst (.var 2) (.var 0)) (.app (.app (.inst (.var 2) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 1))) (.var 1))))))) (.gen (.lam (.var 0) (.var 0))))),
  -- S17-33
  ((.lam (.app (.app (.var 0) (.lam (.lam (.lam (.app (.var 2) (.app (.app (.var 2) (.lam (.var 2))) (.var 0))))))) (.lam (.var 0)))),
   (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.lam (.var 0) (.app (.inst (.var 2) (.var 0)) (.app (.app (.inst (.var 2) (.arr (.var 0) (.var 0))) (.lam (.var 0) (.var 2))) (.var 0))))))) (.gen (.lam (.var 0) (.var 0))))),
  -- S17-34
  ((.lam (.app (.app (.var 0) (.lam (.lam (.app (.app (.var 1) (.lam (.app (.var 2) (.var 1)))) (.lam (.var 0)))))) (.lam (.var 0)))),
   (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.app (.inst (.var 1) (.arr (.arr (.var 0) (.var 0)) (.var 0))) (.lam (.arr (.var 0) (.var 0)) (.app (.inst (.var 2) (.var 0)) (.var 1)))) (.lam (.var 0) (.var 0)))))) (.gen (.lam (.var 0) (.var 0))))),
  -- S17-35
  ((.lam (.app (.app (.var 0) (.lam (.lam (.app (.var 1) (.app (.app (.var 1) (.lam (.var 1))) (.lam (.var 0))))))) (.lam (.var 0)))),
   (.app (.mark (.lam (.all .star (.arr (.var 0) (.var 0))) (.lam (.var 0) (.app (.inst (.var 1) (.var 0)) (.app (.app (.inst (.var 1) (.arr (.arr (.var 0) (.var 0)) (.var 0))) (.lam (.arr (.var 0) (.var 0)) (.var 1))) (.lam (.var 0) (.var 0))))))) (.gen (.lam (.var 0) (.var 0)))))
]
-- END REPLAY TABLE

/-- Literal operands in S17-01 through S17-35 order from the pinned input list. -/
def residuals : List Term := rows.map Prod.fst

theorem residualCount : residuals.length = 35 := rfl

private theorem rowsChecked : rows.all (fun row => row.2.accepts row.1) = true := by decide

theorem allSize17AtP (member : v ∈ residuals) : ∃ a, HasType [] [] v (.arr Q027NormalTest.P a) := by
  obtain ⟨⟨_,c⟩, atRow, rfl⟩ := List.mem_map.mp member
  exact c.operandAtP (List.all_eq_true.mp rowsChecked _ atRow)

theorem allSize17 (member : v ∈ residuals) : Omega.Typable (.app Q031FixedObserver.observer v) := by
  obtain ⟨a, ht⟩ := allSize17AtP member
  exact ⟨[], [], a, by simp, observerAtP ht⟩

end Problem5.Work.Q035LetReplay
