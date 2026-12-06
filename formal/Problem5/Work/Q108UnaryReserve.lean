import Problem5.Work.Q055PushPeel

namespace Problem5.Work.Q108UnaryReserve

open Problem5
open Omega
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)
open Q055PushPeel

/-! This file adds a captured-result family to Q055's unary program fragment.
    The bound unary closure is not a composition program: it returns a ground
    seed captured from its surrounding scope.  The result is nevertheless
    typed on the original supplied term at a finite rigid target. -/

abbrev o := SimpleTy.atom 0
abbrev endo := SimpleTy.arr o o
abbrev wordTy := SimpleTy.arr endo (.arr endo endo)

def capturedClient (p : Program) : Term :=
  .lam (.lam (.lam
    (.app (.app (.lam (.lam (.var 2))) (p.emit Nat.succ)) (.var 0))))

private abbrev groundTarget : Ty := Q025UniversalDomains.bottom
private abbrev rigidTarget : Ty := scheme ⟨0, 0⟩

private theorem dStable : D.rename Nat.succ = D := by
  rfl

private theorem groundProper : Q043ConsumerSets.Proper [] groundTarget :=
  .all (.var rfl)

private theorem emittedTarget (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF []
      [groundTarget, scheme peelE, scheme pushE, D]
      (p.emit Nat.succ) (scheme e) := by
  apply targetProgram (r := Nat.succ) p effect
  intro i x loc
  cases i with
  | zero => cases loc; rfl
  | succ i =>
    cases i with
    | zero => cases loc; rfl
    | succ i => simp at loc

private theorem capturedValue (e : Effect) :
    Q043ConsumerSets.SystemF []
      [groundTarget, scheme peelE, scheme pushE, D]
      (.lam (.lam (.var 2)))
      (.arr (scheme e) (.arr groundTarget groundTarget)) := by
  apply Q043ConsumerSets.SystemF.lam (schemeProper e)
  apply Q043ConsumerSets.SystemF.lam groundProper
  exact .var rfl groundProper

private theorem capturedBody (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF []
      [groundTarget, scheme peelE, scheme pushE, D]
      (.app (.app (.lam (.lam (.var 2))) (p.emit Nat.succ)) (.var 0))
      groundTarget := by
  exact .app
    (Q043ConsumerSets.SystemF.app
      (capturedValue e)
      (emittedTarget p e effect))
    (.var rfl groundProper)

private theorem capturedSystemF (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF [] [D] (capturedClient p)
      (.arr (scheme pushE) (.arr (scheme peelE)
        (.arr groundTarget groundTarget))) := by
  apply Q043ConsumerSets.SystemF.lam (schemeProper pushE)
  apply Q043ConsumerSets.SystemF.lam (schemeProper peelE)
  apply Q043ConsumerSets.SystemF.lam groundProper
  exact capturedBody p e effect

private theorem suppliedSystemF (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF [] [] (supplied (capturedClient p))
      (.arr D (.arr groundTarget groundTarget)) := by
  have push : Q043ConsumerSets.SystemF [] [D] Term.kestrel (scheme pushE) :=
    .gen (.lam (.var rfl) (.lam
      (Q043ConsumerSets.Proper.all (.arr (.var rfl) (.var rfl)))
      (.var rfl (.var rfl))))
  have pop : Q043ConsumerSets.SystemF [] [D] peel (scheme peelE) := by
    exact .gen (.lam (.arr (Q043ConsumerSets.Proper.all (.arr (.var rfl) (.var rfl))) (.var rfl))
      (.app (.var rfl (.arr (Q043ConsumerSets.Proper.all
        (.arr (.var rfl) (.var rfl))) (.var rfl)))
        (.var rfl (Q043ConsumerSets.Proper.all (.arr (.var rfl) (.var rfl))))))
  apply Q043ConsumerSets.SystemF.lam
    (Q043ConsumerSets.Proper.all (.arr (.var rfl) (.var rfl)))
  exact .app (.app (capturedSystemF p e effect) push) pop

private theorem emittedTargetAt (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF [.star]
      [.var 0, scheme peelE, scheme pushE, D]
      (p.emit Nat.succ) (scheme e) := by
  apply targetProgram (d := [.star]) (r := Nat.succ) p effect
  intro i x loc
  cases i with
  | zero => cases loc; rfl
  | succ i =>
    cases i with
    | zero => cases loc; rfl
    | succ i => simp at loc

private theorem rigidValue (e : Effect) :
    Q043ConsumerSets.SystemF [.star]
      [.var 0, scheme peelE, scheme pushE, D]
      (.lam (.lam (.var 2)))
      (.arr (scheme e) (.arr (.var 0) (.var 0))) := by
  apply Q043ConsumerSets.SystemF.lam (schemeProper e)
  apply Q043ConsumerSets.SystemF.lam (.var rfl)
  exact .var rfl (.var rfl)

private theorem rigidBody (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF [.star]
      [.var 0, scheme peelE, scheme pushE, D]
      (.app (.app (.lam (.lam (.var 2))) (p.emit Nat.succ)) (.var 0))
      (.var 0) := by
  exact .app
    (Q043ConsumerSets.SystemF.app
      (rigidValue e)
      (emittedTargetAt p e effect))
    (.var rfl (.var rfl))

private theorem rigidSystemF (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF [] [D] (capturedClient p)
      (.arr (scheme pushE) (.arr (scheme peelE) rigidTarget)) := by
  apply Q043ConsumerSets.SystemF.lam (schemeProper pushE)
  apply Q043ConsumerSets.SystemF.lam (schemeProper peelE)
  apply Q043ConsumerSets.SystemF.gen
  apply Q043ConsumerSets.SystemF.lam (.var rfl)
  simpa [schemeRen, stack, dStable] using rigidBody p e effect

private theorem suppliedRigidSystemF (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF [] [] (supplied (capturedClient p))
      (.arr D rigidTarget) := by
  have push : Q043ConsumerSets.SystemF [] [D] Term.kestrel (scheme pushE) :=
    .gen (.lam (.var rfl) (.lam
      (Q043ConsumerSets.Proper.all (.arr (.var rfl) (.var rfl)))
      (.var rfl (.var rfl))))
  have pop : Q043ConsumerSets.SystemF [] [D] peel (scheme peelE) := by
    exact .gen (.lam (.arr (Q043ConsumerSets.Proper.all (.arr (.var rfl) (.var rfl))) (.var rfl))
      (.app (.var rfl (.arr (Q043ConsumerSets.Proper.all
        (.arr (.var rfl) (.var rfl))) (.var rfl)))
        (.var rfl (Q043ConsumerSets.Proper.all (.arr (.var rfl) (.var rfl))))))
  apply Q043ConsumerSets.SystemF.lam
    (Q043ConsumerSets.Proper.all (.arr (.var rfl) (.var rfl)))
  exact .app (.app (rigidSystemF p e effect) push) pop

theorem capturedRigidOmega (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Q043ConsumerSets.SystemF [] [] (supplied (capturedClient p))
      (.arr D rigidTarget) :=
  suppliedRigidSystemF p e effect

theorem capturedRigidTypable (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Omega.Typable (supplied (capturedClient p)) := by
  refine ⟨[], [], .arr D rigidTarget, by simp, ?_⟩
  exact Q043ConsumerSets.embed (capturedRigidOmega p e effect)

theorem capturedOmega (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Omega.Typable (supplied (capturedClient p)) := by
  refine ⟨[], [], .arr D (.arr groundTarget groundTarget), by simp, ?_⟩
  exact Q043ConsumerSets.embed (suppliedSystemF p e effect)

private theorem emittedSimple {p : Program} {es : List Effect} {e : Effect}
    {g : List SimpleTy} {r : Nat → Nat}
    (effect : p.effect es = some e)
    (env : ∀ i x, es[i]? = some x → g[r i]? = some endo) :
    SimplyTyped g (p.emit r) endo := by
  induction p generalizing es e g r with
  | var i => exact .var (env _ _ effect)
  | ident => exact .lam (.var rfl)
  | comp f u ihf ihu =>
    obtain ⟨fe, ef, rest⟩ := Option.bind_eq_some_iff.mp effect
    obtain ⟨ue, eu, _⟩ := Option.bind_eq_some_iff.mp rest
    apply SimplyTyped.lam
    have ext (i : Nat) x (h : es[i]? = some x) :
        (o :: g)[(Nat.succ ∘ r) i]? = some endo := env _ _ h
    exact SimplyTyped.app (ihf ef ext)
      (SimplyTyped.app (ihu eu ext) (SimplyTyped.var rfl))
  | bind value body ihv ihb =>
    obtain ⟨v, ev, eb⟩ := Option.bind_eq_some_iff.mp effect
    apply SimplyTyped.app
    · apply SimplyTyped.lam
      apply ihb eb
      intro i x loc
      cases i with
      | zero => rfl
      | succ i => exact env _ _ loc
    · exact ihv ev env

theorem capturedSimple (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    SimplyTyped [] (capturedClient p) wordTy := by
  apply SimplyTyped.lam
  apply SimplyTyped.lam
  apply SimplyTyped.lam
  apply SimplyTyped.app
  · apply SimplyTyped.app
    · apply SimplyTyped.lam
      apply SimplyTyped.lam
      exact .var rfl
    · exact emittedSimple effect (by
        intro i x loc
        cases i with
        | zero => cases loc; rfl
        | succ i =>
          cases i with
          | zero => cases loc; rfl
          | succ i => simp at loc)
  · exact .var rfl

theorem capturedPositive (p : Program) (e : Effect)
    (effect : p.effect [peelE, pushE] = some e) :
    Positive.Typable (supplied (capturedClient p)) := by
  have source := Q055PushPeel.positive (capturedSimple p e effect)
  exact ⟨[], _, by simp, source⟩

def capturedPush : Term := capturedClient (.var 1)

theorem capturedPushBoth :
    Positive.Typable (supplied capturedPush) ∧
      Omega.Typable (supplied capturedPush) := by
  have effect : (Program.var 1).effect [peelE, pushE] = some pushE := by
    rfl
  exact ⟨capturedPositive (.var 1) pushE effect,
    capturedOmega (.var 1) pushE effect⟩

theorem capturedPushRigidBoth :
    Positive.Typable (supplied capturedPush) ∧
      Omega.Typable (supplied capturedPush) := by
  have effect : (Program.var 1).effect [peelE, pushE] = some pushE := by
    rfl
  exact ⟨capturedPositive (.var 1) pushE effect,
    capturedRigidTypable (.var 1) pushE effect⟩

def duplicated : Program := .bind (.var 1) (.comp (.var 0) (.var 0))
def capturedDuplicated : Term := capturedClient duplicated

theorem capturedDuplicatedBoth :
    Positive.Typable (supplied capturedDuplicated) ∧
      Omega.Typable (supplied capturedDuplicated) := by
  have effect : duplicated.effect [peelE, pushE] = some ⟨0, 2⟩ := by
    rfl
  exact ⟨capturedPositive duplicated ⟨0, 2⟩ effect,
    capturedOmega duplicated ⟨0, 2⟩ effect⟩

theorem capturedDuplicatedRigidBoth :
    Positive.Typable (supplied capturedDuplicated) ∧
      Omega.Typable (supplied capturedDuplicated) := by
  have effect : duplicated.effect [peelE, pushE] = some ⟨0, 2⟩ := by
    rfl
  exact ⟨capturedPositive duplicated ⟨0, 2⟩ effect,
    capturedRigidTypable duplicated ⟨0, 2⟩ effect⟩

end Problem5.Work.Q108UnaryReserve
