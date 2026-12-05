import Problem5.Work.Q004
import Problem5.Positive

namespace Problem5.Work.Q069QuotientIsolation

/-! The quotient used by `research/work/Q004/signed_graph.py` starts with
    equations between vertices and closes under arrow decomposition.  This
    file isolates a small invariant of that closure. -/

abbrev Shape (V : Type) := V → Option (V × V)
abbrev Equation (V : Type) := V → V → Prop

def Protected {V : Type} (q w x : V) : Prop := x = q ∨ x = w

structure Isolated {V : Type} (shape : Shape V) (equation : Equation V) (q w : V) : Prop where
  equation_preserves : ∀ x y, equation x y →
    (Protected q w x ↔ Protected q w y)
  no_arrow_child : ∀ x a b, shape x = some (a,b) →
    ¬Protected q w a ∧ ¬Protected q w b

/-! `Closure` is the least symmetric, transitive relation containing the raw
    equations and closed under both projections of equal arrow witnesses. -/
inductive Closure {V : Type} (shape : Shape V) (equation : Equation V) : V → V → Prop where
  | refl : Closure shape equation x x
  | base : equation x y → Closure shape equation x y
  | symm : Closure shape equation x y → Closure shape equation y x
  | trans : Closure shape equation x y → Closure shape equation y z →
      Closure shape equation x z
  | dom : Closure shape equation x y → shape x = some (a,b) →
      shape y = some (c,d) → Closure shape equation a c
  | cod : Closure shape equation x y → shape x = some (a,b) →
      shape y = some (c,d) → Closure shape equation b d

theorem closure_preserves
    {V : Type} {shape : Shape V} {equation : Equation V} {q w x y : V}
    (isolated : Isolated shape equation q w)
    (h : Closure shape equation x y) :
    Protected q w x ↔ Protected q w y := by
  induction h with
  | refl => exact Iff.rfl
  | base hEq =>
      have pp := Isolated.equation_preserves isolated
      exact pp _ _ hEq
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | dom _ left right _ =>
      constructor
      · intro hx
        exact (isolated.no_arrow_child _ _ _ left).1 hx |>.elim
      · intro hy
        exact (isolated.no_arrow_child _ _ _ right).1 hy |>.elim
  | cod _ left right _ =>
      constructor
      · intro hx
        exact (isolated.no_arrow_child _ _ _ left).2 hx |>.elim
      · intro hy
        exact (isolated.no_arrow_child _ _ _ right).2 hy |>.elim

theorem closure_endpoint
    {V : Type} {shape : Shape V} {equation : Equation V} {q w x : V}
    (isolated : Isolated shape equation q w)
    (h : Closure shape equation q x) :
    Protected q w x :=
  (closure_preserves isolated h).mp (Or.inl rfl)

theorem no_incoming_arrow_child
    {V : Type} {shape : Shape V} {equation : Equation V} {q w s child other : V}
    (isolated : Isolated shape equation q w)
    (left : shape s = some (child, other))
    (h : Closure shape equation child q) : False := by
  have hc : Protected q w child :=
    (closure_preserves isolated (.symm h)).mp (Or.inl rfl)
  exact (isolated.no_arrow_child _ _ _ left).1 hc

theorem no_incoming_arrow_codomain
    {V : Type} {shape : Shape V} {equation : Equation V} {q w s child other : V}
    (isolated : Isolated shape equation q w)
    (right : shape s = some (other, child))
    (h : Closure shape equation child q) : False := by
  have hc : Protected q w child :=
    (closure_preserves isolated (.symm h)).mp (Or.inl rfl)
  exact (isolated.no_arrow_child _ _ _ right).2 hc

/-! A concrete two-redex graph.  It is the raw graph of
    `λf.(λx.x)((λy.y)f)` (the names record the role of each fresh node). -/
inductive TwoVertex where
  | outerBinder | firstBinder | firstLambda | secondBinder | secondLambda
  | innerResult | secondArrow | outerResult | firstArrow | outerLambda
  deriving DecidableEq, Repr

open TwoVertex

def twoShape : Shape TwoVertex
  | firstLambda => some (firstBinder, firstBinder)
  | secondLambda => some (secondBinder, secondBinder)
  | secondArrow => some (outerBinder, innerResult)
  | firstArrow => some (innerResult, outerResult)
  | outerLambda => some (outerBinder, outerResult)
  | _ => none

def twoEquation : Equation TwoVertex
  | secondLambda, secondArrow => True
  | firstLambda, firstArrow => True
  | _, _ => False

private theorem twoEquationFirst (x y : TwoVertex) (h : twoEquation x y) :
    @Protected TwoVertex firstLambda firstArrow x ↔
      @Protected TwoVertex firstLambda firstArrow y := by
  cases x <;> cases y <;> simp [twoEquation, Protected] at h ⊢

private theorem twoEquationSecond (x y : TwoVertex) (h : twoEquation x y) :
    @Protected TwoVertex secondLambda secondArrow x ↔
      @Protected TwoVertex secondLambda secondArrow y := by
  cases x <;> cases y <;> simp [twoEquation, Protected] at h ⊢

private theorem twoNoFirstChild (x a b : TwoVertex)
    (h : twoShape x = some (a,b)) :
    ¬Protected firstLambda firstArrow a ∧
      ¬Protected firstLambda firstArrow b := by
  cases x <;> simp [twoShape] at h
  all_goals rcases h with ⟨rfl, rfl⟩ <;> simp [Protected]

private theorem twoNoSecondChild (x a b : TwoVertex)
    (h : twoShape x = some (a,b)) :
    ¬Protected secondLambda secondArrow a ∧
      ¬Protected secondLambda secondArrow b := by
  cases x <;> simp [twoShape] at h
  all_goals rcases h with ⟨rfl, rfl⟩ <;> simp [Protected]

theorem firstIsolated : Isolated twoShape twoEquation firstLambda firstArrow where
  equation_preserves := fun x y h => twoEquationFirst x y h
  no_arrow_child := fun x a b h => twoNoFirstChild x a b h

theorem secondIsolated : Isolated twoShape twoEquation secondLambda secondArrow where
  equation_preserves := fun x y h => twoEquationSecond x y h
  no_arrow_child := fun x a b h => twoNoSecondChild x a b h

theorem firstConflictIsIsolated :
    ¬∃ s child other, twoShape s = some (child, other) ∧
      Closure twoShape twoEquation child firstLambda := by
  rintro ⟨s, child, other, edge, link⟩
  exact no_incoming_arrow_child firstIsolated edge link

theorem secondConflictIsIsolated :
    ¬∃ s child other, twoShape s = some (child, other) ∧
      Closure twoShape twoEquation child secondLambda := by
  rintro ⟨s, child, other, edge, link⟩
  exact no_incoming_arrow_child secondIsolated edge link

/-! The concrete subject has two distinct literal redexes whose lambda heads
    are immediate functions: `λf.(λx.x)((λy.y)f)`. -/
def twoConflict : Term :=
  .lam (.app (.lam (.var 0)) (.app (.lam (.var 0)) (.var 0)))

theorem twoConflictPositive : Problem5.Positive.Typable twoConflict := by
  refine ⟨[], .arr (.var 0) (.var 0), by simp, ?_⟩
  apply Problem5.Positive.HasType.lam (a := .var 0) (b := .var 0) rfl
  apply Problem5.Positive.HasType.app (a := .var 0) (b := .var 0)
  · exact .lam rfl (.var rfl rfl)
  · apply Problem5.Positive.HasType.app (a := .var 0) (b := .var 0)
    · exact .lam rfl (.var rfl rfl)
    · exact .var rfl rfl

def twoCertificate : Q004.Certificate :=
  .lam .bot
    (.app .bot
      (.lam .bot (.var 0 .bot))
      (.app .bot
        (.lam .bot (.var 0 .bot))
        (.var 0 .bot)))

theorem twoConflictSystemFTypable : Omega.Typable twoConflict := by
  apply Q004.closedCertificate (c := twoCertificate) (m := twoConflict)
  · rfl
  · decide

end Problem5.Work.Q069QuotientIsolation
