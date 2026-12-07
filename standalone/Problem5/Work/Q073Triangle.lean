import Problem5.Work.Q010
import Problem5.Work.Q071ProducerEdges
import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q073Triangle

open Q071ProducerEdges

variable {V : Type} {e : V → V → V → Prop} {prod use : V → Prop} {g : List V} {v : V}

/-- The existential witnesses may coincide. Selection is the least producer-output closure. -/
def Triangle (e : V → V → V → Prop) (prod use : V → Prop) : Prop :=
  ∃ a b c, Link e prod (Need e prod use) a b ∧
    Link e prod (Need e prod use) b c ∧ Link e prod (Need e prod use) a c

private theorem lookupLabel (ann : Annotations e prod use g (.var i) v)
    (atI : g[i]? = some w) : v = w := by
  cases ann with
  | var hit => exact Option.some.inj (hit.symm.trans atI)

/-- The tail is raw syntax in the scope of both binders. -/
def doubleCall (tail : Term) : Term :=
  .lam (.lam (.app (.var 1) (.app (.var 1) tail)))

/-- In the two applications, both function labels are the outer binder's label. -/
private theorem doubleCallShape (ann : Annotations e prod use g (doubleCall tail) v) :
    ∃ a b x y z, prod v ∧ e v a b ∧ prod b ∧
      use a ∧ e a x y ∧ e a y z := by
  cases ann with
  | lam pv ev inner =>
    cases inner with
    | lam pb _ body =>
      cases body with
      | app _ outerStep f innerCall =>
        cases innerCall with
        | app called innerStep f' _ =>
          have hf := lookupLabel f rfl
          have hf' := lookupLabel f' rfl
          rw [hf] at outerStep
          rw [hf'] at called innerStep
          exact ⟨_,_,_,_,_,pv,ev,pb,called,innerStep,outerStep⟩

/-- Two consecutive calls to each step binder force the three links for arbitrary tails. -/
theorem doubleCallTriangle (det : FunctionalOn e prod)
    (ann : Annotations e prod use g (.app (doubleCall m) (doubleCall n)) v) : Triangle e prod use := by
  cases ann with
  | app callLeft applied left right =>
    obtain ⟨a,b,x,y,z,pl,el,_,callA,first,second⟩ := doubleCallShape left
    obtain ⟨c,d,p,q,r,pr,er,pd,callC,third,fourth⟩ := doubleCallShape right
    obtain ⟨eqA,_⟩ := det pl el applied
    subst a
    obtain ⟨_,dy⟩ := det pr er first
    obtain ⟨cy,_⟩ := det pr er second
    have dc := dy.trans cy.symm
    rw [dc] at pd er
    obtain ⟨pq,_⟩ := det pd third fourth
    rw [← pq] at third
    have leftBad : ConflictAt e prod (Need e prod use) _ _ _ :=
      ⟨pl,.call callLeft,el,.call callA⟩
    have rightBad : ConflictAt e prod (Need e prod use) _ _ _ :=
      ⟨pr,.call callA,er,.call callC⟩
    have stepBad : ConflictAt e prod (Need e prod use) _ _ _ :=
      ⟨pd,.call callC,third,.result (.call callC) pd third⟩
    exact ⟨_,_,_,⟨_,_,_,_,leftBad,rightBad,.refl⟩,
      ⟨_,_,_,_,rightBad,stepBad,.refl⟩,
      ⟨_,_,_,_,leftBad,stepBad,.next pr (.call callA) er .refl⟩⟩

/-- Every pair of literal numerals with both indices at least two has this shape. -/
theorem numeralPairTriangle (i j : Nat) (hi : 2 ≤ i) (hj : 2 ≤ j) (det : FunctionalOn e prod)
    (ann : Annotations e prod use g (.app (Q010.numeral i) (Q010.numeral j)) v) :
    Triangle e prod use := by
  have shape (k : Nat) (hk : 2 ≤ k) :
      Q010.numeral k = doubleCall (Q010.iterTerm (.var 1) (.var 0) (k - 2)) := calc
    Q010.numeral k = Q010.numeral ((k - 2) + 2) := congrArg Q010.numeral (Nat.sub_add_cancel hk).symm
    _ = _ := rfl
  rw [shape i hi, shape j hj] at ann
  exact doubleCallTriangle det ann

/-- The original literal prefix is the case where both tails are the inner binder. -/
theorem twoTwoTriangle (det : FunctionalOn e prod)
    (ann : Annotations e prod use g (.app Term.two Term.two) v) : Triangle e prod use :=
  doubleCallTriangle (m := .var 0) (n := .var 0) det ann

/-- The published 22K control, on Q010's literal subject in any label context. -/
theorem twoTwoKTriangle (det : FunctionalOn e prod)
    (ann : Annotations e prod use g Term.twoTwoK v) : Triangle e prod use := by
  cases ann with
  | app _ _ pair _ => exact twoTwoTriangle det pair

open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)

private theorem twoSimple (a : SimpleTy) : SimplyTyped ctx Term.two
    (.arr (.arr a a) (.arr a a)) :=
  .lam (.lam (.app (.var rfl) (.app (.var rfl) (.var rfl))))

/-- A triangle can already be forced by an ordinarily simply typable subject. -/
theorem twoTwoSimple (a : SimpleTy) : SimplyTyped ctx (.app Term.two Term.two)
    (.arr (.arr a a) (.arr a a)) :=
  .app (twoSimple (.arr a a)) (twoSimple a)

end Problem5.Work.Q073Triangle
