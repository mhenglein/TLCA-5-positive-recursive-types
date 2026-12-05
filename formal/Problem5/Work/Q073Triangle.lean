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

/-- In the two applications, both function labels are the outer binder's label. -/
private theorem twoShape (ann : Annotations e prod use g Term.two v) :
    ∃ a b x y z, prod v ∧ e v a b ∧ prod b ∧ e b x z ∧
      use a ∧ e a x y ∧ e a y z := by
  cases ann with
  | lam pv ev inner =>
    cases inner with
    | lam pb eb body =>
      cases body with
      | app _ outerStep f innerCall =>
        cases innerCall with
        | app called innerStep f' seed =>
          have hf := lookupLabel f rfl
          have hf' := lookupLabel f' rfl
          have hx := lookupLabel seed rfl
          rw [hf] at outerStep
          rw [hf'] at called innerStep
          rw [hx] at innerStep
          exact ⟨_,_,_,_,_,pv,ev,pb,eb,called,innerStep,outerStep⟩

/-- The prefix alone forces all three links, even in an ambient context. -/
theorem twoTwoTriangle (det : FunctionalOn e prod)
    (ann : Annotations e prod use g (.app Term.two Term.two) v) : Triangle e prod use := by
  cases ann with
  | app callLeft applied left right =>
    obtain ⟨a,b,x,y,z,pl,el,_,_,callA,first,second⟩ := twoShape left
    obtain ⟨c,d,p,q,r,pr,er,pd,_,callC,third,fourth⟩ := twoShape right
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
