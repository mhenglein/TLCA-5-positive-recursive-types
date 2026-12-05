import Problem5.Work.Q057SimpleStream

namespace Problem5.Work.Q063IteratedSupplier

open Omega Q014Translation Q057SimpleStream
open Q043ConsumerSets (Proper SystemF kindOf embed)
open Q010 (numeral iterTy liftAt)

/-- The same declaration at every use of the stream endomorphism. -/
def scheme (d : SimpleTy) (r : Nat) : Ty :=
  .all .star (.arr (.var 0) (prefixTy (element d) r (.var 0)))

private theorem prefixProper (d : SimpleTy) (r : Nat) (p : Proper k t) :
    Proper k (prefixTy (element d) r t) := by
  induction r with
  | zero => exact p
  | succ _ ih => exact .arr (elementProper d) ih

private theorem schemeProper (d : SimpleTy) (r : Nat) : Proper k (scheme d r) :=
  .all (.arr (.var rfl) (prefixProper d r (.var rfl)))

private theorem prefixSub (d : SimpleTy) (r : Nat) (t : Ty) (s : Nat → Ty) :
    (prefixTy (element d) r t).subst s = prefixTy (element d) r (t.subst s) := by
  induction r with
  | zero => rfl
  | succ _ ih => simp [prefixTy,Ty.subst,elementSub,ih]

theorem schemeAction (d : SimpleTy) (r : Nat) : TowerAction d (scheme d r) := by
  intro g m h j
  have add : prefixTy (element d) r (tower d j) = tower d (j+r) := by
    clear h
    induction r with
    | zero => rfl
    | succ _ ih => simp [prefixTy,tower,ih]
  refine ⟨j+r,by omega,?_⟩
  have use := SystemF.inst (b := .arr (.var 0) (prefixTy (element d) r (.var 0))) h (towerProper d j)
  simpa only [instantiate,Ty.subst,prefixSub,add] using use

/-- H alone needs only ordinary type quantification, for every offset r. -/
theorem operator (d : SimpleTy) (r : Nat) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (.arr (.arr (streamCode d) (streamCode d)) a)) :
    ∃ t, Proper [] t ∧ SystemF [] [] h (.arr (scheme d r) t) :=
  normalClientAt d hn hp (schemeProper d r) (schemeAction d r)

def supplier (m n : Nat) := Term.app (.app (numeral m) (numeral n)) Term.kestrel

private def push (d : SimpleTy) := Ty.abs .star (.arr (element d) (.var 0))

private theorem elementRen (d : SimpleTy) (r : Nat → Nat) : (element d).rename r = element d := by
  induction d with
  | atom => rfl
  | arr _ _ ih jh => simp [element,Ty.rename,ih,jh]

private theorem evaluate (d : SimpleTy) (r : Nat) : Conv (liftAt (push d) r) (scheme d r) := by
  apply Conv.all
  apply Conv.arr .refl
  induction r with
  | zero => exact .refl
  | succ r ih =>
    apply (Conv.app .refl ih).trans
    simpa [push,Ty.rename,upRen,elementRen,instantiate,Ty.subst,elementSub,prefixTy] using
      (Conv.beta (k := .star) (b := .arr (element d) (.var 0)) (a := prefixTy (element d) r (.var 0)))

/-- Specialize Q010 at X ↦ E(D) → X before feeding the literal K. -/
theorem supplierAt (d : SimpleTy) (m n : Nat) :
    HasType [] [] (supplier m n) (scheme d (n^m)) := by
  have combined := HasType.app (Q010.numeralAtConstructors m n) (Q010.numeralStep n)
  have kp : HasKind [] (push d) Q010.unary := .abs (.arr (kindOf (elementProper d)) (.var rfl))
  have use := HasType.inst (b := .arr (liftAt (.var 0) 1) (liftAt (.var 0) (n^m))) combined kp
  have op : HasType [] [] (.app (numeral m) (numeral n)) (.arr (liftAt (push d) 1) (liftAt (push d) (n^m))) := by
    simpa [instantiate,liftAt,Ty.subst,Ty.rename,liftSub,upRen] using use
  have atSchemes := HasType.conv op (.arr (evaluate d 1) (evaluate d (n^m)))
    (.arr (kindOf (schemeProper d 1)) (kindOf (schemeProper d (n^m))))
  exact .app atSchemes (embed (kSelector d))

private abbrev endo (t : StreamTy) := StreamTy.arr t t

private theorem sourceNumeral (d : SimpleTy) (n : Nat) (t : StreamTy) :
    Source d [] (numeral n) (endo (endo t)) := by
  apply Source.lam
  apply Source.lam
  show Source d [t,endo t] (Q010.iterTerm (.var 1) (.var 0) n) t
  induction n with
  | zero => exact .var rfl
  | succ _ ih => exact .app (.var rfl) ih

theorem sourceSupplier (d : SimpleTy) (m n : Nat) : Source d [] (supplier m n) (endo .stream) :=
  .app (.app (sourceNumeral d m (endo .stream)) (sourceNumeral d n .stream))
    (.lam (.fold (.lam (.var rfl))))

/-- Same raw application in both systems, with the common target input exposed. -/
theorem normalApplication (d : SimpleTy) (m n : Nat) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (.arr (.arr (streamCode d) (streamCode d)) a)) :
    Positive.HasType [] (.app h (supplier m n)) a ∧
    ∃ t, Proper [] t ∧ SystemF [] [] h (.arr (scheme d (n^m)) t) ∧
      HasType [] [] (.app h (supplier m n)) t := by
  obtain ⟨t,p,op⟩ := operator d (n^m) hn hp
  exact ⟨.app hp (sourcePositive (sourceSupplier d m n)),t,p,op,.app (embed op) (supplierAt d m n)⟩

namespace Control

/-- The identity client retains the exact four-argument output. -/
theorem identityTwoTwo (d : SimpleTy) :
    HasType [] [] (.app Term.identity Term.twoTwoK) (scheme d 4) := by
  have p := kindOf (schemeProper (k := []) d 4)
  exact .app (.lam p (.var rfl p)) (supplierAt d 2 2)

/-- λk x z.(k x) z must observe the stream returned by its parameter. -/
def observes : Term := .lam (.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0))))

theorem observesTwoTwo (d : SimpleTy) :
    Positive.Typable (.app observes Term.twoTwoK) ∧ Omega.Typable (.app observes Term.twoTwoK) := by
  have src : Source d [] observes (.arr (endo .stream) (.arr .stream (.arr d.embed .stream))) :=
    .lam (.lam (.lam (.app (.unfold (.app (.var rfl) (.var rfl))) (.var rfl))))
  obtain ⟨pos,t,_,_,omegaTy⟩ := normalApplication d 2 2 (h := observes)
    (by simp [observes,Q029NormalSpine.Normal]) (sourcePositive src)
  exact ⟨⟨[],_,by simp,pos⟩,⟨[],[],t,by simp,omegaTy⟩⟩

/-- Q057's D=(o→o)→o client uses both source casts and applies the element. -/
theorem higherTwoTwo : Omega.Typable (.app Q057SimpleStream.Control.client Term.twoTwoK) := by
  obtain ⟨_,t,_,_,body⟩ := normalApplication Q057SimpleStream.Control.higher 2 2
    (h := Q057SimpleStream.Control.client) (by repeat' first | constructor | intro b e; cases e | trivial)
    (sourcePositive Q057SimpleStream.Control.highSource)
  exact ⟨[],[],t,by simp,body⟩

end Control
end Problem5.Work.Q063IteratedSupplier
