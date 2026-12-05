import Problem5.Work.Q050CycleConsumer

namespace Problem5.Work.Q050ClosedObserver

open Q050SharedObserver (B supplier)

-- λa b c w.w a b c
def triple : Term := .lam (.lam (.lam (.lam (.app (.app (.app (.var 0) (.var 3)) (.var 2)) (.var 1)))))
-- λp x.Hₙ p x I triple
def head (n : Nat) : Term := .lam (.lam
  (.app (.app (.app (.app (Q050SharedObserver.head n) (.var 1)) (.var 0)) Term.identity) triple))

section Source
open Positive Q038SourceSemantics
private abbrev R := Q049KCycle.stream
private abbrev O := Ty.var 0
private abbrev endo := Ty.arr R R
private abbrev args := Ty.arr R (.arr R (.arr R O))
private abbrev result := Ty.arr args O
private abbrev collect := Ty.arr R (.arr R (.arr R result))

theorem forcesSource (h : Equations g (head n) (arrow p res)) : ∃ x, p = arrow x x := by
  obtain ⟨p',o,op,x,b,_,body⟩ := h
  obtain ⟨_,withI,_⟩ := body
  obtain ⟨_,withX,_⟩ := withI
  obtain ⟨_,withP,_⟩ := withX
  obtain ⟨p'',inner,read⟩ := withP
  obtain ⟨v,_,same,_⟩ := Q050SharedObserver.headForces inner
  have e : p' = p'' := Option.some.inj read
  exact ⟨v,(arrowInj op).1.trans (e.trans same)⟩

/-- All assignments force the cycle at the two binders of the literal K argument. -/
theorem atLiteralK {v : Site (.app (head n) Term.kestrel) → Value}
    (laws : RawLaws g (.app (head n) Term.kestrel) v) :
    let x := v (.arg .binder)
    let z := v (.arg (.body .binder))
    v (.arg .result) = arrow x x ∧ x = arrow z x := by
  obtain ⟨call, fn, arg⟩ := laws
  have headLaws : RawLaws g (head n) (fun q => v (.fn q)) := fn
  obtain ⟨a, same⟩ := forcesSource (call ▸ Q050SharedObserver.equationsAt headLaws)
  obtain ⟨outer, inner, read⟩ := arg
  obtain ⟨input, output⟩ := arrowInj (same.symm.trans outer)
  subst a
  exact ⟨same, (output.trans inner).trans (congrArg (arrow _) (Option.some.inj read).symm)⟩

theorem notSimplyTyped (n : Nat) :
    ¬ Q031FixedObserver.SimplyTyped g (.app (head n) Term.kestrel) t :=
  Q050SharedObserver.notSimpleWithK (fun h => forcesSource h)

private theorem innerPositive (n : Nat) :
    HasType g (Q050SharedObserver.head n) (.arr endo (.arr R (.arr endo (.arr collect result)))) := by
  let ctx := collect :: endo :: R :: endo :: g
  have p : HasType ctx (.var 3) endo := .var rfl rfl
  have x : HasType ctx (.var 2) R := .var rfl rfl
  have h : HasType ctx (.var 1) endo := .var rfl rfl
  have j : HasType ctx (.var 0) collect := .var rfl rfl
  have iter (i : Nat) : HasType ctx (Q010.iterTerm (.var 3) (.var 2) i) R := by
    induction i with
    | zero => exact x
    | succ i ih => exact .app p ih
  exact .lam rfl (.lam rfl (.lam rfl (.lam rfl
    (.app (.app (.app j (.app h x)) (.app h (.app p x))) (.app h (iter n))))))

private theorem triplePositive : HasType g triple collect :=
  .lam rfl (.lam rfl (.lam rfl (.lam rfl
    (.app (.app (.app (.var rfl rfl) (.var rfl rfl)) (.var rfl rfl)) (.var rfl rfl)))))

theorem positiveHead (n : Nat) : HasType [] (head n) (.arr endo (.arr R result)) :=
  .lam rfl (.lam rfl (.app (.app (.app (.app (innerPositive n) (.var rfl rfl)) (.var rfl rfl))
    (.lam rfl (.var rfl rfl))) triplePositive))

theorem positive (n : Nat) : HasType [] (.app (head n) Term.kestrel) (.arr R result) :=
  .app (positiveHead n) Q049KCycle.positiveEndomorphism

end Source

section Target
open Omega Q043ConsumerSets
private abbrev ident := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev T := Q050SharedObserver.tower
private abbrev fields (n : Nat) (t : Ty) := Ty.arr (T 0) (.arr (T 1) (.arr (T n) t))
private abbrev targetResult (n : Nat) := Ty.arr (fields n B) B
private abbrev targetCollector (n : Nat) := fields n (targetResult n)

private theorem kt (n : Nat) : Proper d (T n) := by
  induction n with
  | zero => exact Q043ConsumerSets.pureSpine 0
  | succ n ih => exact .arr (pureSpine 0) ih

private theorem kfields (n : Nat) (p : Proper d t) : Proper d (fields n t) :=
  .arr (kt 0) (.arr (kt 1) (.arr (kt n) p))

private theorem kres (n : Nat) : Proper d (targetResult n) := .arr (kfields n (kt 0)) (kt 0)
private theorem kid : Proper d ident := .all (.arr (.var rfl) (.var rfl))
private theorem ks : Proper d supplier := .all (.arr (.var rfl) (.arr (pureSpine 0) (.var rfl)))

private theorem innerTarget (n : Nat) :
    SystemF d g (Q050SharedObserver.head n) (.arr supplier (.arr B (.arr ident (.arr (targetCollector n) (targetResult n))))) := by
  let ctx := targetCollector n :: ident :: B :: supplier :: g
  have p : SystemF d ctx (.var 3) supplier := .var rfl ks
  have x : SystemF d ctx (.var 2) B := .var rfl (kt 0)
  have h : SystemF d ctx (.var 1) ident := .var rfl kid
  have j : SystemF d ctx (.var 0) (targetCollector n) := .var rfl (kfields n (kres n))
  have observed (i : Nat) : SystemF d ctx (.app (.var 1) (Q010.iterTerm (.var 3) (.var 2) i)) (T i) :=
    .app (.inst h (kt i)) (Q050SharedObserver.iterTarget p x i)
  exact .lam ks (.lam (kt 0) (.lam kid (.lam (kfields n (kres n))
    (.app (.app (.app j (observed 0)) (observed 1)) (observed n)))))

private theorem tripleTarget (n : Nat) : SystemF d g triple (targetCollector n) :=
  .lam (kt 0) (.lam (kt 1) (.lam (kt n) (.lam (kfields n (kt 0))
    (.app (.app (.app (.var rfl (kfields n (kt 0))) (.var rfl (kt 0))) (.var rfl (kt 1))) (.var rfl (kt n))))))

theorem targetHead (n : Nat) : SystemF [] [] (head n) (.arr supplier (.arr B (targetResult n))) :=
  .lam ks (.lam (kt 0) (.app (.app (.app (.app (innerTarget n) (.var rfl ks)) (.var rfl (kt 0)))
    (.gen (.lam (.var rfl) (.var rfl (.var rfl))))) (tripleTarget n)))

theorem target (n : Nat) : SystemF [] [] (.app (head n) Term.kestrel) (.arr B (targetResult n)) :=
  .app (targetHead n) Q050SharedObserver.kestrelTarget

theorem noForcedCycle (n : Nat) : ¬ Q050CycleConsumer.ForcesCycle (head n) :=
  fun all => Q050CycleConsumer.rejectsK (all _ _ (embed (targetHead n))) (embed Q050SharedObserver.kestrelTarget)

end Target
end Problem5.Work.Q050ClosedObserver
