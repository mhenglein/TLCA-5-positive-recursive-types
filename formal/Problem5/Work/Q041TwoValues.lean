import Problem5.Work.Q041SingleProducer
import Problem5.Work.Q042SingleConsumer
import Problem5.Work.Q044OneConflict

namespace Problem5.Work.Q041TwoValues

open Q038SourceSemantics

/-- The value of an abstraction, wherever the abstraction occurs in the program. -/
inductive Producer : {m : Term} → Site m → Prop where
  | here : Producer (m := .lam b) .result
  | body : Producer p → Producer (.body p)
  | fn : Producer p → Producer (.fn (u := u) p)
  | arg : Producer p → Producer (.arg (f := f) p)

/-- The value of the function child of an application, wherever that application occurs. -/
inductive Consumer : {m : Term} → Site m → Prop where
  | here : Consumer (m := .app f u) (.fn .result)
  | body : Consumer p → Consumer (.body p)
  | fn : Consumer p → Consumer (.fn (u := u) p)
  | arg : Consumer p → Consumer (.arg (f := f) p)

def DistinctAt {m : Term} (role : Site m → Prop) (v : Site m → Value) :=
  ∃ i j, role i ∧ role j ∧ v i ≠ v j

private theorem twoOfNoConstant {m : Term} {role : Site m → Prop} {v : Site m → Value}
    (nonconstant : ¬ ∃ r, ∀ i, role i → v i = r) : DistinctAt role v := by
  classical
  apply Classical.byContradiction
  intro none
  apply nonconstant
  by_cases h : ∃ i, role i
  · obtain ⟨j,hj⟩ := h
    exact ⟨v j, fun i hi => Classical.byContradiction (fun ne => none ⟨i,j,hi,hj,ne⟩)⟩
  · exact ⟨fun _ => False,fun i hi => False.elim (h ⟨i,hi⟩)⟩

private theorem producerUniform {m : Term} {v : Site m → Value} (raw : RawLaws g m v)
    (same : ∀ q, Producer q → v q = r) : Q041SingleProducer.UniformSites r m v := by
  induction m generalizing g with
  | var => trivial
  | lam b ih =>
    exact ⟨same _ Producer.here,ih raw.2 (fun q h => same _ (.body h))⟩
  | app f u hf hu =>
    exact ⟨hf raw.2.1 (fun q h => same _ (.fn h)), hu raw.2.2 (fun q h => same _ (.arg h))⟩

private theorem consumerUniform {m : Term} {v : Site m → Value}
    (same : ∀ q, Consumer q → v q = r) : Q042SingleConsumer.Only r m v := by
  induction m with
  | var => trivial
  | lam b ih => exact ih (fun q h => same _ (.body h))
  | app f u hf hu =>
    exact ⟨same _ Consumer.here, hf (fun q h => same _ (.fn h)), hu (fun q h => same _ (.arg h))⟩

private abbrev bot := Q042SingleConsumer.spine 0

/-- All binders can share one declaration. Only a literal lambda needs the arrow B → B. -/
def simpleResult : Term → Omega.Ty
  | .lam _ => .arr bot bot
  | _ => bot

private theorem properResult (m : Term) : Q043ConsumerSets.Proper d (simpleResult m) := by
  cases m with
  | var | app => exact Q043ConsumerSets.pureSpine 0
  | lam => exact .arr (Q043ConsumerSets.pureSpine 0) (Q043ConsumerSets.pureSpine 0)

private theorem nonLamResult (h : ∀ b, m ≠ .lam b) : simpleResult m = bot := by
  cases m with
  | var | app => rfl
  | lam b => exact False.elim (h b rfl)

theorem goodSystemF (good : Q041SingleProducer.Good m) (sc : Q001Basis.InScope n m) :
    Q043ConsumerSets.SystemF [] (List.replicate n bot) m (simpleResult m) := by
  induction m generalizing n with
  | var i =>
    have lt : i < n := sc
    exact .var (by simp [lt, simpleResult]) (Q043ConsumerSets.pureSpine 0)
  | lam b ih =>
    apply Q043ConsumerSets.SystemF.lam (Q043ConsumerSets.pureSpine 0)
    simpa [List.replicate_succ,nonLamResult good.1] using ih good.2 sc
  | app f u hf hu =>
    have fn := hf good.1 sc.1
    have arg := hu good.2.1 sc.2
    by_cases fl : ∃ b, f = .lam b
    · obtain ⟨b,rfl⟩ := fl
      have eq := nonLamResult (fun c => good.2.2 b c rfl)
      rw [eq] at arg
      exact .app fn arg
    · have eq := nonLamResult (fun b h => fl ⟨b,h⟩)
      rw [eq] at fn
      exact .app (.inst fn (.arr (properResult u) (Q043ConsumerSets.pureSpine 0))) arg

private theorem closedGoodIsLambda (m : Term) (good : Q041SingleProducer.Good m)
    (sc : Q001Basis.InScope 0 m) : ∃ b, m = .lam b := by
  induction m with
  | var i => change i < 0 at sc; omega
  | lam b => exact ⟨b,rfl⟩
  | app f u hf hu =>
    obtain ⟨b,fb⟩ := hf good.1 sc.1
    obtain ⟨c,uc⟩ := hu good.2.1 sc.2
    exact False.elim (good.2.2 b c fb uc)

/-- A closed one-producer subject is a literal lambda, with the fixed System F type B → B. -/
theorem singleProducerFixedType {m : Term} {v : Site m → Value}
    (sc : Q001Basis.InScope 0 m) (raw : RawLaws [] m v) (same : ∀ q, Producer q → v q = r) :
    (∃ b, m = .lam b) ∧ Q043ConsumerSets.SystemF [] [] m (.arr bot bot) := by
  have good := Q041SingleProducer.oneProducerGood sc
    (Q041SingleProducer.oneProducerOfRaw raw (producerUniform raw same))
  obtain ⟨b,rfl⟩ := closedGoodIsLambda m good sc
  exact ⟨⟨b,rfl⟩, goodSystemF good sc⟩

/-- Every closed application forces two different producer values in every source assignment. -/
theorem closedApplicationProducers {v : Site (.app f u) → Value}
    (sc : Q001Basis.InScope 0 (.app f u)) (raw : RawLaws [] (.app f u) v) :
    DistinctAt Producer v := by
  apply twoOfNoConstant
  rintro ⟨r,hr⟩
  obtain ⟨⟨b,impossible⟩,_⟩ := singleProducerFixedType sc raw hr
  cases impossible


/-- Both pairs exist in the same assignment. Equalities across the two roles are allowed. -/
theorem twoAtEachRole {m : Term} {v : Site m → Value} (sc : Q001Basis.InScope 0 m)
    (raw : RawLaws [] m v) (no : ¬Omega.Typable m) : DistinctAt Producer v ∧ DistinctAt Consumer v := by
  constructor
  · apply twoOfNoConstant
    rintro ⟨r,hr⟩
    exact no (Q041SingleProducer.oneProducerFomega sc
      (Q041SingleProducer.oneProducerOfRaw raw (producerUniform raw hr)))
  · apply twoOfNoConstant
    rintro ⟨r,hr⟩
    exact no (Q042SingleConsumer.singleConsumerSites raw (consumerUniform hr))

/-- A separator has a closed representative with a nonempty set of source assignments;
    every assignment has at least two different lambda values and two different call values. -/
theorem separationIff : Target.Separation ↔
    ∃ m t, Positive.HasType [] m t ∧ ¬Omega.Typable m ∧ Q044OneConflict.ExactlyOne m ∧
      (∃ v, RawLaws [] m v) ∧
      (∀ v, RawLaws [] m v → DistinctAt Producer v ∧ DistinctAt Consumer v) := by
  constructor
  · intro sep
    obtain ⟨b,_,t,_,_,_,hp,no,one⟩ := Q044OneConflict.fixedOneConflict.mp sep
    obtain ⟨v,_,raw⟩ := rawAssignment (sourceEquations hp (fun _ _ => False))
    exact ⟨_,t,hp,no,one,⟨v,raw⟩,fun _ h => twoAtEachRole (Q001Basis.scopeOfPositive hp) h no⟩
  · rintro ⟨m,t,hp,no,_⟩
    exact ⟨m,⟨[],t,by simp,hp⟩,no⟩

end Problem5.Work.Q041TwoValues
