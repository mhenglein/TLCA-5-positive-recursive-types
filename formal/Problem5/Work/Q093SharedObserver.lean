import Problem5.Work.Q018SharedInterface

namespace Problem5.Work.Q093SharedObserver

open Omega
open Q010 (numeral)
open Q055PushPeel (D)
open Q018SharedInterface (observer)
open Q089Numeral (observerScheme oneObserver observerOut atCount numeralCommon)

/-- The fixed declaration of O has an arrow instance accepting n, for every n. -/
theorem everyInstance :
    ∃ o, HasType [] [] observer o ∧ ∀ n, ∃ a b,
      HasType [] [o] (.var 0) (.arr a b) ∧ HasType [] [] (numeral n) a := by
  have proper := Q012.resultKind oneObserver
  exact ⟨observerScheme,oneObserver,fun n => ⟨_,_,atCount (.var rfl proper) n,numeralCommon n⟩⟩

/-- In the resulting collector body the nearest variable is the one bound observer.
    Each new application retains its actual observation as one argument of the collector. -/
def collect (head : Term) : List Nat → Term
  | [] => head
  | n :: ns => collect (.app head (.app (.var 0) (numeral n))) ns

/-- λk.(λo.k (o n₁) … (o nₖ)) O. -/
def subject (ns : List Nat) := Term.lam (.app (.lam (collect (.var 1) ns)) observer)

private def handler : List Nat → Ty
  | [] => D
  | n::ns => .arr (observerOut n) (handler ns)

private theorem handlerKind (ns : List Nat) : HasKind [] (handler ns) .star := by
  induction ns with
  | nil => exact .all (.arr (.var rfl) (.var rfl))
  | cons n ns ih =>
    have h := Q012.resultKind (atCount oneObserver n)
    cases h with | arr _ out => exact .arr out ih

private theorem retain (ns : List Nat) (o : HasType [] g (.var 0) observerScheme)
    (h : HasType [] g head (handler ns)) : HasType [] g (collect head ns) D := by
  induction ns generalizing head with
  | nil => exact h
  | cons n ns ih => exact ih (.app h (.app (atCount o n) (numeralCommon n)))

/-- One actual let-bound O serves every requested finite list, including repetitions.
    Its declaration stays fixed across lists. -/
theorem target (ns : List Nat) : HasType [] [] (subject ns) (.arr (handler ns) D) := by
  have proper := Q012.resultKind oneObserver
  apply HasType.lam (handlerKind ns)
  apply HasType.app (a := observerScheme)
  · exact .lam proper (retain ns (.var rfl proper) (.var rfl (handlerKind ns)))
  · exact Q089Numeral.oneObserverIn

private abbrev e := Positive.Ty.arr Q012.stream Q012.stream
private abbrev input := Positive.Ty.arr e e
private abbrev out := Positive.Ty.arr Q012.atom e

private def sourceHandler : List Nat → Positive.Ty
  | [] => Q012.atom
  | _ :: ns => .arr out (sourceHandler ns)

/-- At the source all calls use the one ordinary arrow from the recursive input to the output. -/
theorem positive (ns : List Nat) :
    Positive.HasType [] (subject ns) (.arr (sourceHandler ns) Q012.atom) := by
  have valid (xs : List Nat) : Positive.valid (sourceHandler xs) = true := by
    induction xs with
    | nil => rfl
    | cons n xs ih => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih⟩
  have run {g head} (xs : List Nat) (o : Positive.HasType g (.var 0) (.arr input out))
      (k : Positive.HasType g head (sourceHandler xs)) : Positive.HasType g (collect head xs) Q012.atom := by
    induction xs generalizing head with
    | nil => exact k
    | cons n ns ih => exact ih (.app k (.app o (Q018SharedInterface.numeralAt Q012.stream rfl n)))
  exact .lam (valid ns) (.app (.lam rfl (run ns (.var rfl rfl) (.var rfl (valid ns))))
    (.lam rfl (Q089Rechoose.useSourceIn (.var rfl rfl))))

end Problem5.Work.Q093SharedObserver
