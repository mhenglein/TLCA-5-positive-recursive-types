import Problem5.Work.Q115SystemFCert
import Problem5.Work.Q025UniversalDomains

namespace Problem5.Work.Q120Strict
open Omega Q115SystemFCert
open Q025UniversalDomains (bottom)
open Q043ConsumerSets (SystemF embed)

/- The three callbacks implement ∀F. D(F) → D(D(F)).
   Inside the second generalization the context is X, F. -/
private def D (f : Ty) : Ty :=
  .all .star (.arr (.arr (f.rename Nat.succ) (.var 0)) bottom)

private def declaration := Ty.all .star (.arr (D (.var 0)) (D (D (.var 0))))
private def Y := Ty.arr (D (.var 1)) (.var 0)

private def keep : Certificate := .app (.inst (.var 1) Y) (.lam (.var 1) (.var 1))

/-- g (g (λz.y) y) -/
private def six : Certificate :=
  .app (.inst (.var 1) Y) (.app (.inst keep (.arr Y (.arr (.var 1) Y))) (.var 0))

/-- g (λz.y) (y g) -/
private def seven : Certificate :=
  .app (.inst keep (.arr (.var 0) bottom)) (.app (.var 0) (.var 1))

/-- g (λz.y g) y -/
private def nine : Certificate :=
  .app (.inst (.app (.inst (.var 1) (.var 0))
    (.lam (.var 1) (.app (.var 1) (.var 2)))) (.arr Y bottom)) (.var 0)

private def callback (b : Certificate) : Certificate :=
  .gen (.lam (D (.var 0)) (.gen (.lam Y b)))

private def twice (x a : Nat) : Certificate :=
  .app (.inst (.var x) (D bottom)) (.app (.inst (.var x) bottom) (.var a))

private def externalSeed (b : Certificate) : Certificate :=
  .lam (D bottom) (.app (.lam declaration (twice 0 1)) (callback b))

private def internalSeed (b : Certificate) : Certificate :=
  .app (.lam declaration (.lam (D bottom) (twice 1 0))) (callback b)

/- In rows 12 and 13 the supplied projection is polymorphic in
   the retained argument. The other inputs have fixed types. -/
private def F := Ty.arr bottom bottom
private def R := Ty.arr bottom F

private def twelve : Certificate :=
  let x := Ty.all .star (.arr (.var 0) (.arr F (.arr bottom (.var 0))))
  let seed := Certificate.app (.app (.inst (.var 0) F) (.var 1)) (.var 1)
  .lam bottom (.app (.app (.lam F (.lam x (.app (.inst (.var 0) R) seed)))
    (.lam bottom (.var 1))) (.gen (.lam (.var 0) (.lam F (.lam bottom (.var 2))))))

private def thirteen : Certificate :=
  let x := Ty.all .star (.arr (.var 0) (.arr F (.var 0)))
  let seed := Certificate.lam bottom (.app (.app (.inst (.var 1) F) (.var 2)) (.var 2))
  .lam bottom (.app (.app (.lam F (.lam x (.app (.inst (.var 0) R) seed)))
    (.lam bottom (.var 1))) (.gen (.lam (.var 0) (.lam F (.var 1)))))

private def proofs := [externalSeed six, externalSeed seven, externalSeed nine,
  twelve, thirteen, internalSeed six, internalSeed seven, internalSeed nine]

def subjects : List Term := proofs.map erase

private theorem accepted : proofs.all (fun c => (infer [] [] c).isSome) = true := by
  decide +kernel

theorem strict (h : m ∈ subjects) : ∃ t, SystemF [] [] m t := by
  obtain ⟨c,inside,rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp accepted c inside
  cases eq : infer [] [] c with
  | none => simp [eq] at ok
  | some t => exact ⟨t,inferSound eq⟩

theorem typable (h : m ∈ subjects) : Omega.Typable m := by
  obtain ⟨_,proof⟩ := strict h
  exact ⟨[],[],_,by simp,embed proof⟩

end Problem5.Work.Q120Strict
