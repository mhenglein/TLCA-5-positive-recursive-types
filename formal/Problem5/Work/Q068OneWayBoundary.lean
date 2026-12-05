import Problem5.Work.Q017CommonArrows
import Problem5.Work.Q039LinearExpansion
import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q068OneWayBoundary

open Omega Q013 Q001Basis Q043ConsumerSets
open Q027NormalTest (P)

/-- λa c.(λx.c x x (x a)) I. -/
def body : Term := .app (.app (.app (.var 1) (.var 0)) (.var 0)) (.app (.var 0) (.var 2))
def before : Term := .lam (.lam (.app (.lam body) Term.identity))
def after : Term := .lam (.lam (Q039LinearExpansion.contract body Term.identity))

theorem selectedStep : Beta before after := .lam (.lam .root)

abbrev bot := Ty.all .star (.var 0)
abbrev mismatch := Ty.arr bot P
abbrev collector := Ty.arr P (.arr mismatch (.arr P P))
abbrev requested := Ty.arr P (.arr collector P)

private theorem pp : Proper d P := .all (.arr (.var rfl) (.var rfl))
private theorem bp : Proper d bot := .all (.var rfl)
private theorem mp : Proper d mismatch := .arr bp pp
private theorem cp : Proper d collector := .arr pp (.arr mp (.arr pp pp))
private theorem idP : SystemF d g Term.identity P := .gen (.lam (.var rfl) (.var rfl (.var rfl)))

theorem afterStrict : SystemF [] [] after requested := by
  have other {d : List Kind} {g : List Ty} : SystemF d g Term.identity mismatch := .lam bp (.inst (.var rfl bp) pp)
  exact .lam pp (.lam cp (.app (.app (.app (.var rfl cp) idP) other)
    (.app (.lam pp (.var rfl pp)) (.var rfl pp))))

private abbrev endo := Ty.arr P P
private abbrev homogeneous := Ty.arr endo (.arr endo (.arr P P))

theorem beforeStrict : SystemF [] [] before (.arr P (.arr homogeneous P)) := by
  have ep : Proper [] endo := .arr pp pp
  have hp : Proper [] homogeneous := .arr ep (.arr ep (.arr pp pp))
  exact .lam pp (.lam hp (.app (.lam ep (.app (.app (.app (.var rfl hp) (.var rfl ep))
      (.var rfl ep)) (.app (.var rfl ep) (.var rfl pp)))) (.lam pp (.var rfl pp))))

theorem beforePositive :
    let o := Positive.Ty.var 0
    let a := Positive.Ty.arr o o
    Positive.HasType [] before (.arr o (.arr (.arr a (.arr a (.arr o o))) o)) := by
  dsimp only
  exact .lam rfl (.lam rfl (.app (a := .arr (.var 0) (.var 0)) (.lam rfl
    (.app (.app (.app (.var rfl rfl) (.var rfl rfl)) (.var rfl rfl))
      (.app (.var rfl rfl) (.var rfl rfl)))) (.lam rfl (.var rfl rfl))))

/-- The adapter ignores the third collector input, leaving the original #64 demand. -/
private def adapter : Term := .lam (.lam (.lam (.app (.app (.var 3) (.var 2)) (.var 1))))
private def wrapped : Term := .lam (.app (.app before Term.identity) adapter)

private theorem oldSteps : Steps wrapped Q017CommonArrows.Collector.expanded :=
  .next (.lam (.left .root)) (.next (.lam .root)
    (.next (.lam (.left (.lam (.left (.left .root)))))
      (.next (.lam (.left (.lam (.left .root))))
        (.next (.lam (.left (.lam .root))) .refl))))

/-- The shared supplier cannot replay this fixed collector input, at any output type. -/
theorem beforeRejects : ¬HasType d [] before (.arr P (.arr collector t)) := by
  intro h
  have kp : HasKind d P .star := kindOf pp
  have km : HasKind d mismatch .star := kindOf mp
  have ks : HasKind d Q017CommonArrows.Collector.signature .star := .arr kp (.arr km kp)
  have wrap : HasType d [] wrapped (.arr Q017CommonArrows.Collector.signature t) := by
    apply HasType.lam ks
    have lifted : HasType d [Q017CommonArrows.Collector.signature] before (.arr P (.arr collector t)) :=
      Q039LinearExpansion.weakenRen h Nat.succ (fun _ => rfl)
    apply HasType.app (HasType.app lifted (embed idP))
    exact .lam kp (.lam km (.lam kp (.app (.app (.var rfl ks) (.var rfl kp)) (.var rfl km))))
  have go {m n} (steps : Steps m n) : HasType d [] m (.arr Q017CommonArrows.Collector.signature t) →
      HasType d [] n (.arr Q017CommonArrows.Collector.signature t) := by
    induction steps with
    | refl => exact id
    | next s _ ih => exact fun ht => ih (Q015Reduction.subjectReduction ht (by simp [Q015Reduction.Good]) s)
  exact Q017CommonArrows.Collector.beforeFailure (go oldSteps wrap)

end Problem5.Work.Q068OneWayBoundary
