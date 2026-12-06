import Problem5.Work.Q109UnequalGaps
import Problem5.Work.Q006NormalAssignment
import Problem5.Work.Q007
import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q109Witness

open Q109UnequalGaps (sharingBody capturedBody gapBody held)
open Q055PushPeel (atom R step)
open Q006NormalAssignment (Subject Assign Kinding)

/-- λa x.(λf.(f (λr.r a)) ((f (λr z.r)) x)) (λg y.g (λz.g (g y))) -/
def witness : Term := .lam (.lam (.app (.lam sharingBody) (.lam (.lam gapBody))))

/-- The named display is independent of every surrounding term context. -/
def named : Subject :=
  .lam 0 (.lam 1 (.app
    (.lam 2 (.app (.app (.var 2) (.lam 3 (.app (.var 3) (.var 0))))
      (.app (.app (.var 2) (.lam 3 (.lam 4 (.var 3)))) (.var 1))))
    (.lam 3 (.lam 4 (.app (.var 3) (.lam 5 (.app (.var 3) (.app (.var 3) (.var 4)))))))))

theorem namedCode (env : List Nat) : named.code env = witness := rfl

/-- The only recursive equation used is R = o → R. Both orientations are
the exact term-preserving rules in the TLCA statement. -/
theorem source : Positive.HasType [] witness (.arr atom step) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := .arr step step)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := R)
    · apply Positive.HasType.app (a := step) (.var rfl rfl)
      apply Positive.HasType.lam rfl
      exact .app (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)) (.var rfl rfl)
    · apply Positive.HasType.app (a := R) _ (.var rfl rfl)
      exact .app (.var rfl rfl) (.lam rfl (.fold rfl (.lam rfl (.var rfl rfl))))
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := R) (.var rfl rfl)
    apply Positive.HasType.fold (b := .arr (.var 1) (.var 0)) rfl
    exact .lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))

abbrev namedAtom : Q007.Named.Ty := .var 0
abbrev namedStreamBody : Q007.Named.Ty := .arr namedAtom (.var 1)
abbrev namedStream : Q007.Named.Ty := .mu 1 namedStreamBody
abbrev namedEndo : Q007.Named.Ty := .arr namedStream namedStream

/-- The only named substitution in the positive proof substitutes for 1 in
0 → 1. The body contains no binder, so no variable can be captured. -/
theorem namedUnfold : Q007.Named.NamedSubst.unfold 1 namedStreamBody = .arr namedAtom namedStream := rfl

/-- A second derivation uses explicit names for the positive recursive binder
and the single free type variable. Its subject is the displayed named term. -/
theorem namedSource : Q007.Named.HasType [0] [] (named.code []) (.arr namedAtom namedEndo) := by
  apply Q007.Named.HasType.lam rfl
  apply Q007.Named.HasType.lam rfl
  apply Q007.Named.HasType.app (a := .arr namedEndo namedEndo)
  · apply Q007.Named.HasType.lam rfl
    apply Q007.Named.HasType.app (a := namedStream)
    · apply Q007.Named.HasType.app (a := namedEndo) (.var rfl rfl)
      apply Q007.Named.HasType.lam rfl
      exact .app (.unfold (name := 1) (body := namedStreamBody) (.var rfl rfl)) (.var rfl rfl)
    · apply Q007.Named.HasType.app (a := namedStream) _ (.var rfl rfl)
      exact .app (.var rfl rfl) (.lam rfl (.fold rfl (.lam rfl (.var rfl rfl))))
  · apply Q007.Named.HasType.lam rfl
    apply Q007.Named.HasType.lam rfl
    apply Q007.Named.HasType.app (a := namedStream) (.var rfl rfl)
    apply Q007.Named.HasType.fold (name := 1) (body := namedStreamBody) rfl
    exact .lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))

theorem size : Q039LinearExpansion.nodes witness = 28 := rfl


theorem closed : Q001Basis.InScope 0 witness := Q001Basis.scopeOfPositive source

/-- Contract the captured K under the shared function. Its parameter occurs
exactly once, so this step also has a same-judgment expansion theorem in Fω. -/
theorem shorten : Q039LinearExpansion.Step held witness :=
  .lam (.lam (.right (.lam (.lam (.right (.linear rfl))))))

theorem sameTypability : Omega.Typable witness ↔ Omega.Typable held :=
  (Q039LinearExpansion.typableIff shorten).symm

end Problem5.Work.Q109Witness
