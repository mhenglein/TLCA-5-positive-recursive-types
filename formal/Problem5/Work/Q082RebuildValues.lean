import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q078PackageInterface

namespace Problem5.Work.Q082RebuildValues

open Omega Q043ConsumerSets
open Q078PackageInterface (PackageCaller)

/-! The two head-redex controls from Q082 have direct target derivations.  The
    generic lemmas below isolate the only target-side fact used by those
    derivations: an erased binder can receive any proper type, while a
    forwarded binder keeps one fixed proper declaration. -/

theorem erasedRedexValue {b u : Term} {a r : Ty}
    (body : ∀ {d g}, SystemF d g b r)
    (arg : ∀ {d g}, SystemF d g u a)
    (pa : ∀ {d}, Proper d a) :
    ∀ {d g}, SystemF d g (.app (.lam b) u) r := by
  intro d g
  have lam : SystemF d g (.lam b) (.arr a r) := by
    apply SystemF.lam (pa (d := d))
    exact body (d := d) (g := a :: g)
  exact .app lam (arg (d := d) (g := g))

theorem forwardedRedexValue {b u : Term} {z r : Ty}
    (body : ∀ {d g}, SystemF d (z :: g) b r)
    (arg : ∀ {d g}, SystemF d g u z)
    (pz : ∀ {d}, Proper d z) :
    ∀ {d g}, SystemF d g (.app (.lam b) u) r := by
  intro d g
  have lam : SystemF d g (.lam b) (.arr z r) := by
    apply SystemF.lam (pz (d := d))
    exact body (d := d) (g := g)
  exact .app lam (arg (d := d) (g := g))

private abbrev atom : Positive.Ty := .mu (.var 0)
private abbrev idTy : Positive.Ty := .arr atom atom
private abbrev kTy : Positive.Ty := .arr idTy (.arr idTy idTy)
private abbrev passInner : Positive.Ty := .arr idTy atom
private abbrev passW : Positive.Ty := .arr passInner atom

private abbrev fp : Ty := .all .star (.arr (.var 0) (.var 0))
private abbrev fpToFp : Ty := .arr fp fp
private abbrev fpToFpToFp : Ty := .arr fp fpToFp
private abbrev forwardResult : Ty := .arr fpToFp fp

def erasedSupplier : Term :=
  .app (.lam Term.identity) Term.kestrel

def forwardedSupplier : Term :=
  .app (.lam (.lam (.app (.var 0) (.var 1)))) Term.identity

def erasedSubject : Term :=
  .lam (.app (.lam (.app (.var 0) (.var 1))) erasedSupplier)

def forwardedSubject : Term :=
  .lam (.app (.lam (.app (.var 0) (.var 1))) forwardedSupplier)

private theorem atomValid : Positive.valid atom = true := by decide
private theorem idValid : Positive.valid idTy = true := by decide
private theorem kValid : Positive.valid kTy = true := by decide
private theorem passInnerValid : Positive.valid passInner = true := by decide
private theorem passWValid : Positive.valid passW = true := by decide

private theorem posIdentity (gamma : List Positive.Ty) :
    Positive.HasType gamma Term.identity idTy := by
  exact .lam idValid (.var rfl atomValid)

private theorem posK (gamma : List Positive.Ty) :
    Positive.HasType gamma Term.kestrel kTy := by
  apply Positive.HasType.lam idValid
  apply Positive.HasType.lam idValid
  exact Positive.HasType.var rfl idValid

private theorem posForwardedSupplier (gamma : List Positive.Ty) :
    Positive.HasType gamma forwardedSupplier passW := by
  change Positive.HasType gamma
    (.app (.lam (.lam (.app (.var 0) (.var 1)))) Term.identity) passW
  apply Positive.HasType.app
  · apply Positive.HasType.lam idValid
    apply Positive.HasType.lam passInnerValid
    exact Positive.HasType.app (Positive.HasType.var rfl passInnerValid)
      (Positive.HasType.var (by simp) idValid)
  · exact posIdentity gamma

theorem forwardedSource : Positive.HasType [] forwardedSubject passW := by
  have supplier : Positive.HasType [passInner] forwardedSupplier passW :=
    posForwardedSupplier [passInner]
  have client : Positive.HasType [passInner]
      (.lam (.app (.var 0) (.var 1))) (.arr passW atom) := by
    apply Positive.HasType.lam passWValid
    exact Positive.HasType.app (Positive.HasType.var rfl passWValid)
      (Positive.HasType.var (by simp) passInnerValid)
  apply Positive.HasType.lam passInnerValid
  exact Positive.HasType.app client supplier

theorem erasedSource : Positive.HasType [] erasedSubject idTy := by
  have supplier : Positive.HasType [atom] erasedSupplier idTy := by
    change Positive.HasType [atom]
      (.app (.lam Term.identity) Term.kestrel) idTy
    apply Positive.HasType.app
    · apply Positive.HasType.lam kValid
      exact posIdentity (kTy :: atom :: [])
    · exact posK [atom]
  have client : Positive.HasType [atom]
      (.lam (.app (.var 0) (.var 1))) (.arr idTy atom) := by
    apply Positive.HasType.lam idValid
    exact Positive.HasType.app (Positive.HasType.var rfl idValid)
      (Positive.HasType.var rfl atomValid)
  apply Positive.HasType.lam atomValid
  exact Positive.HasType.app client supplier

private theorem fpProper : ∀ {d}, Proper d fp := by
  intro d
  exact .all (.arr (.var rfl) (.var rfl))

private theorem fpToFpProper : ∀ {d}, Proper d fpToFp := by
  intro d
  exact .arr fpProper fpProper

private theorem fpToFpToFpProper : ∀ {d}, Proper d fpToFpToFp := by
  intro d
  exact .arr fpProper fpToFpProper

private theorem forwardResultProper : ∀ {d}, Proper d forwardResult := by
  intro d
  exact .arr fpToFpProper fpProper

private theorem targetIdentity : ∀ {d g}, SystemF d g Term.identity fp := by
  intro d g
  exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem targetK : ∀ {d g}, SystemF d g Term.kestrel fpToFpToFp := by
  intro d g
  apply SystemF.lam fpProper
  apply SystemF.lam fpProper
  exact .var rfl fpProper

theorem erasedStrict : SystemF [] [] erasedSubject fpToFp := by
  have supplier : SystemF [] [fp] erasedSupplier fp := by
    apply erasedRedexValue (r := fp) (a := fpToFpToFp)
      (body := fun {d} {g} => targetIdentity (d := d) (g := g))
      (arg := fun {d} {g} => targetK (d := d) (g := g))
      (pa := fun {d} => fpToFpToFpProper (d := d))
  apply SystemF.lam fpProper
  have client : SystemF [] [fp] (.lam (.app (.var 0) (.var 1)))
      (.arr fp fp) := by
    apply SystemF.lam fpProper
    have f : SystemF [] [fp, fp] (.var 0) (.arr fp fp) :=
      .inst (.var rfl fpProper) fpProper
    exact .app f (.var (by simp) fpProper)
  exact .app client supplier

private theorem targetForwardBody : ∀ {d g},
    SystemF d (fp :: g) (.lam (.app (.var 0) (.var 1))) forwardResult := by
  intro d g
  apply SystemF.lam fpToFpProper
  exact .app (.var rfl fpToFpProper) (.var (by simp) fpProper)

theorem forwardedStrict : SystemF [] [] forwardedSubject forwardResult := by
  have supplier : SystemF [] [fpToFp] forwardedSupplier forwardResult := by
    apply forwardedRedexValue (z := fp) (r := forwardResult)
      (body := fun {d} {g} => targetForwardBody (d := d) (g := g))
      (arg := fun {d} {g} => targetIdentity (d := d) (g := g))
      (pz := fun {d} => fpProper (d := d))
  apply SystemF.lam fpToFpProper
  have client : SystemF [] [fpToFp] (.lam (.app (.var 0) (.var 1)))
      (.arr forwardResult fp) := by
    apply SystemF.lam forwardResultProper
    exact .app (SystemF.var (i := 0) (t := forwardResult) rfl
        (forwardResultProper (d := [])))
      (SystemF.var (e := [forwardResult, fpToFp]) (i := 1) (t := fpToFp)
        (by decide) (fpToFpProper (d := [])))
  exact .app client supplier

end Problem5.Work.Q082RebuildValues
