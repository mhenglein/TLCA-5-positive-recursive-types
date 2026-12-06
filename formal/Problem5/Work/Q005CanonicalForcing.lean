import Problem5.Work.Q054KCompleteness
import Problem5.Work.Q022Callbacks

namespace Problem5.Work.Q005CanonicalForcing

open Q001Basis Q013 Q016Identity
open Q054KCompleteness (operator)
open Omega

/-!
This file tests the Q054 canonical representation.  A direct Curry-style
Fω typing exists for its application to K when the erased endpoints of every
slot coincide.  The final control shows that this hypothesis is not automatic.
-/

def eraseTy : Positive.Ty → Q014Translation.SimpleTy
  | .arr a b => .arr (eraseTy a) (eraseTy b)
  | _ => .atom 0

abbrev bottom : Omega.Ty := .all .star (.var 0)

def targetTy : Q014Translation.SimpleTy → Omega.Ty
  | .atom _ => bottom
  | .arr a b => .arr (targetTy a) (targetTy b)

private theorem targetKind (a : Q014Translation.SimpleTy) :
    Omega.HasKind d (targetTy a) .star := by
  induction a with
  | atom => exact .all (.var rfl)
  | arr _ _ ha hb => exact .arr ha hb

private theorem ordinaryTarget {g : List Positive.Ty} {m : Term} {a : Positive.Ty}
    (h : Ordinary g m a) :
    Omega.HasType [] ((g.map eraseTy).map targetTy) m (targetTy (eraseTy a)) :=
  match h with
  | .var loc _ => .var (by simp [loc]) (targetKind _)
  | .lam _ sub => .lam (targetKind _) (ordinaryTarget sub)
  | .app hf hu => .app (ordinaryTarget hf) (ordinaryTarget hu)

private abbrev polyId : Omega.Ty := .all .star (.arr (.var 0) (.var 0))
private abbrev kScheme : Omega.Ty :=
  .all .star (.arr (.var 0) (.arr polyId (.var 0)))

private theorem polyIdKind : Omega.HasKind d polyId .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem kSchemeKind : Omega.HasKind d kScheme .star :=
  .all (.arr (.var rfl) (.arr polyIdKind (.var rfl)))

private theorem kSchemeTyping : Omega.HasType d g Term.kestrel kScheme :=
  .gen (.lam (.var rfl) (.lam polyIdKind (.var rfl (.var rfl))))

private theorem identityTyping (a : Omega.Ty) (ha : Omega.HasKind d a .star) :
    Omega.HasType d g Term.identity (.arr a a) :=
  .lam ha (.var rfl ha)

private theorem feedShift (n : Nat) (m : Term) :
    feed (n+1) m = feed n (.app m Term.identity) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Term.app (feed (n+1) m) Term.identity =
      Term.app (feed n (Term.app m Term.identity)) Term.identity
    rw [ih]

private theorem feedTranslated (lib : List Slot) (a : Positive.Ty)
    (h : Omega.HasType d g m (targetTy (eraseTy (telescope lib a))))
    (diagonal : ∀ o ∈ lib,
      targetTy (eraseTy o.input) = targetTy (eraseTy o.output)) :
    Omega.HasType d g (feed lib.length m) (targetTy (eraseTy a)) := by
  induction lib generalizing a with
  | nil => simpa [feed, telescope] using h
  | cons o os ih =>
    have h' : Omega.HasType d g m
        (targetTy (eraseTy (telescope os (.arr o.signature a)))) := by
      simpa [telescope] using h
    have next := ih (a := .arr o.signature a) h'
      (fun q hq => diagonal q (List.mem_cons_of_mem o hq))
    have ident0 := identityTyping (d := d) (g := g)
      (targetTy (eraseTy o.input)) (targetKind _)
    have ident : Omega.HasType d g Term.identity (targetTy (eraseTy o.signature)) := by
      change Omega.HasType d g Term.identity
        (.arr (targetTy (eraseTy o.input)) (targetTy (eraseTy o.output)))
      simpa [diagonal o (show o ∈ o :: os from List.mem_cons_self)] using ident0
    simpa [telescope, feed, targetTy, eraseTy] using
      (Omega.HasType.app next ident)

private theorem operatorTargetBody
    (hh : Ordinary [] h (telescope lib a))
    (diagonal : ∀ o ∈ lib,
      targetTy (eraseTy o.input) = targetTy (eraseTy o.output)) :
    Omega.HasType [] [kScheme]
      (feed (lib.length + 1) (.app (.var 0) h))
      (targetTy (eraseTy a)) := by
  have source : Omega.HasType [] [] h
      (targetTy (eraseTy (telescope lib a))) := ordinaryTarget hh
  have sc : InScope 0 h :=
    scopeOfPositive (Q002.toPositive (ordinaryUnfold hh))
  have weakened : Omega.HasType [] [kScheme] h
      (targetTy (eraseTy (telescope lib a))) :=
    Q001Basis.restrictTerm source sc (by omega)
  have kh : Omega.HasType [] [kScheme] (.var 0) kScheme :=
    .var rfl kSchemeKind
  have kh' : Omega.HasType [] [kScheme] (.var 0)
      (.arr (targetTy (eraseTy (telescope lib a)))
        (.arr polyId (targetTy (eraseTy (telescope lib a))))) := by
    exact .inst kh (Q012.resultKind weakened)
  have applied : Omega.HasType [] [kScheme]
      (.app (.var 0) h) (.arr polyId (targetTy (eraseTy (telescope lib a)))) :=
    .app kh' weakened
  have consumed : Omega.HasType [] [kScheme]
      (.app (.app (.var 0) h) Term.identity)
      (targetTy (eraseTy (telescope lib a))) := by
    exact .app applied (by
      exact .gen (.lam (.var rfl) (.var rfl (.var rfl))))
  rw [feedShift]
  exact feedTranslated lib a consumed diagonal

/-- Every ordinary canonical head with homogeneous erased slots has a target
    typing when supplied K. -/
theorem canonicalTarget (hh : Ordinary [] h (telescope lib a))
    (diagonal : ∀ o ∈ lib,
      targetTy (eraseTy o.input) = targetTy (eraseTy o.output)) :
    Omega.Typable (.app (operator lib.length h) Term.kestrel) := by
  have body := operatorTargetBody (lib := lib) (a := a) hh diagonal
  have op : Omega.HasType [] [] (operator lib.length h)
      (.arr kScheme (targetTy (eraseTy a))) := by
    change Omega.HasType [] []
      (.lam (feed (lib.length + 1) (.app (.var 0) h)))
      (.arr kScheme (targetTy (eraseTy a)))
    exact .lam kSchemeKind body
  exact ⟨[], [], targetTy (eraseTy a), by simp, .app op kSchemeTyping⟩

/-! A sharp control for the omitted hypothesis.  The positive stream body
`o -> X` is valid, but its fold direction has erased endpoints `B -> B` and
`B`.  The resulting identity demand is an all-kinds impossibility. -/

private abbrev streamBody : Positive.Ty := .arr (.var 1) (.var 0)

private theorem streamSlotValid : Positive.valid (.mu streamBody) = true := by
  simp [Positive.valid, Positive.sameSign]

def foldStreamSlot : Slot := ⟨true, streamBody, streamSlotValid⟩

theorem foldStreamSlotBreaksDiagonal :
    targetTy (eraseTy foldStreamSlot.input) ≠ targetTy (eraseTy foldStreamSlot.output) := by
  intro eq
  simp [foldStreamSlot, streamBody, Slot.input, Slot.output, Positive.unfoldBody,
    Positive.Ty.subst, eraseTy, targetTy, bottom] at eq

theorem foldStreamIdentityRejected :
    ¬Omega.HasType [] [] Term.identity
      (targetTy (eraseTy foldStreamSlot.signature)) := by
  change ¬Omega.HasType [] [] Term.identity
    (.arr (.arr bottom bottom) bottom)
  exact Q022Callbacks.noAnswerContraction

/-- No arrow-preserving interpretation can make the fold stream slot accept I.
    This abstracts away from the particular atom erasure above. -/
theorem homomorphicFoldStreamIdentityRejected
    (E : Positive.Ty → Omega.Ty)
    (arrowE : ∀ x y, E (.arr x y) = .arr (E x) (E y)) :
    ¬Omega.HasType [] [] Term.identity (E foldStreamSlot.signature) := by
  change ¬Omega.HasType [] [] Term.identity
    (E (.arr (Positive.unfoldBody streamBody) (.mu streamBody)))
  rw [arrowE]
  change ¬Omega.HasType [] [] Term.identity
    (.arr (E (.arr (.var 0) (.mu streamBody))) (E (.mu streamBody)))
  rw [arrowE]
  exact Q022Callbacks.noAnswerContraction

end Problem5.Work.Q005CanonicalForcing
