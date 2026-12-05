import Problem5.Work.Q053IndexedClients

namespace Problem5.Work.Q059PrefixClients

open Omega
open Q012 (indexKind atIndex familyKind)

/-- An exposed prefix of n equal-domain source arrows, ending at the opaque stream. -/
def carrier (a : Positive.Ty) : Nat → Positive.Ty
  | 0 => Q049KCycle.stream
  | n+1 => .arr a (carrier a n)

/-- Encode the omitted arrow at the atomic-kind tail, pointwise under the remaining prefix. -/
def shorten (a : Positive.Ty) : Nat → Ty → Ty
  | 0, f => atIndex (carrier a 1) f
  | n+1, f => .abs (indexKind a) (shorten a n (.app (f.rename Nat.succ) (.var 0)))

theorem shortenKind (n : Nat) (kf : HasKind d f (indexKind (carrier a (n+1)))) :
    HasKind d (shorten a n f) (indexKind (carrier a n)) := by
  induction n generalizing d f with
  | zero => exact .app (familyKind _) kf
  | succ n ih =>
    apply HasKind.abs
    apply ih
    exact .app (Q001Basis.kindRen (r := Nat.succ) kf (fun _ _ h => h)) (.var rfl)

theorem shortenConversion (a : Positive.Ty) (n : Nat) (f : Ty) :
    Conv (atIndex (carrier a (n+1)) f) (atIndex (carrier a n) (shorten a n f)) := by
  induction n generalizing f with
  | zero => exact Conv.sym Conv.beta
  | succ n ih =>
    apply (Q012.openArrow a (carrier a (n+1)) f).trans
    apply Conv.trans _ (Q012.openArrow a (carrier a n) (shorten a (n+1) f)).sym
    apply Conv.all
    apply Conv.arr .refl
    exact (ih _).trans (.app .refl (Q053IndexedClients.freshBeta (indexKind a) _).sym)

/-- Assign one constructor to K for the whole prefix, independent of the client. -/
def action (a : Positive.Ty) (n : Nat) : Ty :=
  .abs (indexKind (carrier a (n+1))) (.abs (indexKind a) (shorten a n (.var 1)))

abbrev endo (c : Positive.Ty) := Positive.Ty.arr c c

theorem actionKind (a : Positive.Ty) (n : Nat) :
    HasKind d (action a n) (indexKind (endo (carrier a (n+1)))) :=
  .abs (.abs (shortenKind n (.var rfl)))

theorem realizesK (a : Positive.Ty) (n : Nat) :
    HasType d g Term.kestrel (atIndex (endo (carrier a (n+1))) (action a n)) := by
  let c := carrier a (n+1)
  apply Q012.closeArrow (a := c) (b := c) (.abs (shortenKind n (.var rfl)))
  apply Q012.closeArrow (a := a) (b := carrier a n) (shortenKind n (.var rfl))
  have kf : HasKind (indexKind a :: indexKind c :: d) (.var 1) (indexKind c) := .var rfl
  apply HasType.conv (a := atIndex c (.var 1)) _ (shortenConversion a n _)
    (.app (familyKind _) (shortenKind n kf))
  apply HasType.var _ (.app (familyKind _) kf)
  simp [atIndex, Ty.rename, Q012.familyRen]

/-- Every literal fold-only client at this input admits the same K-type, including clients with redexes. -/
theorem commonDomain (h : Q012.FoldOnly [] m (.arr (endo (carrier a (n+1))) t)) :
    ∃ z, HasType d g m (.arr (atIndex (endo (carrier a (n+1))) (action a n)) z) ∧
      HasType d g (.app m Term.kestrel) z := by
  obtain ⟨f,kf,typed⟩ := Q012.indexedTranslation h
    (show Q012.IndexAssignment d [] g from fun _ _ loc => by simp at loc)
  have op := Q012.indexedArrowAt typed kf (actionKind a n)
  exact ⟨_, op, .app op (realizesK a n)⟩

theorem everyDepth (h : Q012.FoldOnly [] m (.arr (endo (carrier a n)) t)) :
    Omega.Typable (.app m Term.kestrel) ∧ ¬ Q050CycleConsumer.ForcesCycle m := by
  cases n with
  | zero =>
    have kp : HasKind [] Q010.domain .star := .all (.arr (.var rfl) (.var rfl))
    obtain ⟨z,op,body⟩ := Q053IndexedClients.foldOnlyDomain (e := []) h kp
    exact ⟨⟨[],[],z,by simp,body⟩,fun all => Q050CycleConsumer.rejectsK (all _ _ op)
      (Q053IndexedClients.kestrelSupplier kp)⟩
  | succ n =>
    obtain ⟨z,op,body⟩ := commonDomain (d := []) (g := []) h
    exact ⟨⟨[],[],z,by simp,body⟩,fun all => Q050CycleConsumer.rejectsK (all _ _ op) (realizesK a n)⟩

namespace Control

private abbrev o := Positive.Ty.var 0
private abbrev r := Q049KCycle.stream
private abbrev one := carrier o 1

/-- λp x z. (p x) z observes its endomorphism's result in function position. -/
def observes : Term := .lam (.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0))))

theorem atOne : Q012.FoldOnly [] observes (.arr (endo one) (.arr one (.arr o r))) :=
  .lam rfl (.lam rfl (.lam rfl (.app (.app (.var rfl rfl) (.var rfl rfl)) (.var rfl rfl))))

theorem atStream : Positive.HasType [] observes (.arr (endo r) (.arr r (.arr o r))) :=
  .lam rfl (.lam rfl (.lam rfl
    (.app (.unfold (b := .arr (.var 1) (.var 0)) (.app (.var rfl rfl) (.var rfl rfl))) (.var rfl rfl))))

theorem bothSystems : Positive.Typable (.app observes Term.kestrel) ∧ Omega.Typable (.app observes Term.kestrel) :=
  ⟨⟨[], _, by simp, .app atStream Q049KCycle.positiveEndomorphism⟩,
    (everyDepth (a := o) (n := 1) atOne).1⟩

theorem noAtomicInput (i : Nat) (t : Q014Translation.SimpleTy) :
    ¬ Q031FixedObserver.SimplyTyped [] observes (.arr (Q053IndexedClients.endo i) t) := by
  intro h
  cases h with | lam h =>
    cases h with | lam h =>
      cases h with | lam h =>
        cases h with | app left _ =>
          cases left with | app head _ =>
            cases head with | var e => simp [Q053IndexedClients.endo] at e

end Control

end Problem5.Work.Q059PrefixClients
