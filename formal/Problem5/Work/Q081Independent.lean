import Problem5.Work.Q080DelayedHeads
import Problem5.Work.Q080PrefixContexts

namespace Problem5.Work.Q081Independent

open Omega Q043ConsumerSets Q048OpenTails
open Q039LinearExpansion (Context redex)
open Q006Confluence (tySR tyIdentity)
open Q073Reduction (AtMostTwo)
open Q076Contraction (operand)
open Q071Principal (Selected)
open Q080DelayedHeads (Head headOriginal leading)
open Q080PrefixContexts (around)
open Q016Identity (nest)
open Q078UnaryPackage (callerScheme generalCaller)
open Q062SpineReplay (apps)

/-! A small non-normal extension of the value construction.

The body arguments are intentionally typed independently of the head binder.
This is the exact condition needed to replay a finite prefix through the
package scheme.  It permits arbitrary internal redexes in each supplied
argument; it does not yet cover an argument which depends on `h`.
-/

private theorem popPrefix {n : Nat} (f : SystemF d e m (prefixTy (n+1) t))
    (u : SystemF d e b a) (p : Proper d a) :
    SystemF d e (.app m b) (prefixTy n t) := by
  have openFn := SystemF.inst f p
  simpa [prefixTy,instantiate,Ty.subst,tySR,tyIdentity] using openFn.app u

/-- Apply a prefix-typed head to a list of independently typed arguments. -/
theorem applyIndependent {d : List Kind} {e : List Ty} {f : Term} {t : Ty}
    (us : List Term) (m : Nat) (length : us.length = m)
    (head : SystemF d e f (prefixTy m t))
    (args : ∀ u, u ∈ us → ∃ a, Proper d a ∧ SystemF d e u a) :
    SystemF d e (apps f us) t := by
  induction us generalizing m f with
  | nil =>
      cases m with
      | zero => exact head
      | succ m => simp at length
  | cons u us ih =>
      cases m with
      | zero => simp at length
      | succ m =>
          have length' : us.length = m := Nat.succ.inj length
          obtain ⟨a,pa,hu⟩ := args u (by simp)
          have head' : SystemF d e (.app f u) (prefixTy m t) :=
            popPrefix head hu pa
          have args' : ∀ v, v ∈ us → ∃ a, Proper d a ∧ SystemF d e v a := by
            intro v hv
            exact args v (by simp [hv])
          have tail := ih (m := m) (f := .app f u) length' head' args'
          simpa only [apps] using tail

/-- A unary variable-head supplier is typable when its supplied arguments have
    uniform strict-System-F typings.  No beta-normality is assumed. -/
theorem unaryValue {us : List Term} {m : Nat} (length : us.length = m)
    (args : ∀ u, u ∈ us → ∀ {d g}, ∃ a, Proper d a ∧ SystemF d g u a) :
    ∀ {d g}, SystemF d g (.lam (apps (.var 0) us)) (callerScheme m 0) := by
  intro d g
  apply SystemF.gen
  apply SystemF.lam (properPrefix m (.var rfl))
  have head :
      SystemF (.star :: d) (prefixTy m (.var 0) :: g.map (Ty.rename Nat.succ))
        (.var 0) (prefixTy m (.var 0)) :=
    .var rfl (properPrefix m (.var rfl))
  have args' :
      ∀ u, u ∈ us →
        ∃ a, Proper (.star :: d) a ∧
          SystemF (.star :: d) (prefixTy m (.var 0) :: g.map (Ty.rename Nat.succ)) u a := by
    intro u hu
    exact args u hu
  have body := applyIndependent us m length head args'
  change SystemF _ _ (apps (.var 0) us) (.var 0)
  exact body

private theorem headApps (us : List Term) :
    ∀ {f : Term} {i : Nat}, Head i f → Head i (apps f us) := by
  induction us with
  | nil =>
      intro f i h
      exact h
  | cons u us ih =>
      intro f i h
      apply ih
      exact .app h

private theorem leading_eq_nest (n : Nat) (b : Term) : leading n b = nest n b := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.lam ih

/- The `around` wrapper supplies all other leading formal parameters with
   fresh proper types.  The selected head is the one input at index `post`. -/
theorem leadingUnaryValue (pre post : Nat) {us : List Term} {m : Nat}
    (length : us.length = m)
    (args : ∀ u, u ∈ us → ∀ {d g}, ∃ a, Proper d a ∧ SystemF d g u a) :
    ∀ {d g},
      SystemF d g
        (leading pre (.lam (leading post (apps (.var post) us))))
        (prefixTy pre (callerScheme m post)) := by
  intro d g
  have wrapped :
      SystemF d g
        (nest pre (.lam (nest post (apps (.var post) us))))
        (prefixTy pre (callerScheme m (post+0))) :=
    around (d := d) (g := g) pre post m 0 (apps (.var post) us) (by
    intro dy gamma tail pt env
    obtain ⟨a,loc,pa,headEq⟩ := env post (by omega)
    have headEq' : a = prefixTy m tail := headEq rfl
    subst a
    have head : SystemF dy gamma (.var post) (prefixTy m tail) :=
      .var loc pa
    have args' :
        ∀ u, u ∈ us → ∃ a, Proper dy a ∧ SystemF dy gamma u a := by
      intro u hu
      exact args u hu
    have body := applyIndependent us m length head args'
    change SystemF _ _ (apps (.var post) us) tail
    exact body)
  simpa [leading_eq_nest,Nat.add_zero] using wrapped

/-! The same construction in the original redex API.  This is the uniform
    input theorem used by source-side arguments for arbitrary leading binders. -/
theorem leadingUnaryOriginal (c : Context) (client : Term)
    (pre post : Nat) (us : List Term) (m : Nat) (length : us.length = m)
    (pos : Positive.HasType []
      (c.fill (redex client (leading pre (.lam (leading post (apps (.var post) us)))))) ty)
    (two : AtMostTwo
      (c.fill (redex client (leading pre (.lam (leading post (apps (.var post) us)))))))
    (needed : Selected _
      (operand c client (leading pre (.lam (leading post (apps (.var post) us))))))
    (args : ∀ u, u ∈ us → ∀ {d g}, ∃ a, Proper d a ∧ SystemF d g u a) :
    ∃ out, Proper [] out ∧ SystemF [] []
      (c.fill (redex client (leading pre (.lam (leading post (apps (.var post) us)))))) out := by
  apply headOriginal (c := c) (before := pre) (after := post)
    (b := apps (.var post) us)
    (head := headApps us (.var : Head post (.var post))) pos two needed
    (scheme := generalCaller m post)
  exact leadingUnaryValue pre post length args

/-- The independent non-normal value composes with the delayed-head theorem.
    The graph hypotheses remain exactly the original positive, two-head, and
    selected-supplier hypotheses. -/
theorem unaryOriginal (c : Context) (client : Term) (us : List Term) (m : Nat)
    (length : us.length = m)
    (pos : Positive.HasType [] (c.fill (redex client (.lam (apps (.var 0) us)))) ty)
    (two : AtMostTwo (c.fill (redex client (.lam (apps (.var 0) us)))))
    (needed : Selected _ (operand c client (.lam (apps (.var 0) us))))
    (args : ∀ u, u ∈ us → ∀ {d g}, ∃ a, Proper d a ∧ SystemF d g u a) :
    ∃ out, Proper [] out ∧
      SystemF [] [] (c.fill (redex client (.lam (apps (.var 0) us)))) out := by
  apply headOriginal (c := c) (before := 0) (after := 0)
    (b := apps (.var 0) us) (head := headApps us .var) pos two needed
    (scheme := generalCaller m 0)
  exact unaryValue length args

/-! The first concrete non-normal supplier from #83. -/

def nonnormalArgument : Term :=
  .app (.lam (.var 0)) (.lam (.var 0))

def nonnormalSupplier : Term :=
  .lam (.app (.var 0) nonnormalArgument)

private def identityTy : Ty := .all .star (.arr (.var 0) (.var 0))

private theorem identityProper {d : List Kind} : Proper d identityTy := by
  exact .all (.arr (.var rfl) (.var rfl))

private theorem identityTyped {d : List Kind} {g : List Ty} :
    SystemF d g (.lam (.var 0)) identityTy := by
  exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))

theorem nonnormalArgumentValue {d : List Kind} {g : List Ty} :
    ∃ a, Proper d a ∧ SystemF d g nonnormalArgument a := by
  refine ⟨identityTy,identityProper,?_⟩
  simpa [nonnormalArgument,identityTy,instantiate,Ty.subst,tySR,tyIdentity] using
    (SystemF.inst (identityTyped (d := d) (g := g)) (identityProper (d := d))).app
      (identityTyped (d := d) (g := g))

/-- The explicit `λh. h ((λz.z) (λv.v))` instance has the promised package
    type, despite its internal beta-redex. -/
theorem nonnormalSupplierValue :
    ∀ {d g}, SystemF d g nonnormalSupplier (callerScheme 1 0) := by
  intro d g
  apply unaryValue (us := [nonnormalArgument]) (m := 1) (by simp)
  intro u hu d' g'
  have same : u = nonnormalArgument := by simpa using hu
  subst u
  exact nonnormalArgumentValue

end Problem5.Work.Q081Independent
