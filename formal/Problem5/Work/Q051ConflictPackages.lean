import Problem5.Work.Q044OneConflict
import Problem5.Work.Q048OpenTails

namespace Problem5.Work.Q051ConflictPackages

open Omega
open Q006Confluence (tyRR tyRS tySR tyIdentity)
open Q042SingleConsumer (spine)
open Q043ConsumerSets
open Q046CofinalSpines (demand)
open Q048OpenTails

/-! A package-aware version of the ordinary Q043 coloring.

    Q048 assigns every selected declaration `spine 0`.  A selected input
    which is also the domain of a selected lambda cannot use that declaration
    directly, because the lambda's own universal binder must remain a fresh
    type variable.  This file isolates the next useful fragment.  All other
    selected declarations may use one common package `packageTy p`.
-/

def PackageInputs {V : Type} (S : V → Prop) (p : Nat)
    (d : List Kind) (g : List V) (e : List Ty) : Prop :=
  ∀ (i : Nat) a, g[i]? = some a →
    ∃ t, e[i]? = some t ∧ Proper d t ∧ (S a → t = packageTy p)

private theorem prefixRen (n : Nat) (t : Ty) (r : Nat → Nat) :
    (prefixTy n t).rename r = prefixTy n (t.rename r) := by
  induction n generalizing t r with
  | zero => rfl
  | succ n ih => simp [prefixTy, Ty.rename, ← ih t r, tyRR, upRen]

private theorem prefixSub (n : Nat) (t : Ty) (s : Nat → Ty) :
    (prefixTy n t).subst s = prefixTy n (t.subst s) := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
      simp only [prefixTy, Ty.subst, liftSub, tySR, ← ih t s, tyRS]

private theorem packageRen (p : Nat) :
    (packageTy p).rename Nat.succ = packageTy p := by
  simp only [packageTy, Ty.rename]
  rw [prefixRen]
  rfl

private theorem extendPackageInputs {S : V → Prop} {p : Nat}
    (h : PackageInputs S p d g e) (q : Proper d t)
    (selected : S a → t = packageTy p) :
    PackageInputs S p d (a :: g) (t :: e) := by
  intro i b lookup
  cases i with
  | zero => cases lookup; exact ⟨t, rfl, q, selected⟩
  | succ i => exact h i b lookup

private theorem liftPackageInputs {S : V → Prop} {p : Nat}
    (h : PackageInputs S p d g e) :
    PackageInputs S p (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i b lookup
  obtain ⟨t, found, proper, selected⟩ := h i b lookup
  refine ⟨t.rename Nat.succ, by simp [found], properRen proper (fun _ h => h), ?_⟩
  intro isSelected
  rw [selected isSelected, packageRen]

private theorem packageAdd (p q : Nat) (t : Ty) :
    prefixTy p (prefixTy q t) = prefixTy (p + q) t := by
  induction p with
  | zero => simp [prefixTy]
  | succ p ih => simp [prefixTy, ih, Nat.succ_add]

private theorem selectedVarAtPackage {S : V → Prop} {p : Nat}
    (ctx : PackageInputs S p d g e) (lookup : g[i]? = some a)
    (selected : S a) :
    ∃ q, SystemF d e (.var i) (spine q) := by
  obtain ⟨t, found, proper, isPackage⟩ := ctx i a lookup
  have package : t = packageTy p := isPackage selected
  subst t
  have decl : SystemF d e (.var i) (packageTy p) := .var found (properPackage p)
  have opened := openPackage decl (pureSpine (d := d) 0)
  exact ⟨p, by simpa [prefixSpine] using opened⟩

private theorem properLiftPackage (p : Proper d t) :
    Proper (.star :: d) (t.rename Nat.succ) :=
  properRen p (fun _ h => h)

private theorem popPackage {n : Nat} (f : SystemF d e m (prefixTy (n + 1) t))
    (u : SystemF d e b a) (arg : Proper d a) :
    SystemF d e (.app m b) (prefixTy n t) := by
  have openFn := SystemF.inst f arg
  simpa [prefixTy, instantiate, Ty.subst, tySR, tyIdentity] using openFn.app u

/-! Every ordinary colored expression remains typable when selected context
    declarations use one common polymorphic package.  This is the induction
    needed by a single exceptional lambda. -/

theorem packageSynthesize {S : V → Prop}
    (h : Colored S g m a) (ctx : PackageInputs S p d g e) :
    ∃ t, Proper d t ∧ SystemF d e m t ∧
      (S a → ∃ n, SystemF d e m (spine n)) := by
  induction h generalizing d e with
  | var lookup =>
      obtain ⟨t, found, proper, isPackage⟩ := ctx _ _ lookup
      exact ⟨t, proper, .var found proper, fun selected => by
        have package : t = packageTy p := isPackage selected
        subst t
        have decl : SystemF d e (.var _) (packageTy p) := .var found (properPackage p)
        have opened := openPackage decl (pureSpine (d := d) 0)
        exact ⟨p, by simpa [prefixSpine] using opened⟩⟩
  | @lam c a b _ _ rule _ ih =>
      by_cases selected : S c
      · obtain ⟨outside, inside⟩ := rule selected
        have bodyCtx := extendPackageInputs (liftPackageInputs ctx)
          (t := .var 0) (.var rfl) (fun bad => False.elim (outside bad))
        obtain ⟨t, proper, typed, shape⟩ := ih bodyCtx
        obtain ⟨q, selectedBody⟩ := shape inside
        exact ⟨spine (q + 1), pureSpine (q + 1),
          .gen (.lam (.var rfl) selectedBody), fun _ =>
            ⟨q + 1, .gen (.lam (.var rfl) selectedBody)⟩⟩
      · obtain ⟨t, proper, typed, _⟩ := ih
          (extendPackageInputs ctx (t := packageTy p) (properPackage p)
            (fun _ => rfl))
        exact ⟨.arr (packageTy p) t, .arr (properPackage p) proper,
          .lam (properPackage p) typed, fun bad => False.elim (selected bad)⟩
  | app selectedF _ _ hf hu =>
      obtain ⟨ft, fProper, fTyped, fShape⟩ := hf ctx
      obtain ⟨ut, uProper, uTyped, _⟩ := hu ctx
      obtain ⟨q, fSelected⟩ := fShape selectedF
      exact ⟨spine (q - 1), pureSpine (q - 1),
        consume fSelected uTyped uProper,
        fun _ => ⟨q - 1, consume fSelected uTyped uProper⟩⟩

/-! The Q048 cofinal construction survives package-valued selected
    declarations.  This is the form needed when an exceptional lambda is
    surrounded by ordinary selected producers. -/

theorem packageAtTail {S : V → Prop}
    (colored : Colored S g m a) (selected : S a)
    (ctx : PackageInputs S p d g e) (ht : Proper d t)
    (large : p + demand m ≤ n) :
    SystemF d e m (prefixTy n t) := by
  induction colored generalizing d e n t with
  | var loc =>
      obtain ⟨u, whereAt, hu, selectedVar⟩ := ctx _ _ loc
      rw [selectedVar selected] at whereAt
      have decl : SystemF d e (.var _) (packageTy p) :=
        .var whereAt (properPackage p)
      have opened := openPackage decl (properPrefix (n - p) ht)
      have sum : p + (n - p) = n := Nat.add_sub_of_le (by omega)
      simpa [packageAdd, sum] using opened
  | @lam c a b _ body rule _ ih =>
      obtain ⟨outside, inside⟩ := rule selected
      cases n with
      | zero => simp [demand] at large
      | succ n =>
          have bodyCtx := extendPackageInputs (liftPackageInputs ctx)
            (t := .var 0) (.var rfl) (fun bad => False.elim (outside bad))
          have bound : p + demand body ≤ n := by
            simp [demand] at large
            omega
          have typed := ih inside bodyCtx (properLiftPackage ht) bound
          exact .gen (.lam (.var rfl) (by simpa only [prefixRen] using typed))
  | @app c _ f u _ _ yes _ arg ih _ =>
      have bound : p + demand f ≤ n + 1 := by
        simp [demand] at large
        omega
      obtain ⟨_, argProper, argTyped, _⟩ := packageSynthesize arg ctx
      exact popPackage (ih yes ctx ht bound) argTyped argProper

/-! The direct one-conflict constructor.  Its body has ordinary coloring,
    while its binder is itself selected.  The binder receives the shared
    package and the resulting lambda has an explicit package arrow type. -/

theorem exceptionalLambda {S : V → Prop} {c a b : V} {g : List V}
    {d : List Kind} {e : List Ty} {p : Nat} {m : Term}
    (_selectedC : S c) (_selectedA : S a) (selectedB : S b)
    (body : Colored S (a :: g) m b)
    (ctx : PackageInputs S p d g e) :
    ∃ q, Proper d (.arr (packageTy p) (spine q)) ∧
      SystemF d e (.lam m) (.arr (packageTy p) (spine q)) := by
  have bodyCtx : PackageInputs S p d (a :: g) (packageTy p :: e) :=
    extendPackageInputs (a := a) (S := S) (p := p) ctx (properPackage p) (fun _ => rfl)
  obtain ⟨t, proper, typed, shape⟩ := packageSynthesize body bodyCtx
  obtain ⟨q, selectedBody⟩ := shape selectedB
  exact ⟨q, .arr (properPackage p) (pureSpine q),
    .lam (properPackage p) selectedBody⟩

theorem exceptionalLambdaAtTail {S : V → Prop} {_c a b : V} {g : List V}
    {d : List Kind} {e : List Ty} {p n : Nat} {m : Term} {t : Ty}
    (selectedB : S b) (body : Colored S (a :: g) m b)
    (ctx : PackageInputs S p d g e) (tail : Proper d t)
    (large : p + demand m ≤ n) :
    SystemF d e (.lam m) (.arr (packageTy p) (prefixTy n t)) := by
  have bodyCtx : PackageInputs S p d (a :: g) (packageTy p :: e) :=
    extendPackageInputs (a := a) (S := S) (p := p) ctx (properPackage p) (fun _ => rfl)
  exact .lam (properPackage p) (packageAtTail body selectedB bodyCtx tail large)

/-! The package construction genuinely handles repeated uses of the
    exceptional result.  The function below is a closed literal control with
    one selected-input conflict and two different argument demands. -/

namespace Control

private abbrev S : Bool → Prop := fun _ => True

private def body : Term :=
  .app (.app (.var 0) (.var 0))
    (.app (.var 0) (.var 0))

def exceptional : Term := .lam body

private theorem bodyColored :
    Colored S [true, true] body true := by
  refine .app (c := true) (a := true) (b := true) trivial ?_ ?_
  · exact .app (c := true) (a := true) (b := true) trivial (.var rfl) (.var rfl)
  · exact .app (c := true) (a := true) (b := true) trivial (.var rfl) (.var rfl)

private theorem context :
    PackageInputs S 2 [] [true] [packageTy 2] := by
  intro i a lookup
  cases i with
  | zero => cases lookup; exact ⟨packageTy 2, rfl, properPackage 2, fun _ => rfl⟩
  | succ i => simp at lookup

theorem exceptionalTyping :
    ∃ q, Proper [] (.arr (packageTy 2) (spine q)) ∧
      SystemF [] [packageTy 2] exceptional (.arr (packageTy 2) (spine q)) := by
  exact exceptionalLambda (S := S) (c := true) (a := true) (b := true)
    trivial trivial trivial bodyColored context

private theorem exceptionalCounted :
    Q044OneConflict.Counted S [true] exceptional true 1 :=
  .conflict trivial trivial trivial (Q044OneConflict.ofColored bodyColored)

theorem closedExceptional :
    ∃ q, Proper [] (.arr (packageTy 2) (.arr (packageTy 2) (spine q))) ∧
      SystemF [] [] (.lam exceptional)
        (.arr (packageTy 2) (.arr (packageTy 2) (spine q))) := by
  obtain ⟨q, proper, typed⟩ := exceptionalTyping
  exact ⟨q, .arr (properPackage 2) proper, .lam (properPackage 2) typed⟩

end Control

end Problem5.Work.Q051ConflictPackages
