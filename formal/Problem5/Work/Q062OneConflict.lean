import Problem5.Work.Q051ConflictPackages

namespace Problem5.Work.Q062OneConflict

open Omega Q043ConsumerSets Q048OpenTails Q051ConflictPackages
open Q046CofinalSpines (demand)
open Q006Confluence (tyRR tyRS tySR tyIdentity)
open Q042SingleConsumer (spine)

private theorem prefixRen (n : Nat) (t : Ty) (r : Nat → Nat) :
    (prefixTy n t).rename r = prefixTy n (t.rename r) := by
  induction n generalizing t r with
  | zero => rfl
  | succ n ih => simp [prefixTy, Ty.rename, ← ih t r, tyRR, upRen]

private theorem packageRen (p : Nat) :
    (packageTy p).rename Nat.succ = packageTy p := by
  simp only [packageTy, Ty.rename]
  rw [prefixRen]
  rfl

private theorem liftPackageInputs {S : V → Prop} {p : Nat}
    (h : PackageInputs S p d g e) :
    PackageInputs S p (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i b lookup
  obtain ⟨t, found, proper, selected⟩ := h i b lookup
  refine ⟨t.rename Nat.succ, by simp [found],
    properRen proper (fun _ h => h), ?_⟩
  intro isSelected
  rw [selected isSelected, packageRen]

/-! A first demand-driven bridge.

    `packageAtTail` gives a selected expression a finite prefix after the
    common package already present in the context.  Generalizing the fresh
    tail gives the same common package shape at any requested rank. -/

theorem packageAtPackage {S : V → Prop}
    (colored : Colored S g m a) (selected : S a)
    (ctx : PackageInputs S p d g e)
    (large : p + demand m ≤ n) :
    SystemF d e m (packageTy n) := by
  apply SystemF.gen
  exact packageAtTail colored selected (liftPackageInputs ctx)
    (.var rfl) large

structure SelectedPackageTerm {V : Type} (S : V → Prop)
    (d : List Kind) (g : List V) (e : List Ty) where
  term : Term
  label : V
  colored : Colored S g term label
  selected : S label

/-! A finite collection of pending low calls has one package rank.  This is
    the demand-driven step: the rank is chosen after seeing the actual
    argument syntax, and each request then uses the same binder declaration. -/
theorem finitePackageRank {S : V → Prop}
    (ctx : PackageInputs S p d g e)
    (xs : List (SelectedPackageTerm S d g e)) :
    ∃ n, ∀ q, q ∈ xs → SystemF d e q.term (packageTy n) := by
  apply Q046CofinalSpines.finiteCommonRung xs
    (fun q n => SystemF d e q.term (packageTy n))
  intro q hq
  refine ⟨p + demand q.term, ?_⟩
  intro n large
  exact packageAtPackage q.colored q.selected ctx (by omega)

/-! The requests may come from different local term and kind contexts.  This
    is the form needed when the same low package is consumed at several
    syntactic call sites. -/
structure PackageWitness {V : Type} (S : V → Prop) (p : Nat) where
  d : List Kind
  g : List V
  e : List Ty
  term : Term
  label : V
  colored : Colored S g term label
  selected : S label
  context : PackageInputs S p d g e

theorem finitePackageRankAtLeast {S : V → Prop} {p : Nat}
    (xs : List (PackageWitness S p)) (lower : Nat) :
    ∃ n, lower ≤ n ∧
      ∀ q, q ∈ xs → SystemF q.d q.e q.term (packageTy n) := by
  obtain ⟨base, all⟩ := Q046CofinalSpines.finiteCofinal xs
    (fun q n => SystemF q.d q.e q.term (packageTy n)) (by
      intro q hq
      refine ⟨p + demand q.term, ?_⟩
      intro n large
      exact packageAtPackage q.colored q.selected q.context (by omega))
  refine ⟨max lower base, by omega, ?_⟩
  intro q hq
  exact all (max lower base) (by omega) q hq

/-! A finite set of pending low calls can be solved together with the
    exceptional lambda itself.  The lambda keeps one declaration
    `packageTy p`; only its requested result rank is selected after the
    finite demands are known. -/
theorem exceptionalAtFiniteRank {S : V → Prop}
    (ctx : PackageInputs S p d g e)
    (selectedB : S b) (body : Colored S (a :: g) m b)
    (requests : List (PackageWitness S p)) (tail : Proper d t) :
    ∃ n,
      (∀ q, q ∈ requests → SystemF q.d q.e q.term (packageTy n)) ∧
      SystemF d e (.lam m) (.arr (packageTy p) (prefixTy n t)) := by
  obtain ⟨n, large, all⟩ := finitePackageRankAtLeast requests (p + demand m)
  exact ⟨n, all,
    exceptionalLambdaAtTail (a := a) (_c := b) selectedB body ctx tail large⟩

/-! The previous package theorems use one package for every selected
    declaration.  That is stronger than needed for an exceptional lambda and
    creates a fake self-demand.  Here only one distinguished declaration
    receives the package; every other selected declaration remains bottom. -/

def HybridInputs {V : Type} (S : V → Prop) (p j : Nat)
    (d : List Kind) (g : List V) (e : List Ty) : Prop :=
  ∀ (i : Nat) a, g[i]? = some a →
    ∃ t, e[i]? = some t ∧ Proper d t ∧
      (i = j → t = packageTy p) ∧ (i ≠ j → S a → t = spine 0)

private theorem spineRen (k : Nat) (r : Nat → Nat) :
    (spine k).rename r = spine k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [spine, Ty.rename, upRen, ih]

private theorem hybridExtend {S : V → Prop} {p j : Nat}
    (h : HybridInputs S p j d g e) (q : Proper d t)
    (ok : S a → t = spine 0) :
    HybridInputs S p (j + 1) d (a :: g) (t :: e) := by
  intro i b lookup
  cases i with
  | zero =>
      cases lookup
      refine ⟨t, rfl, q, ?_, ?_⟩
      omega
      intro _ yes
      exact ok yes
  | succ i =>
      obtain ⟨u, found, proper, special, selected⟩ := h i b lookup
      refine ⟨u, by simp [found], proper, ?_, ?_⟩
      · intro equal
        apply special
        omega
      · intro different yes
        exact selected (by omega) yes

private theorem hybridLift {S : V → Prop} {p j : Nat}
    (h : HybridInputs S p j d g e) :
    HybridInputs S p j (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i b lookup
  obtain ⟨t, found, proper, special, selected⟩ := h i b lookup
  refine ⟨t.rename Nat.succ, by simp [found],
    properRen proper (fun _ h => h), ?_, ?_⟩
  · intro equal
    rw [special equal, packageRen]
  · intro different yes
    rw [selected different yes, spineRen]

private theorem hybridSynthesize {S : V → Prop}
    (h : Colored S g m a) (ctx : HybridInputs S p j d g e) :
    ∃ t, Proper d t ∧ SystemF d e m t ∧
      (S a → ∃ n, SystemF d e m (spine n)) := by
  induction h generalizing d e j with
  | @var g i a loc =>
      obtain ⟨t, found, proper, special, selectedDecl⟩ := ctx i a loc
      refine ⟨t, proper, .var found proper, ?_⟩
      intro selected
      by_cases atSpecial : i = j
      · rw [special atSpecial] at found
        have opened := openPackage
          (.var found (properPackage p)) (pureSpine (d := d) 0)
        exact ⟨p, by simpa [prefixSpine] using opened⟩
      · rw [selectedDecl atSpecial selected] at found
        exact ⟨0, .var found (pureSpine (d := d) 0)⟩
  | @lam c a b _ body rule _ ih =>
      by_cases selected : S c
      · obtain ⟨outside, inside⟩ := rule selected
        have lifted := hybridLift ctx
        have bodyCtx := hybridExtend lifted (t := .var 0) (.var rfl)
          (fun bad => False.elim (outside bad))
        obtain ⟨_, _, typed, shape⟩ := ih bodyCtx (j := j + 1)
        obtain ⟨q, selectedBody⟩ := shape inside
        exact ⟨spine (q + 1), pureSpine _,
          .gen (.lam (.var rfl) selectedBody), fun _ =>
            ⟨q + 1, .gen (.lam (.var rfl) selectedBody)⟩⟩
      · have bodyCtx := hybridExtend (a := a) ctx (t := spine 0) (pureSpine 0)
          (fun _ => rfl)
        obtain ⟨t, proper, typed, _⟩ := ih bodyCtx (j := j + 1)
        exact ⟨.arr (spine 0) t, .arr (pureSpine 0) proper,
          .lam (pureSpine 0) typed, fun bad => False.elim (selected bad)⟩
  | @app c _ f u _ _ yes hf hu ihf ihu =>
      obtain ⟨_, _, fn, shape⟩ := ihf ctx
      obtain ⟨q, fSelected⟩ := shape yes
      obtain ⟨_, argProper, arg, _⟩ := ihu ctx
      exact ⟨spine (q - 1), pureSpine _, consume fSelected arg argProper,
        fun _ => ⟨q - 1, consume fSelected arg argProper⟩⟩

private theorem prefixAdd (p q : Nat) (t : Ty) :
    prefixTy p (prefixTy q t) = prefixTy (p + q) t := by
  induction p with
  | zero => simp [prefixTy]
  | succ p ih => simp [prefixTy, ih, Nat.succ_add]

private theorem properLift (h : Proper d t) :
    Proper (.star :: d) (t.rename Nat.succ) :=
  properRen h (fun _ h => h)

private theorem prefixPop {n : Nat}
    (f : SystemF d e m (prefixTy (n + 1) t))
    (u : SystemF d e b a) (arg : Proper d a) :
    SystemF d e (.app m b) (prefixTy n t) := by
  have openFn := SystemF.inst f arg
  simpa [prefixTy, instantiate, Ty.subst, tySR, tyIdentity] using openFn.app u

private theorem hybridAtTail {S : V → Prop}
    (h : Colored S g m a) (selected : S a)
    (ctx : HybridInputs S p j d g e) (tail : Proper d t)
    (large : p + demand m ≤ n) :
    SystemF d e m (prefixTy n t) := by
  induction h generalizing d e n t j with
  | @var g i a loc =>
      obtain ⟨u, found, proper, special, selectedDecl⟩ := ctx i a loc
      by_cases atSpecial : i = j
      · rw [special atSpecial] at found
        have opened := openPackage
          (.var found (properPackage p)) (properPrefix (n - p) tail)
        have sum : p + (n - p) = n := Nat.add_sub_of_le (by omega)
        simpa [prefixAdd, sum] using opened
      · rw [selectedDecl atSpecial selected] at found
        have opened := SystemF.inst
          (.var found (pureSpine (d := d) 0)) (properPrefix n tail)
        simpa [spine, instantiate, Ty.subst] using opened
  | @lam c a b _ body rule _ ih =>
      obtain ⟨outside, inside⟩ := rule selected
      simp [demand] at large
      cases n with
      | zero => omega
      | succ k =>
          have bound : p + demand body ≤ k := by omega
          have lifted := hybridLift ctx
          have bodyCtx := hybridExtend lifted (t := .var 0) (.var rfl)
            (fun bad => False.elim (outside bad))
          have typed := ih inside bodyCtx (properLift tail) bound
          exact .gen (.lam (.var rfl) (by simpa only [prefixRen] using typed))
  | @app c _ f u _ _ yes hf hu ihf ihu =>
      have bound : p + demand f ≤ n + 1 := by
        simp [demand] at large
        omega
      have fn := ihf yes ctx tail bound
      obtain ⟨_, argProper, arg, _⟩ := hybridSynthesize hu ctx
      exact prefixPop fn arg argProper

private theorem hybridHead {S : V → Prop} {p : Nat}
    (ctx : Inputs S d g e) :
    HybridInputs S p 0 d (a :: g) (packageTy p :: e) := by
  intro i b lookup
  cases i with
  | zero =>
      cases lookup
      refine ⟨packageTy p, rfl, properPackage p, ?_, ?_⟩
      · intro _
        rfl
      · intro impossible
        omega
  | succ i =>
      obtain ⟨t, found, proper, selected⟩ := ctx i b lookup
      refine ⟨t, by simp [found], proper, ?_, ?_⟩
      · intro impossible
        omega
      · intro _
        exact selected

/-! The exceptional binder can therefore use a package while all outer
    selected variables keep the ordinary bottom declaration. -/
theorem exceptionalHybridAtTail {S : V → Prop}
    (ctx : Inputs S d g e) (selectedB : S b)
    (body : Colored S (a :: g) m b) (tail : Proper d t)
    (large : p + demand m ≤ n) :
    SystemF d (packageTy p :: e) m (prefixTy n t) :=
  hybridAtTail body selectedB (hybridHead (a := a) ctx) tail large

theorem exceptionalHybridLambda {S : V → Prop}
    (ctx : Inputs S d g e) (selectedB : S b)
    (body : Colored S (a :: g) m b) (tail : Proper d t)
    (large : p + demand m ≤ n) :
    SystemF d e (.lam m)
      (.arr (packageTy p) (prefixTy n t)) :=
  .lam (properPackage p)
    (exceptionalHybridAtTail (a := a) ctx selectedB body tail large)

/-! Pending operand stacks make the high/low distinction operational. -/

def applyArgs : Term → List Term → Term
  | m, [] => m
  | m, u :: us => applyArgs (.app m u) us

inductive TypedArgs (d : List Kind) (e : List Ty) : List Term → Prop where
  | nil : TypedArgs d e []
  | cons {u : Term} {a : Ty} {us : List Term} :
      Proper d a → SystemF d e u a → TypedArgs d e us →
      TypedArgs d e (u :: us)

theorem consumeArgs {d : List Kind} {e : List Ty} {m : Term} {n : Nat}
    (args : List Term) (typed : TypedArgs d e args)
    (head : SystemF d e m (spine (args.length + n))) :
    SystemF d e (applyArgs m args) (spine n) := by
  induction typed generalizing m n with
  | nil => simpa [applyArgs] using head
  | @cons u a us argProper argTyped tail ih =>
      have aligned : SystemF d e m (spine (us.length + n + 1)) := by
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using head
      have popped := consume aligned argTyped argProper
      have rest : SystemF d e (applyArgs (.app m u) us) (spine n) := by
        apply ih
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using popped
      simpa [applyArgs] using rest

theorem bottomVariableArgs {d : List Kind} {e : List Ty}
    {i : Nat} {args : List Term} (found : e[i]? = some (spine 0))
    (typed : TypedArgs d e args) (n : Nat) :
    SystemF d e (applyArgs (.var i) args) (spine n) := by
  have head : SystemF d e (.var i) (spine (args.length + n)) := by
    have raw := SystemF.var found (pureSpine (d := d) 0)
    simpa [spine, instantiate, Ty.subst] using
      (SystemF.inst raw (pureSpine (d := d) (args.length + n)))
  exact consumeArgs args typed head

theorem packageVariableArgs {d : List Kind} {e : List Ty}
    {i : Nat} {p : Nat} {args : List Term}
    (found : e[i]? = some (packageTy p)) (typed : TypedArgs d e args)
    (n : Nat) (large : p ≤ args.length + n) :
    SystemF d e (applyArgs (.var i) args) (spine n) := by
  have opened := openPackage
    (.var found (properPackage p))
    (pureSpine (d := d) (args.length + n - p))
  have head : SystemF d e (.var i) (spine (args.length + n)) := by
    simpa [prefixSpine, Nat.sub_add_cancel large] using opened
  exact consumeArgs args typed head

namespace Control

private abbrev allLabels : Bool → Prop := fun _ => True
private def body : Term := .app (.var 0) (.var 0)

private theorem bodyColored :
    Colored allLabels [true] body true := by
  exact .app trivial (.var rfl) (.var rfl)

private theorem emptyInputs :
    Inputs allLabels [] [] [] := by
  intro i a lookup
  simp at lookup

theorem repeatedExceptionalBinder :
    SystemF [] [] (.lam body)
      (.arr (packageTy 0) (spine 0)) := by
  have typed := exceptionalHybridLambda (S := allLabels) (p := 0)
    (a := true) (b := true) (n := 0) emptyInputs trivial bodyColored
    (t := spine 0) (pureSpine (d := []) 0) (by simp [demand, body])
  simpa [body, packageTy, prefixTy] using typed

end Control
