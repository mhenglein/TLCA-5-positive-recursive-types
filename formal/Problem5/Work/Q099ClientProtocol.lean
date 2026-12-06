import Problem5.Work.Q091OpenMarked
import Problem5.Work.Q081FiniteArguments
import Problem5.Work.Q078UnaryPackage

namespace Problem5.Work.Q099ClientProtocol

open Omega Q043ConsumerSets Q048OpenTails
open Q006Confluence (tyRR tyRS tySR tyIdentity)
open Q062SpineReplay (apps)
open Q078PackageInterface (PackageCaller)
open Q078UnaryPackage (callerScheme prefixAdd)

/-- A finite client protocol for one shared supplier declaration.

`package n` is the terminal package.  `skip` consumes one ordinary client
input.  `constrained D` consumes a package at a polymorphic input of depth
`D`; the residual protocol does not depend on the chosen constructor type. -/
inductive Protocol where
  | package (n : Nat)
  | skip (tail : Protocol)
  | constrained (D : Nat) (tail : Protocol)
  deriving DecidableEq, Repr

namespace Protocol

/-- The strict System F type represented by a protocol. -/
def ty : Protocol → Ty
  | .package n => packageTy n
  | .skip tail => prefixTy 1 tail.ty
  | .constrained D tail =>
      .all .star (.arr (prefixTy D (.var 0)) (tail.ty.rename Nat.succ))

theorem prefixSub (n : Nat) (t : Ty) (s : Nat → Ty) :
    (prefixTy n t).subst s = prefixTy n (t.subst s) := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
      simp only [prefixTy, Ty.subst, liftSub, tySR, ← ih t s, tyRS]

theorem prefixRenameClosed (n : Nat) (r : Nat → Nat) :
    (prefixTy n (.var 0)).rename (upRen r) = prefixTy n (.var 0) := by
  rw [Q048OpenTails.prefixRen]
  rfl

theorem prefixSubstClosed (n : Nat) (s : Nat → Ty) :
    (prefixTy n (.var 0)).subst (liftSub s) = prefixTy n (.var 0) := by
  rw [prefixSub]
  rfl

theorem tyRenameClosed : ∀ p : Protocol, ∀ r : Nat → Nat,
    (p.ty).rename r = p.ty
  | .package n, r => by
      simp only [ty, packageTy, Ty.rename]
      rw [Q048OpenTails.prefixRen]
      simp [Ty.rename, upRen]
  | .skip tail, r => by
      rw [ty, Q048OpenTails.prefixRen]
      rw [tyRenameClosed tail]
  | .constrained D tail, r => by
      simp only [ty, Ty.rename]
      rw [Q048OpenTails.prefixRen]
      simp [Ty.rename, upRen]
      rw [tyRR]
      exact (tyRenameClosed tail (fun i => upRen r (i+1))).trans
        (tyRenameClosed tail Nat.succ).symm

theorem tySubstClosed : ∀ p : Protocol, ∀ s : Nat → Ty,
    (p.ty).subst s = p.ty
  | .package n, s => by
      simp only [ty, packageTy, Ty.subst]
      rw [prefixSub]
      rfl
  | .skip tail, s => by
      rw [ty, prefixSub]
      rw [tySubstClosed tail]
  | .constrained D tail, s => by
      simp only [ty, Ty.subst]
      rw [prefixSubstClosed]
      apply congrArg (fun x : Ty =>
        Ty.all Omega.Kind.star (Ty.arr (prefixTy D (.var 0)) x))
      rw [tySR, tyRenameClosed tail Nat.succ]
      exact tySubstClosed tail _

theorem proper : ∀ {d : List Kind} (p : Protocol), Proper d p.ty
  | d, .package n => properPackage n
  | d, .skip tail => by
      simpa [ty] using properPrefix 1 (proper tail)
  | d, .constrained D tail => by
      apply Proper.all
      apply Proper.arr
      · exact properPrefix D (.var rfl)
      · exact properRen (proper tail) (fun _ h => h)

theorem skipInstantiate (p : Protocol) (a : Ty) :
    instantiate (.arr (.var 0) (p.ty.rename Nat.succ)) a = .arr a p.ty := by
  rw [tyRenameClosed p Nat.succ]
  simp only [instantiate, Ty.subst]
  rw [tySubstClosed p]

theorem constrainedInstantiate (D : Nat) (p : Protocol) (r : Ty) :
    instantiate (.arr (prefixTy D (.var 0)) (p.ty.rename Nat.succ)) r =
      .arr (prefixTy D r) p.ty := by
  simp only [instantiate, Ty.subst]
  rw [prefixSub]
  congr 1
  rw [tySR]
  exact tySubstClosed p _

end Protocol

theorem skipStep {d : List Kind} {e : List Ty} {f u : Term} {a : Ty}
    {p : Protocol} (hf : SystemF d e f (Protocol.ty (.skip p)))
    (hu : SystemF d e u a) (pa : Proper d a) :
    SystemF d e (.app f u) (Protocol.ty p) := by
  have fn := SystemF.inst hf pa
  have fn' : SystemF d e f (.arr a p.ty) := by
    have fn0 : SystemF d e f
        (instantiate (.arr (.var 0) (p.ty.rename Nat.succ)) a) := by
      simpa [Protocol.ty, prefixTy] using fn
    rw [Protocol.skipInstantiate p a] at fn0
    exact fn0
  exact fn'.app hu

theorem constrainedStep {d : List Kind} {e : List Ty} {f u : Term}
    {p : Protocol} (D n : Nat)
    (hf : SystemF d e f (Protocol.ty (.constrained D p)))
    (hu : SystemF d e u (packageTy n)) :
    SystemF d e (.app f u) (Protocol.ty p) := by
  by_cases small : n < D
  · have remain : n + (D - n) = D := by omega
    have base : Proper d (packageTy 0) := properPackage 0
    have fn := SystemF.inst hf base
    have arg := openPackage hu (properPrefix (D - n) base)
    have arg' : SystemF d e u (prefixTy D (packageTy 0)) := by
      simpa [prefixAdd, remain] using arg
    have fn' : SystemF d e f (.arr (prefixTy D (packageTy 0)) p.ty) := by
      simpa [Protocol.ty, Protocol.constrainedInstantiate] using fn
    exact fn'.app arg'
  · have large : D ≤ n := by omega
    have remain : D + (n - D) = n := by omega
    let r : Ty := prefixTy (n - D) (packageTy 0)
    have rp : Proper d r := by
      dsimp [r]
      exact properPrefix (n - D) (properPackage 0)
    have fn := SystemF.inst hf rp
    have arg := openPackage hu (properPackage 0)
    have arg' : SystemF d e u (prefixTy D r) := by
      simpa [r, prefixAdd, remain] using arg
    have fn' : SystemF d e f (.arr (prefixTy D r) p.ty) := by
      simpa [Protocol.ty, Protocol.constrainedInstantiate] using fn
    exact fn'.app arg'

/-- A protocol may skip only when a later constrained input remains.  Trailing
    ordinary applications are handled by `packageTail` instead. -/
inductive HasConstraint : Protocol → Prop where
  | here (D : Nat) (tail : Protocol) : HasConstraint (.constrained D tail)
  | skip {tail : Protocol} : HasConstraint tail → HasConstraint (.skip tail)

/-- A finite sequence of client inputs, with low selected operands marked by
    `low`.  The final protocol is the residual declaration after the sequence. -/
inductive Trace (low : Term → Prop) : Protocol → List Term → Protocol → Prop where
  | done {p : Protocol} : Trace low p [] p
  | skip {p : Protocol} {u : Term} {us : List Term} {q : Protocol}
      (later : HasConstraint p) (tail : Trace low p us q) :
      Trace low (.skip p) (u :: us) q
  | constrained {D : Nat} {p : Protocol} {u : Term} {us : List Term} {q : Protocol}
      (marked : low u) (tail : Trace low p us q) :
      Trace low (.constrained D p) (u :: us) q

/-- A small witness that the protocol language and trace relation support
    repeated constrained inputs.  The same constructor scales to any finite
    number of constrained steps. -/
def twoConstrained (D : Nat) : Protocol :=
  .constrained D (.constrained D (.package 0))

theorem twoConstrainedTrace {low : Term → Prop} {D : Nat} {u₁ u₂ : Term}
    (h₁ : low u₁) (h₂ : low u₂) :
    Trace low (twoConstrained D) [u₁, u₂] (.package 0) := by
  exact .constrained h₁ (.constrained h₂ .done)

theorem replay {low : Term → Prop} {d : List Kind} {e : List Ty}
    {f : Term} {p q : Protocol} {us : List Term}
    (source : Trace low p us q)
    (head : SystemF d e f p.ty)
    (ordinary : ∀ {u : Term}, u ∈ us →
      ∃ a, Proper d a ∧ SystemF d e u a)
    (constrained : ∀ {u : Term}, low u →
      ∃ n, SystemF d e u (packageTy n)) :
    ∃ t, Proper d t ∧ SystemF d e (apps f us) q.ty := by
  induction source generalizing f with
  | done => exact ⟨q.ty, Protocol.proper q, head⟩
  | @skip p u us q later tail ih =>
      obtain ⟨a,pa,hu⟩ := ordinary (u := u) (by simp)
      apply ih (f := .app f u) (skipStep head hu pa)
      intro v hv
      exact ordinary (u := v) (by simp [hv])
  | @constrained D p u us q marked tail ih =>
      obtain ⟨n,hu⟩ := constrained (u := u) marked
      apply ih (f := .app f u) (constrainedStep D n head hu)
      intro v hv
      exact ordinary (u := v) (by simp [hv])

private theorem packageStep {d : List Kind} {e : List Ty}
    {f u : Term} {t : Ty} {n : Nat}
    (head : SystemF d e f (packageTy n))
    (arg : SystemF d e u t) (proper : Proper d t) :
    ∃ j, SystemF d e (.app f u) (packageTy j) := by
  cases n with
  | zero =>
      exact ⟨0, (openPackage head (.arr proper (properPackage 0))).app arg⟩
  | succ n =>
      refine ⟨n, .gen ?_⟩
      have lifted := Q062SpineReplay.liftGen head
      rw [Q062OneConflict.packageRen] at lifted
      have opened := openPackage lifted (t := Ty.var 0)
        (.var rfl)
      have properArg : Proper (.star :: d) (t.rename Nat.succ) :=
        Q043ConsumerSets.properRen proper (r := Nat.succ) (fun _ h => h)
      have applied := (SystemF.inst opened properArg).app
        (Q062SpineReplay.liftGen arg)
      simpa [prefixTy, instantiate, Ty.subst, tySR, tyIdentity] using applied

theorem packageTail {d : List Kind} {e : List Ty}
    {f : Term} {n : Nat} (head : SystemF d e f (packageTy n))
    (us : List Term)
    (ordinary : ∀ {u : Term}, u ∈ us →
      ∃ a, Proper d a ∧ SystemF d e u a) :
    ∃ j, SystemF d e (apps f us) (packageTy j) := by
  induction us generalizing f n with
  | nil => exact ⟨n, head⟩
  | cons u us ih =>
      obtain ⟨a,pa,hu⟩ := ordinary (u := u) (by simp)
      obtain ⟨j,hj⟩ := packageStep head hu pa
      apply ih (f := .app f u) (n := j) hj
      intro v hv
      exact ordinary (u := v) (by simp [hv])

theorem replayThenPackage {low : Term → Prop} {d : List Kind} {e : List Ty}
    {f : Term} {p : Protocol} {us tail : List Term} {n : Nat}
    (source : Trace low p us (.package n))
    (head : SystemF d e f p.ty)
    (ordinary : ∀ {u : Term}, u ∈ us ++ tail →
      ∃ a, Proper d a ∧ SystemF d e u a)
    (constrained : ∀ {u : Term}, low u →
      ∃ n, SystemF d e u (packageTy n)) :
    ∃ j, SystemF d e (apps f (us ++ tail)) (packageTy j) := by
  obtain ⟨_,_,typedPrefix⟩ := replay source head
    (fun hv => ordinary (u := _) (by simp [hv])) constrained
  obtain ⟨j,suffix⟩ := packageTail typedPrefix tail (fun hv =>
    ordinary (u := _) (by simp [hv]))
  refine ⟨j,?_⟩
  simpa [Q062SpineReplay.apps_append] using suffix

end Problem5.Work.Q099ClientProtocol
