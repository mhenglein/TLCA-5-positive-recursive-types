import Problem5.Work.Q109UnequalGaps
import Problem5.Work.Q026Telescope

namespace Problem5.Work.Q109EndpointBounds

open Omega Q103JointFamily Q109GapSpines
open Q006Confluence (arrInjective arrNotAll allNotArr allBinderKind)
open Q020Spine (BetaNormal arrowSpine normalArrView normalAllView)
open Q026Telescope (telescope liftN)

/-- At least n arrows along the result, allowing outer universals and conversion.
    The rest of the type is completely unconstrained. -/
inductive Prefix : Nat → Ty → Prop where
  | zero : Prefix 0 t
  | arr : Prefix n b → Prefix (n+1) (.arr a b)
  | all : Prefix n b → Prefix n (.all k b)
  | conv : Prefix n t → Conv t u → Prefix n u

theorem prefixOf (h : Spine b fixed t n) : Prefix n t := by
  induction h with
  | head => exact .zero
  | arr _ ih => exact .arr ih
  | all _ ih => exact .all ih
  | conv _ cv ih => exact .conv ih cv

theorem Prefix.sub (h : Prefix n t) (σ : Nat → Ty) : Prefix n (t.subst σ) := by
  induction h generalizing σ with
  | zero => exact .zero
  | arr _ ih => exact .arr (ih σ)
  | all _ ih => exact .all (ih _)
  | conv _ cv ih => exact .conv (ih σ) (Q001Basis.convSub cv σ)

private theorem Prefix.lift (h : Prefix n t) : Prefix n (t.rename Nat.succ) := by
  simpa only [Q023Normalization.substVarRename] using h.sub (fun i => .var (i+1))

private theorem Prefix.body (h : Prefix n t) (cv : Conv t (.all k b)) : Prefix n b := by
  induction h with
  | zero => exact .zero
  | arr => exact (arrNotAll cv).elim
  | all h _ => exact .conv h (allBinderKind cv).2
  | conv _ e ih => exact ih (e.trans cv)

private theorem Prefix.inst (h : Prefix n (.all k b)) (x : Ty) : Prefix n (instantiate b x) :=
  (h.body .refl).sub _

private theorem Prefix.normal (h : Prefix n t) (nf : BetaNormal v) (cv : Conv t v) :
    n ≤ arrowSpine v := by
  induction h generalizing v with
  | zero => omega
  | arr _ ih =>
    obtain ⟨a,b,rfl,_,e⟩ := normalArrView nf cv.sym
    cases nf with | arr _ nb => exact Nat.succ_le_succ (ih nb e)
  | all _ ih =>
    obtain ⟨b,rfl,e⟩ := normalAllView nf cv.sym
    cases nf with | all nb => exact ih (v := b) nb e
  | conv _ e ih => exact ih nf (e.trans cv)

theorem compareBounds (lo : Prefix n t) (exactCount : Spine b fixed t k)
    (proper : HasKind d t .star) : n ≤ k := by
  obtain ⟨v,nf,cv⟩ := Q023Normalization.normalizeKind proper
  rw [← exactCount.normalCount nf cv]
  exact lo.normal nf cv

/-- An exact input may end at a variable bound inside it. An exact output
    must retain an ambient head through subsequent uses of its result. -/
inductive Bound (bound : Bool) : Bool → (Nat → Prop) → Ty → Nat → Prop where
  | known : Spine bound fixed t n → Bound bound true fixed t n
  | lower : Prefix n t → Bound bound false fixed t n

private theorem Bound.sub (h : Bound b precise fixed t n)
    (keep : ∀ i, fixed i → Head fixed' (σ i)) : Bound b precise fixed' (t.subst σ) n := by
  cases h with
  | known h => exact .known (h.sub keep)
  | lower h => exact .lower (h.sub σ)

private theorem Bound.minimum (h : Bound b precise fixed t n) : Prefix n t := by
  cases h with
  | known h => exact prefixOf h
  | lower h => exact h

private theorem Bound.spine (h : Bound b true fixed t n) : Spine b fixed t n := by
  cases h with | known h => exact h

private theorem Bound.convert (h : Bound b precise fixed t n) (cv : Conv t u) :
    Bound b precise fixed u n := by
  cases h with
  | known h => exact .known (.conv h cv)
  | lower h => exact .lower (.conv h cv)

private theorem Bound.arrow (h : Bound false p fixed t n) : Bound false p fixed (.arr a t) (n+1) := by
  cases h with
  | known h => exact .known (.arr h)
  | lower h => exact .lower (.arr h)

private theorem Bound.gen (h : Bound false p (extend false fixed) t n) :
    Bound false p fixed (.all k t) n := by
  cases h with
  | known h => exact .known (.all h)
  | lower h => exact .lower (.all h)

private theorem Bound.inst (h : Bound false p fixed (.all k b) n) (x : Ty) :
    Bound false p fixed (instantiate b x) n := by
  cases h with
  | known h => exact .known (h.inst x)
  | lower h => exact .lower (h.inst x)

inductive Frames (input output : Bool) (s t : Nat) : (Nat → Prop) → Ty → Prop where
  | arr : Bound true input fixed a s → Bound false output fixed b t →
      Frames input output s t fixed (.arr a b)
  | all : Frames input output s t (extend false fixed) b → Frames input output s t fixed (.all k b)
  | conv : Frames input output s t fixed y → Conv y z → Frames input output s t fixed z

private theorem Frames.sub (h : Frames input output s t fixed y)
    (keep : ∀ i, fixed i → Head fixed' (σ i)) : Frames input output s t fixed' (y.subst σ) := by
  induction h generalizing fixed' σ with
  | arr a b => exact .arr (a.sub keep) (b.sub keep)
  | all _ ih =>
    apply Frames.all
    apply ih
    intro i hi
    cases i with
    | zero => contradiction
    | succ i =>
      have renHead {z} (hh : Head fixed' z) : Head (extend false fixed') (z.rename Nat.succ) := by
        induction hh with
        | var good => exact .var good
        | app _ ih => exact .app ih
      exact renHead (keep i hi)
  | conv _ cv ih => exact .conv (ih keep) (Q001Basis.convSub cv _)

private theorem Frames.lift (h : Frames input output s t fixed y) :
    Frames input output s t (extend false fixed) (y.rename Nat.succ) := by
  simpa only [Q023Normalization.substVarRename] using
    h.sub (σ := fun i => .var (i+1)) (fun _ hi => Head.var hi)

private theorem Frames.body (h : Frames input output s t fixed y) (cv : Conv y (.all k b)) :
    Frames input output s t (extend false fixed) b := by
  induction h with
  | arr => exact False.elim (arrNotAll cv)
  | all h _ => exact .conv h (allBinderKind cv).2
  | conv _ e ih => exact ih (e.trans cv)

private theorem Frames.inst (h : Frames input output s t fixed (.all k b)) (x : Ty) :
    Frames input output s t fixed (instantiate b x) := by
  apply (h.body .refl).sub
  intro i hi
  cases i with
  | zero => contradiction
  | succ i => exact .var hi

private theorem Frames.endpoints (h : Frames input output s t fixed y) (cv : Conv y (.arr a b)) :
    Bound true input fixed a s ∧ Bound false output fixed b t := by
  induction h with
  | arr u v =>
    obtain ⟨ca,cb⟩ := arrInjective cv
    exact ⟨u.convert ca,v.convert cb⟩
  | all => exact False.elim (allNotArr cv)
  | conv _ e ih => exact ih (e.trans cv)

private theorem variableAt (ht : HasType d g m a) (eq : m = .var i)
    (hit : g[i]? = some y) (entry : Frames input output s t fixed y) :
    Frames input output s t fixed a := by
  induction ht generalizing y fixed with
  | var loc _ => cases eq; cases loc.symm.trans hit; exact entry
  | lam | app => cases eq
  | gen _ ih => exact .all (ih eq (by simp [hit]) entry.lift)
  | inst _ _ ih => exact (ih eq hit entry).inst _
  | conv _ cv _ ih => exact .conv (ih eq hit entry) cv

private theorem outputBound (ht : HasType d g m a) (out : Output i n m)
    (hit : g[i]? = some y) (entry : Frames input output s t fixed y) :
    Bound false output fixed a (t+n) := by
  induction ht generalizing i n y fixed with
  | var => cases out
  | lam _ _ ih => cases out with | binder inner => exact (ih inner hit entry).arrow
  | app f _ _ _ => cases out with | call => exact ((variableAt f rfl hit entry).endpoints .refl).2
  | gen _ ih => exact (ih out (by simp [hit]) entry.lift).gen
  | inst _ _ ih => exact (ih out hit entry).inst _
  | conv _ cv _ ih => exact (ih out hit entry).convert cv

/-- A precise input bounds the preceding output from above. A precise
    output bounds the next input from above. Both assertions survive generic
    constructor binders, term lambdas and the actual application's conversions. -/
theorem gapBounds (ht : HasType d g m a) (gap : Gap i n m)
    (hit : g[i]? = some y) (entry : Frames input output s t fixed y) :
    (input = true → t+n ≤ s) ∧ (output = true → s ≤ t+n) := by
  induction ht generalizing i n y fixed with
  | var => cases gap
  | lam _ _ ih => cases gap with | binder inner => exact ih inner hit entry
  | app f x ihf ihx =>
    cases gap with
    | use out =>
      have a := ((variableAt f rfl hit entry).endpoints .refl).1
      have b := outputBound x out hit entry
      have kp := Q012.resultKind x
      exact ⟨fun eq => compareBounds b.minimum (eq ▸ a).spine kp,
             fun eq => compareBounds a.minimum (eq ▸ b).spine kp⟩
    | fn inner => exact ihf inner hit entry
    | arg inner => exact ihx inner hit entry
  | gen _ ih => exact ih gap (by simp [hit]) entry.lift
  | inst _ _ ih | conv _ _ _ ih => exact ih gap hit entry

private theorem prefixSeed (ht : HasType d g m t) (shape : Q104RigidReserve.SeedShape i 0 v m)
    (hit : g[i]? = some a) (src : Prefix s a) : Prefix (v+s) t := by
  induction ht generalizing i a v with
  | var loc _ =>
    cases shape with | seed calls => cases calls; cases loc.symm.trans hit; simpa using src
  | lam _ _ ih =>
    cases shape with
    | seed calls => cases calls
    | binder inner => simpa only [Nat.succ_add] using Prefix.arr (ih inner hit src)
  | app _ _ _ _ => cases shape with | seed calls => cases calls
  | gen _ ih => exact .all (ih shape (by simp [hit]) src.lift)
  | inst _ _ ih => exact (ih shape hit src).inst _
  | conv _ e _ ih => exact .conv (ih shape hit src) e

/-- Returning the argument under extra lambdas preserves its minimum number of arrows. -/
theorem seedMinimum (ht : HasType d g (.lam body) (.arr a b)) (good : Q015Reduction.Good d g)
    (shape : Q104RigidReserve.SeedShape 0 0 extra body) (src : Prefix s a) : Prefix (extra+s) b :=
  prefixSeed (Q027NormalTest.lambdaBody ht good) shape rfl src

/-- The projection K returns its first argument below one new lambda. -/
theorem pushMinimum (ht : HasType d g Term.kestrel (.arr a b)) (good : Q015Reduction.Good d g)
    (src : Prefix s a) : Prefix (s+1) b := by
  have body := Q027NormalTest.lambdaBody ht good
  have shape : Q104RigidReserve.SeedShape 0 0 1 (.lam (.var 1)) := .binder (.seed .start)
  simpa only [Nat.add_comm 1 s] using prefixSeed body shape rfl src

theorem peelHeight (ht : HasType d g (.lam (.app (.var 0) u)) (.arr a b)) (good : Q015Reduction.Good d g)
    (src : Spine false fixed a s) : ∃ n, n+1=s ∧ Spine false fixed b n := by
  have body := Q027NormalTest.lambdaBody ht good
  obtain ⟨n,len,h⟩ := callBound body (Calls.arg Calls.start) rfl src
  exact ⟨n,by omega,h⟩

end Problem5.Work.Q109EndpointBounds
