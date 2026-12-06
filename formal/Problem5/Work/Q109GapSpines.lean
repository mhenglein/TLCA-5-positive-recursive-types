import Problem5.Work.Q104RigidReserve

namespace Problem5.Work.Q109GapSpines

open Omega Q103JointFamily
open Q104RigidReserve (SeedShape)
open Q006Confluence (arrInjective arrNotAll allNotArr allBinderKind)

/-- A seed supplies the terminal head of every possible result type, also
    when intermediate declarations have universal quantifiers. -/
theorem seedResult (ht : HasType d g m t) (shape : SeedShape i u v m)
    (hit : g[i]? = some a) (source : Spine false fixed a s) :
    ∃ b, s = u+b ∧ Spine false fixed t (v+b) := by
  induction ht generalizing i a fixed s u v with
  | var loc k =>
    cases shape with
    | seed calls =>
      obtain ⟨b,len,h⟩ := callBound (.var loc k) calls hit source
      exact ⟨b,len.symm,by simpa using h⟩
  | lam _ body ih =>
    cases shape with
    | seed calls => cases calls
    | binder inner =>
      obtain ⟨b,e,h⟩ := ih inner (by simpa only [List.getElem?_cons_succ] using hit) source
      exact ⟨b,e,by simpa [Nat.succ_add] using Spine.arr h⟩
  | app f x _ _ =>
    cases shape with
    | seed calls =>
      obtain ⟨b,len,h⟩ := callBound (.app f x) calls hit source
      exact ⟨b,len.symm,by simpa using h⟩
  | gen _ ih =>
    obtain ⟨b,e,h⟩ := ih shape (by simp [hit]) source.lift
    exact ⟨b,e,.all h⟩
  | inst _ k ih =>
    obtain ⟨b,e,h⟩ := ih shape hit source
    exact ⟨b,e,h.inst _⟩
  | conv _ cv _ ih =>
    obtain ⟨b,e,h⟩ := ih shape hit source
    exact ⟨b,e,.conv h cv⟩

theorem sameHeight (a : Spine p f t s) (b : Spine q e t n) (kt : HasKind d t .star) : s=n := by
  obtain ⟨v,norm,cv⟩ := Q023Normalization.normalizeKind kt
  exact (a.normalCount norm cv).symm.trans (b.normalCount norm cv)

/-- Outer universal parameters may affect any part of the arguments except
    the marked rightmost heads that fix the two arrow counts. -/
inductive Interface (s t : Nat) : (Nat → Prop) → Ty → Prop where
  | arr : Spine false fixed a s → Spine false fixed b t → Interface s t fixed (.arr a b)
  | all : Interface s t (extend false fixed) b → Interface s t fixed (.all k b)
  | conv : Interface s t fixed y → Conv y z → Interface s t fixed z

private theorem Interface.sub (h : Interface s t fixed y)
    (keep : ∀ i, fixed i → Head fixed' (σ i)) : Interface s t fixed' (y.subst σ) := by
  induction h generalizing fixed' σ with
  | arr a b => exact .arr (a.sub keep) (b.sub keep)
  | all _ ih =>
    apply Interface.all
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

private theorem Interface.lift (h : Interface s t fixed y) :
    Interface s t (extend false fixed) (y.rename Nat.succ) := by
  simpa only [Q023Normalization.substVarRename] using
    h.sub (σ := fun i => .var (i+1)) (fun _ hi => Head.var hi)

private theorem Interface.body (h : Interface s t fixed y) (cv : Conv y (.all k b)) :
    Interface s t (extend false fixed) b := by
  induction h with
  | arr => exact False.elim (arrNotAll cv)
  | all h _ => exact .conv h (allBinderKind cv).2
  | conv _ e ih => exact ih (e.trans cv)

private theorem Interface.inst (h : Interface s t fixed (.all k b)) (x : Ty) :
    Interface s t fixed (instantiate b x) := by
  apply (h.body .refl).sub
  intro i hi
  cases i with
  | zero => contradiction
  | succ i => exact .var hi

private theorem Interface.endpoints (h : Interface s t fixed y) (cv : Conv y (.arr a b)) :
    Spine false fixed a s ∧ Spine false fixed b t := by
  induction h with
  | arr u v =>
    obtain ⟨ca,cb⟩ := arrInjective cv
    exact ⟨.conv u ca,.conv v cb⟩
  | all => exact False.elim (allNotArr cv)
  | conv _ e ih => exact ih (e.trans cv)

private theorem variableAt (ht : HasType d g m a) (eq : m = .var i)
    (hit : g[i]? = some y) (entry : Interface s t fixed y) : Interface s t fixed a := by
  induction ht generalizing y fixed with
  | var loc _ => cases eq; cases loc.symm.trans hit; exact entry
  | lam | app => cases eq
  | gen _ ih => exact .all (ih eq (by simp [hit]) entry.lift)
  | inst _ _ ih => exact (ih eq hit entry).inst _
  | conv _ cv _ ih => exact .conv (ih eq hit entry) cv

/-- A completed application of a designated operator under n leading lambdas. -/
inductive Output : Nat → Nat → Term → Prop where
  | call : Output i 0 (.app (.var i) arg)
  | binder : Output (i+1) n b → Output i (n+1) (.lam b)

private theorem outputHeight (ht : HasType d g m a) (out : Output i n m)
    (hit : g[i]? = some y) (entry : Interface s t fixed y) :
    Spine false fixed a (t+n) := by
  induction ht generalizing i n y fixed with
  | var => cases out
  | lam _ _ ih => cases out with | binder inner => exact .arr (ih inner hit entry)
  | app f _ _ _ => cases out with | call => exact ((variableAt f rfl hit entry).endpoints .refl).2
  | gen _ ih => exact .all (ih out (by simp [hit]) entry.lift)
  | inst _ _ ih => exact (ih out hit entry).inst _
  | conv _ cv _ ih => exact .conv (ih out hit entry) cv

/-- Somewhere in the actual raw term an application of the operator consumes
    an output of the same operator with n extra leading lambdas. -/
inductive Gap : Nat → Nat → Term → Prop where
  | use : Output i n arg → Gap i n (.app (.var i) arg)
  | binder : Gap (i+1) n b → Gap i n (.lam b)
  | fn : Gap i n f → Gap i n (.app f x)
  | arg : Gap i n x → Gap i n (.app f x)

theorem gapHeight (ht : HasType d g m a) (gap : Gap i n m)
    (hit : g[i]? = some y) (entry : Interface s t fixed y) : s=t+n := by
  induction ht generalizing i n y fixed with
  | var => cases gap
  | lam _ _ ih => cases gap with | binder inner => exact ih inner hit entry
  | app f x ihf ihx =>
    cases gap with
    | use out =>
      have input := ((variableAt f rfl hit entry).endpoints .refl).1
      exact sameHeight input (outputHeight x out hit entry) (Q012.resultKind x)
    | fn inner => exact ihf inner hit entry
    | arg inner => exact ihx inner hit entry
  | gen _ ih => exact ih gap (by simp [hit]) entry.lift
  | inst _ _ ih | conv _ _ _ ih => exact ih gap hit entry

theorem equalGaps (ht : HasType d g m a) (one : Gap i n m) (two : Gap i l m)
    (hit : g[i]? = some y) (entry : Interface s t fixed y) : n=l := by
  have first := gapHeight ht one hit entry
  have second := gapHeight ht two hit entry
  omega

end Problem5.Work.Q109GapSpines
