import Problem5.Work.Q104RigidReserve

namespace Problem5.Work.Q104SeedSubterms

open Omega Q103JointFamily Q104RigidReserve Q013

/-- One occurrence of the designated variable supplies a spine of length u.
    Extra binders may occur anywhere on the path to that occurrence. -/
inductive Contains : Nat → Nat → Term → Prop where
  | here : Calls i u m → Contains i u m
  | binder : Contains (i+1) u m → Contains i u (.lam m)
  | fn : Contains i u f → Contains i u (.app f a)
  | arg : Contains i u a → Contains i u (.app f a)

private theorem callsRen (h : Calls i u m) (r : Nat → Nat) :
    Calls (r i) u (renameTerm r m) := by
  induction h with
  | start => exact .start
  | arg _ ih => exact .arg ih

theorem Contains.rename (h : Contains i u m) (r : Nat → Nat) :
    Contains (r i) u (renameTerm r m) := by
  induction h generalizing r with
  | here c => exact .here (callsRen c r)
  | binder _ ih => exact .binder (ih (upRen r))
  | fn _ ih => exact .fn (ih r)
  | arg _ ih => exact .arg (ih r)

theorem ofSeedShape (h : SeedShape i u v m) : Contains i u m := by
  induction h with
  | seed calls => exact .here calls
  | binder _ ih => exact .binder ih

private theorem lifted (budget : Spine false fixed a s) :
    Spine false (extend false fixed) (a.rename Nat.succ) s := by
  simpa only [Q023Normalization.substVarRename] using budget.sub (s := fun i => .var (i+1))
    (fun _ h => Head.var (show extend false fixed (_+1) from h))

private theorem boundHere (typed : HasType d g m t) (calls : Calls i u m)
    (loc : g[i]? = some a) (budget : Spine false fixed a s) : u ≤ s := by
  obtain ⟨_,eq,_⟩ := callBound typed calls loc budget
  omega

/-- The arity bound survives every term binder and any intermediate
    constructor quantification, including inside later-erased operands. -/
theorem bound (typed : HasType d g m t) (part : Contains i u m)
    (loc : g[i]? = some a) (budget : Spine false fixed a s) : u ≤ s := by
  induction typed generalizing i a fixed with
  | var entry proper =>
    cases part with
    | here c => exact boundHere (.var entry proper) c loc budget
  | lam proper body ih =>
    cases part with
    | here c => cases c
    | binder c => exact ih c loc budget
  | app fn arg ihf ihu =>
    cases part with
    | here c => exact boundHere (.app fn arg) c loc budget
    | fn c => exact ihf c loc budget
    | arg c => exact ihu c loc budget
  | gen _ ih => exact ih part (by simp [loc]) (lifted budget)
  | inst _ _ ih => exact ih part loc budget
  | conv _ _ _ ih => exact ih part loc budget

theorem reductBound (typed : HasType d g start t) (good : Q015Reduction.Good d g)
    (red : Q001Basis.Steps start m) (part : Contains i u m)
    (loc : g[i]? = some a) (budget : Spine false fixed a s) : u ≤ s := by
  have ht : HasType d g m t := by
    clear part
    induction red with
    | refl => exact typed
    | next r _ ih => exact ih (Q015Reduction.subjectReduction typed good r)
  exact bound ht part loc budget

/-- Even a seed occurrence inside an operand that is subsequently discarded
    forces at least u input layers on the original program. -/
theorem probeBound (typed : HasType [] [] m (.arr Q055PushPeel.D (Q055PushPeel.scheme ⟨s,t⟩)))
    (red : Q001Basis.Steps (probe m) n) (part : Contains 0 u n) : u ≤ s := by
  have spine : Spine false (fun _ => True) (Q055PushPeel.stack s (.var 0)) s := by
    clear typed red part
    induction s with
    | zero => exact .head (.var trivial)
    | succ _ ih => exact .arr ih
  exact reductBound (probeTyping typed) (probeGood s) red part rfl spine

end Problem5.Work.Q104SeedSubterms
