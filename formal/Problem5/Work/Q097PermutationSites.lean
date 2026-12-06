import Problem5.Work.Q076Contraction
import Problem5.Work.Q097PendingSource

namespace Problem5.Work.Q097PermutationSites

open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context)
open Q072CanonicalCut (Laws)
open Q076Contraction (slot)
open Q013 (renameTerm)

abbrev old (b u v : Term) := Term.app (.app (.lam b) u) v
abbrev moved (b u v : Term) := Term.app (.lam (.app b (renameTerm Nat.succ v))) u

def unshift (m : Term) (r : Nat → Nat) : Site (renameTerm r m) → Site m := by
  cases m with
  | var => intro s; cases s; exact .result
  | lam b =>
    intro s
    cases s with
    | result => exact .result
    | binder => exact .binder
    | body t => exact .body (unshift b _ t)
  | app f u =>
    intro s
    cases s with
    | result => exact .result
    | fn t => exact .fn (unshift f r t)
    | arg t => exact .arg (unshift u r t)

def shift (m : Term) (r : Nat → Nat) : Site m → Site (renameTerm r m)
  | .result => .result
  | .binder => .binder
  | .body t => .body (shift _ (upRen r) t)
  | .fn t => .fn (shift _ r t)
  | .arg t => .arg (shift _ r t)

@[simp] theorem unshiftRoot (m : Term) (r) : unshift m r .result = .result := by cases m <;> rfl

@[simp] theorem shiftUnshift (m : Term) (r) (s : Site (renameTerm r m)) : shift m r (unshift m r s) = s := by
  induction m generalizing r with
  | var => cases s; rfl
  | lam b ih => cases s with
    | result | binder => rfl
    | body t => exact congrArg Site.body (ih _ t)
  | app f u hf hu => cases s with
    | result => rfl
    | fn t => exact congrArg Site.fn (hf _ t)
    | arg t => exact congrArg Site.arg (hu _ t)

def newToOld {b u v : Term} : Site (moved b u v) → Site (old b u v)
  | .result | .fn (.body .result) => .result
  | .fn .result => .fn (.fn .result)
  | .fn .binder => .fn (.fn .binder)
  | .fn (.body (.fn s)) => .fn (.fn (.body s))
  | .fn (.body (.arg s)) => .arg (unshift v Nat.succ s)
  | .arg s => .fn (.arg s)

def oldToNew {b u v : Term} : Site (old b u v) → Site (moved b u v)
  | .result => .result
  | .fn .result => .fn (.body (.fn .result))
  | .fn (.fn .result) => .fn .result
  | .fn (.fn .binder) => .fn .binder
  | .fn (.fn (.body s)) => .fn (.body (.fn s))
  | .fn (.arg s) => .arg s
  | .arg s => .fn (.body (.arg (shift v Nat.succ s)))

def liftMap (f : Site n → Site m) : (c : Context) → Site (c.fill n) → Site (c.fill m)
  | .hole, s => f s
  | .lam _, .result | .left .., .result | .right .., .result => .result
  | .lam _, .binder => .binder
  | .lam c, .body s => .body (liftMap f c s)
  | .left c _, .fn s => .fn (liftMap f c s)
  | .left .., .arg s => .arg s
  | .right .., .fn s => .fn s
  | .right _ c, .arg s => .arg (liftMap f c s)

theorem liftRoot (f : Site n → Site m) (root : f .result = .result) (c : Context) :
    liftMap f c .result = .result := by cases c <;> first | rfl | exact root

theorem atSlot (f : Site n → Site m) (c : Context) (s : Site n) :
    liftMap f c (slot c s) = slot c (f s) := by
  induction c with
  | hole => rfl
  | lam _ ih => exact congrArg Site.body ih
  | left _ _ ih => exact congrArg Site.fn ih
  | right _ _ ih => exact congrArg Site.arg ih

private theorem round (l : Site (c.fill n) → V) (f : Site n → Site m) (g : Site m → Site n)
    (inside : ∀ s, l (slot c (g (f s))) = l (slot c s)) (s : Site (c.fill n)) :
    l (liftMap g c (liftMap f c s)) = l s := by
  induction c with
  | hole => exact inside s
  | lam c ih => cases s with
    | body x => exact ih (fun t => l (.body t)) inside x
    | result | binder => rfl
  | left c u ih => cases s with
    | fn x => exact ih (fun t => l (.fn t)) inside x
    | result | arg => rfl
  | right f c ih => cases s with
    | arg x => exact ih (fun t => l (.arg t)) inside x
    | result | fn => rfl

theorem inverseAt (c : Context) (l : Site (c.fill (moved b u v)) → V)
    (same : l (slot c .result) = l (slot c (.fn (.body .result)))) (s) :
    l (liftMap oldToNew c (liftMap newToOld c s)) = l s := by
  apply round l newToOld oldToNew _ s
  intro t
  cases t with
  | result | arg => rfl
  | fn t =>
    cases t with
    | result | binder => rfl
    | body t => cases t with
      | result => exact same
      | fn => rfl
      | arg s => simp only [newToOld,oldToNew,shiftUnshift]

theorem renLaws (h : Laws e p u g m l) (keep : ∀ i, g'[r i]? = g[i]?) :
    Laws e p u g' (renameTerm r m) (fun s => l (unshift m r s)) := by
  induction m generalizing r g g' with
  | var i => exact (keep i).trans h
  | lam b ih =>
    refine ⟨h.1,?_,ih h.2.2 ?_⟩
    · change e (l .result) (l .binder) (l (.body (unshift b (upRen r) .result)))
      rw [unshiftRoot]; exact h.2.1
    · intro i; cases i with | zero => rfl | succ i => exact keep i
  | app f z hf hz =>
    refine ⟨?_,?_,hf h.2.2.1 keep,hz h.2.2.2 keep⟩
    · change u (l (.fn (unshift f r .result)))
      rw [unshiftRoot]; exact h.1
    · change e (l (.fn (unshift f r .result))) (l (.arg (unshift z r .result))) (l .result)
      rw [unshiftRoot,unshiftRoot]; exact h.2.1

theorem unrenLaws (h : Laws e p u g' (renameTerm r m) l) (keep : ∀ i, g'[r i]? = g[i]?) :
    Laws e p u g m (fun s => l (shift m r s)) := by
  induction m generalizing r g g' with
  | var i => exact (keep i).symm.trans h
  | lam b ih =>
    refine ⟨h.1,h.2.1,ih h.2.2 ?_⟩
    intro i; cases i with | zero => rfl | succ i => exact keep i
  | app f z hf hz => exact ⟨h.1,h.2.1,hf h.2.2.1 keep,hz h.2.2.2 keep⟩

end Problem5.Work.Q097PermutationSites
