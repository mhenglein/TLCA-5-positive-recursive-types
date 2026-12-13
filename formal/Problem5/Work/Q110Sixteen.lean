import Problem5.Work.Q110Head
import Problem5.Work.Q110FiniteTyping

namespace Problem5.Work.Q110Sixteen
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (nodes)
open Q110Head (Least passes nonvariable)
open Q110OuterCall (prune)
open Q110FiniteTyping (termsAt memTermsAt)
open Q031FixedObserver (occurrences)

/-- At the first application no local declaration intervenes. -/
def child (k : Nat) (m : Term) : Bool := passes m && !prune k 0 m

def operator : Term → Bool
  | .var _ => false
  | .lam b => decide (2 ≤ occurrences 0 b)
  | .app _ _ => true

def pair (f u : Term) : Bool :=
  match f with
  | .lam _ => nonvariable u
  | _ => true

def functions (k i : Nat) := (termsAt k i).filter fun f => operator f && child k f
def arguments (k j : Nat) := (termsAt k j).filter (child k)

/-- Total n, leading prefix k, left size i. Empty children have no inhabitants. -/
def bucket (n k i : Nat) : List Term :=
  let fs := functions k i
  if fs.isEmpty then [] else
    let us := arguments k (n-k-i-1)
    fs.flatMap fun f => (us.filter (pair f)).map fun u => closeTerm k (.app f u)

private theorem scope (h : InScope 0 (closeTerm k m)) : InScope k m := by
  induction k generalizing m with
  | zero => exact h
  | succ _ ih => exact ih (m := .lam m) h

private theorem split (ok : passes (.app f u) = true) :
    operator f = true ∧ pair f u = true ∧ passes f = true ∧ passes u = true := by
  cases f <;> simp only [passes, Bool.and_eq_true, operator, pair] at ok ⊢ <;> simp_all

theorem inBucket (h : Least (closeTerm k (.app f u)))
    (sz : nodes (closeTerm k (.app f u)) = n) :
    closeTerm k (.app f u) ∈ bucket n k (nodes f) := by
  obtain ⟨sf,su⟩ := scope h.closed
  obtain ⟨op,paired,pf,pu⟩ := split (Q110Head.required h)
  have keep := Q110OuterCall.least h.closed h.sep h.least
  rw [prune] at keep
  have nf : prune k 0 f = false := by cases e : prune k 0 f <;> simp_all
  have nu : prune k 0 u = false := by cases e : prune k 0 u <;> simp_all
  have left : f ∈ functions k (nodes f) :=
    List.mem_filter.mpr ⟨memTermsAt sf, by simp [child,op,pf,nf]⟩
  have right : u ∈ arguments k (n-k-nodes f-1) := by
    rw [Q110OuterCall.closeSize,nodes] at sz
    rw [show n-k-nodes f-1 = nodes u by omega]
    exact List.mem_filter.mpr ⟨memTermsAt su, by simp [child,pu,nu]⟩
  have ne : (functions k (nodes f)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem left)
  simp only [bucket, ne, Bool.false_eq_true, if_false]
  exact List.mem_flatMap.mpr ⟨f,left,List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨right,paired⟩,rfl⟩⟩

/-- No adequacy assumption on a numeric recurrence or a generator outside Lean. -/
theorem covered (h : Least m) (sz : nodes m = n) :
    ∃ k i, k < n ∧ 0 < i ∧ k+i+1 < n ∧ m ∈ bucket n k i := by
  suffices aux : ∀ (v : Term) (k : Nat), Least (closeTerm k v) → nodes (closeTerm k v) = n →
      ∃ l i, l < n ∧ 0 < i ∧ l+i+1 < n ∧ closeTerm k v ∈ bucket n l i from aux m 0 h sz
  intro v
  induction v with
  | var => intro _ least _; exact False.elim (Q110Head.notProjection least)
  | lam b ih => intro k least size; exact ih (k+1) least size
  | app f u _ _ =>
    intro k least size
    have inside := inBucket least size
    rw [Q110OuterCall.closeSize,nodes] at size
    have lf : 0 < nodes f := by cases f <;> simp [nodes]
    have lu : 0 < nodes u := by cases u <;> simp [nodes]
    exact ⟨k,nodes f,by omega,lf,by omega,inside⟩

end Problem5.Work.Q110Sixteen
