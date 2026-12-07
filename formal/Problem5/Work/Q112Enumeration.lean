import Problem5.Work.Q110FiniteTyping
import Lean

namespace Problem5.Work.Q112Enumeration

open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110FiniteTyping (termsAt memTermsAt)

/-- A hole stands for every in-scope term of its stated size. -/
inductive Pattern where
  | hole (size : Nat)
  | under (body : Pattern)
  | pair (fn arg : Pattern)
  deriving Inhabited

def Matches : Nat → Pattern → Term → Prop
  | d, .hole n, m => InScope d m ∧ nodes m = n
  | d, .under b, .lam t => Matches (d+1) b t
  | d, .pair f u, .app t v => Matches d f t ∧ Matches d u v
  | _, _, _ => False

def Safe (d : Nat) (pass : Term → Bool) (p : Pattern) :=
  ∀ m, Matches d p m → pass m = true

private def visit (d : Nat) : Pattern → (Term → Bool) → Bool
  | .hole n, test => (termsAt d n).all test
  | .under b, test => visit (d+1) b (fun t => test (.lam t))
  | .pair f u, test => visit d f (fun t => visit d u (fun v => test (.app t v)))

theorem leaf (h : visit d p pass = true) : Safe d pass p := by
  induction p generalizing d pass with
  | hole n =>
    rintro t ⟨sc, sz⟩
    exact List.all_eq_true.mp h t (sz ▸ memTermsAt sc)
  | under b ih =>
    intro t hm
    cases t with
    | lam t => exact ih h t hm
    | var | app => contradiction
  | pair f u ihf ihu =>
    intro m hm
    cases m with
    | app t v => exact ihu (ihf h t hm.1) v hm.2
    | var | lam => contradiction

/-- Replace one hole by the possible root constructors and all application size splits. -/
def expand : List Bool → Pattern → List Pattern
  | [], .hole (n+2) =>
    .under (.hole (n+1)) :: (List.range n).map fun i => .pair (.hole (i+1)) (.hole (n-i))
  | _::rest, .under b => (expand rest b).map .under
  | false::rest, .pair f u => (expand rest f).map fun x => .pair x u
  | true::rest, .pair f u => (expand rest u).map fun x => .pair f x
  | _, p => [p]

private theorem expandCovers (route : List Bool) (p : Pattern) (hm : Matches d p m) :
    ∃ q ∈ expand route p, Matches d q m := by
  induction route generalizing d m p with
  | nil =>
    cases p with
    | under | pair => exact ⟨_, List.mem_singleton_self _, hm⟩
    | hole n =>
      cases n with
      | zero => exact ⟨_, List.mem_singleton_self _, hm⟩
      | succ n =>
        cases n with
        | zero => exact ⟨_, List.mem_singleton_self _, hm⟩
        | succ n =>
          obtain ⟨scope, size⟩ := hm
          cases m with
          | var i => simp [nodes] at size
          | lam b =>
            exact ⟨_, List.mem_cons_self, scope, by simp only [nodes] at size; omega⟩
          | app f u =>
            have fp : 0 < nodes f := by cases f <;> simp [nodes]
            have up : 0 < nodes u := by cases u <;> simp [nodes]
            simp only [nodes] at size
            let i := nodes f - 1
            have bound : i < n := by dsimp [i]; omega
            refine ⟨.pair (.hole (i+1)) (.hole (n-i)),
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr bound, rfl⟩), ?_⟩
            exact ⟨⟨scope.1, by dsimp [i]; omega⟩, scope.2, by dsimp [i]; omega⟩
  | cons direction rest ih =>
    cases p with
    | hole n => exact ⟨_, List.mem_singleton_self _, hm⟩
    | under b =>
      cases m with
      | lam t =>
        obtain ⟨q, mem, matchQ⟩ := ih b hm
        exact ⟨_, List.mem_map.mpr ⟨q, mem, rfl⟩, matchQ⟩
      | var | app => contradiction
    | pair f u =>
      cases m with
      | app t v =>
        cases direction with
        | false =>
          obtain ⟨q, mem, matchQ⟩ := ih f hm.1
          exact ⟨_, List.mem_map.mpr ⟨q, mem, rfl⟩, matchQ, hm.2⟩
        | true =>
          obtain ⟨q, mem, matchQ⟩ := ih u hm.2
          exact ⟨_, List.mem_map.mpr ⟨q, mem, rfl⟩, hm.1, matchQ⟩
      | lam | var => contradiction

def Each (d : Nat) (pass : Term → Bool) : List Pattern → Prop
  | [] => True
  | p :: ps => Safe d pass p ∧ Each d pass ps

private theorem eachMember {ps : List Pattern} (h : Each d pass ps) (mem : p ∈ ps) : Safe d pass p := by
  induction ps with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact h.1
    · exact ih h.2 rest

theorem branch (route : List Bool) (h : Each d pass (expand route p)) : Safe d pass p := by
  intro m hm
  obtain ⟨q, mem, matchQ⟩ := expandCovers route p hm
  exact eachMember h mem m matchQ

/- These counts only choose where to split a proof. The kernel checks every
   choice through branch, and checks every finite batch through leaf. -/
private def count : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _+1, _, 0 => 0
  | _+1, d, 1 => d
  | fuel+1, d, n+2 => count fuel (d+1) (n+1) +
    ((List.range n).map fun i => count fuel d (i+1) * count fuel d (n-i)).sum

private structure Estimate where
  subjects : Nat
  largest : Nat
  route : List Bool

private def estimate (d : Nat) : Pattern → Estimate
  | .hole n =>
    let subjects := count n d n
    ⟨subjects, if n < 2 then 0 else subjects, []⟩
  | .under b =>
    let inner := estimate (d+1) b
    { inner with route := false :: inner.route }
  | .pair f u =>
    let l := estimate d f
    let r := estimate d u
    if l.largest >= r.largest then
      ⟨l.subjects * r.subjects, l.largest, false :: l.route⟩
    else ⟨l.subjects * r.subjects, r.largest, true :: r.route⟩

private def syntaxOf : Pattern → Lean.MacroM (Lean.TSyntax `term)
  | .hole n => `(Pattern.hole $(Lean.quote n))
  | .under b => do `(Pattern.under $(← syntaxOf b))
  | .pair f u => do `(Pattern.pair $(← syntaxOf f) $(← syntaxOf u))

private partial def certificate (d limit : Nat) (p : Pattern) : Lean.MacroM (Lean.TSyntax `term) := do
  let e := estimate d p
  let shape ← syntaxOf p
  if e.subjects <= limit || e.largest == 0 then
    return ← `(leaf (p := $shape) (by as_aux_lemma => decide +kernel))
  let mut kids ← `(True.intro)
  for child in (expand e.route p).reverse do
    let proof ← certificate d limit child
    kids ← `(And.intro $proof $kids)
  `(branch (p := $shape) $(Lean.quote e.route) $kids)

/-- Produce a kernel-checked cover of all terms of the given depth and size. -/
macro "certify_terms " d:num n:num " batch " limit:num : term =>
  certificate d.getNat limit.getNat (.hole n.getNat)

end Problem5.Work.Q112Enumeration
