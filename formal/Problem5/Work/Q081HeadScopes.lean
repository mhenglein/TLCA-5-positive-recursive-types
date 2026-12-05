import Problem5.Work.Q081InnerQuiet
import Problem5.Work.Q080NormalClients

namespace Problem5.Work.Q081HeadScopes

open Q001Basis (InScope)
open Q016Identity (nest)
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context nodes redex)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q062SpineReplay (apps)
open Q071Principal (Literal Selected vertex)
open Q076Contraction (slot operand holeOcc follow atHole)
open Q080NormalTelescopeSyntax (HeadAt binderSite stack)

theorem followHere (q : Occ M u) : follow (.here : Occ M M) q = q := by
  induction q with
  | here => rfl
  | body _ ih => exact congrArg Occ.body ih
  | fn _ ih => exact congrArg Occ.fn ih
  | arg _ ih => exact congrArg Occ.arg ih

theorem stackLength (k : Nat) (l : Site (nest k b) → V) (g : List V) :
    (stack k l g).length = k+g.length := by
  induction k generalizing g with
  | zero => simp [stack]
  | succ k ih => simp only [stack,ih,List.length_cons]; omega

theorem mapStack (k : Nat) (l : Site (nest k b) → V) (g : List V) (f : V → Z) :
    (stack k l g).map f = stack k (fun s => f (l s)) (g.map f) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => exact ih _ _

def belowPrefix (b : Term) : (k : Nat) → Occ V (nest k b) → Occ V b
  | 0, p => p
  | k+1, p => belowPrefix b k (.body p)

/-- Descending through leading lambdas prepends their binder sites in de Bruijn order. -/
theorem prefixScope (k : Nat) (q : Occ V (nest k b)) (r : Occ M V)
    (sc : RawScope M (follow r q) ss) :
    RawScope M (follow r (belowPrefix b k q)) (stack k (embedSite (follow r q)) ss) := by
  induction k generalizing ss with
  | zero => exact sc
  | succ k ih => exact ih (.body q) (.body sc)

/-- Every immediate head argument is reached via an actual argument position in the same scope. -/
theorem spineSites (us : List Term) (p : Occ V (apps f us)) (r : Occ M V)
    (sc : RawScope M (follow r p) ss) :
    (∃ q : Occ V f, RawScope M (follow r q) ss) ∧
    ∀ u ∈ us, ∃ (op : Term) (q : Occ V (.app op u)), RawScope M (follow r q) ss := by
  induction us generalizing f with
  | nil => exact ⟨⟨p,sc⟩,fun _ mem => (List.not_mem_nil mem).elim⟩
  | cons u us ih =>
    obtain ⟨⟨q,atQ⟩,rest⟩ := ih (f := .app f u) p sc
    refine ⟨⟨.fn q,.fn atQ⟩,?_⟩
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨f,q,atQ⟩
    · exact rest a mem

theorem headApps (us : List Term) (h : HeadAt j f) : HeadAt j (apps f us) := by
  induction us generalizing f with
  | nil => exact h
  | cons u us ih => exact ih (.app h)

theorem scopeArgs (us : List Term) (sc : InScope n (apps f us)) :
    InScope n f ∧ ∀ u ∈ us, InScope n u := by
  induction us generalizing f with
  | nil => exact ⟨sc,fun _ h => (List.not_mem_nil h).elim⟩
  | cons u us ih =>
    obtain ⟨op,rest⟩ := ih (f := .app f u) sc
    refine ⟨op.1,?_⟩
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact op.2
    · exact rest a mem

theorem spineBudget (f : Term) (us : List Term) : nodes f + us.length ≤ nodes (apps f us) := by
  induction us generalizing f with
  | nil => simp [apps]
  | cons u us ih =>
    have bound := ih (.app f u)
    simp only [nodes] at bound
    simp only [apps,List.length_cons]
    omega

/-- Among the physically scoped outer binders, a selected one must be the returned head. -/
theorem selectedIndex (C : Context) (head : HeadAt j b) (lt : j < k)
    (pos : Positive.HasType [] (C.fill (redex client (nest k b))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (nest k b))))
    (needed : Selected _ (operand C client (nest k b))) (hi : i < k)
    (ss : List (Site (C.fill (redex client (nest k b)))))
    {s : Site (C.fill (redex client (nest k b)))}
    (loc : (stack k (embedSite (.arg (holeOcc (redex client (nest k b)) C))) ss)[i]? = some s)
    (use : Selected _ (vertex (Literal _) s)) : i = j := by
  let idx := k-1-i
  have small : idx < k := by dsimp [idx]; omega
  have named := Q080NormalTelescopeSyntax.lookupBinder
    (embedSite (.arg (holeOcc (redex client (nest k b)) C))) ss (i := idx) small
  rw [show k-1-idx = i by dsimp [idx]; omega] at named
  have eq := Option.some.inj (loc.symm.trans named)
  rw [eq] at use
  have real := (Q080NormalTelescopeSyntax.binderSelectedIff C head lt pos two needed small).mp
    (by simpa only [embedSite,atHole] using use)
  dsimp [idx] at real
  omega

end Problem5.Work.Q081HeadScopes
