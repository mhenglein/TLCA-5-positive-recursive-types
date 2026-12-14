import Problem5.Work.Q120Coverage
import Problem5.Work.Q120Negative
import Problem5.Work.Q120Residual
import Problem5.Work.Q110Unary

namespace Problem5.Work.Q120Check
open Q110Unary (Role Derive)
open Q115SystemFCert (Certificate erase infer inferSound)
open Q120Pair (IsAnswer second)
open Q120Coverage (Minimum bucket)

/-- Reconstruct possible roles. Only soundness is needed. -/
private def roles : Nat → List Role → Term → List Role
  | 0, _, _ => []
  | _+1, g, .var i => g[i]?.toList
  | n+1, g, .lam b =>
    (roles n (.uniform :: g) b).flatMap (fun r => [.plain,.shared r]) ++
    (roles n (.plain :: g) b).map (fun _ => .uniform)
  | n+1, g, .app f u =>
    let args := roles n g u
    let calls := (roles n g f).flatMap fun r => args.filterMap fun s =>
      match r, s with
      | .uniform, _ => some Role.plain
      | .shared t, .uniform => some t
      | _, _ => none
    calls ++ match f with
      | .lam b => args.flatMap fun s => roles n (s::g) b
      | _ => []

private theorem derives (hit : r ∈ roles n g m) : Derive g m r := by
  induction n generalizing g m r with
  | zero => simp [roles] at hit
  | succ n ih =>
    cases m with
    | var i => exact .var (by simpa [roles] using hit)
    | lam b =>
      rw [roles,List.mem_append] at hit
      rcases hit with input | any
      · obtain ⟨s,der,whereAt⟩ := List.mem_flatMap.mp input
        simp only [List.mem_cons,List.not_mem_nil,or_false] at whereAt
        rcases whereAt with rfl | rfl
        · exact .lam (ih der)
        · exact .shared (ih der)
      · obtain ⟨_,der,rfl⟩ := List.mem_map.mp any
        exact .uniform (ih der)
    | app f u =>
      rw [roles.eq_def] at hit
      rcases List.mem_append.mp hit with call | bind
      · obtain ⟨s,hs,inner⟩ := List.mem_flatMap.mp call
        obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp inner
        cases s with
        | plain => contradiction
        | uniform => cases eq; exact .call (ih hs) (ih ha)
        | shared t =>
          cases a with
          | uniform => cases eq; exact .feed (ih hs) (ih ha)
          | plain | shared => contradiction
      · cases f with
        | var | app => contradiction
        | lam b =>
          obtain ⟨s,hs,der⟩ := List.mem_flatMap.mp bind
          exact .bind (ih hs) (ih der)

inductive Evidence where
  | cycle (path : List Bool)
  | strict (c : Certificate)
  | unary
  | direct

def accepts (m : Term) : Evidence → Bool
  | .cycle path => Q120Negative.negative m path
  | .strict c => erase c == m && (infer [] [] c).isSome
  | .unary => !(roles (Q039LinearExpansion.nodes m) [] m).isEmpty
  | .direct => Q120Residual.subjects.contains m

def Target (m : Term) := (m = Q110Minimum.witness ∨ m = second) ∨ Omega.Typable m

def target (m : Term) (e : Evidence) : Bool :=
  match e with
  | .cycle _ => false
  | _ => accepts m e

theorem targetSound (ok : target m e = true) : Target m := by
  cases e with
  | cycle => contradiction
  | strict c =>
    obtain ⟨erased,found⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,proof⟩ := Option.isSome_iff_exists.mp found
    have ty : Omega.HasType [] [] m t := by
      rw [← beq_iff_eq.mp erased]
      exact Q043ConsumerSets.embed (inferSound proof)
    exact .inr ⟨[],[],_,by simp,ty⟩
  | unary =>
    cases eq : roles (Q039LinearExpansion.nodes m) [] m with
    | nil => simp [target,accepts,eq] at ok
    | cons r rs =>
      have mem : r ∈ roles (Q039LinearExpansion.nodes m) [] m := by simp [eq]
      exact .inr (Q110Unary.sound (derives mem))
  | direct =>
    exact (Q120Residual.classify (List.contains_iff_mem.mp ok)).imp_left Q120Residual.isWinner_iff.mp

theorem acceptSound (h : IsAnswer m) (ok : accepts m e = true) :
    m = Q110Minimum.witness ∨ m = second := by
  have hit : target m e = true := by
    cases e with
    | cycle => exact (Q120Negative.negativeSound h.1 ok h.2.2.1).elim
    | strict | unary | direct => exact ok
  exact (targetSound hit).resolve_right h.2.2.2

def Solved (ms : List Term) := ∀ m ∈ ms, Target m

theorem appendSolved (x : Solved xs) (y : Solved ys) : Solved (xs ++ ys) :=
  fun m h => (List.mem_append.mp h).elim (x m) (y m)

theorem solveTargets (ok : List.map Prod.fst entries = ms)
    (verified : entries.all (fun p : Term × Evidence => target p.1 p.2) = true) :
    Solved ms := by
  subst ms
  intro m hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact targetSound (List.all_eq_true.mp verified p hp)

/-- Reject a missing, extra or failed certificate, in the generator's order. -/
def checked : List Term → List Evidence → Bool
  | [], [] => true
  | m :: ms, e :: es => accepts m e && checked ms es
  | _, _ => false

theorem checkedSound (ok : checked ms es = true) (mem : m ∈ ms) (h : IsAnswer m) :
    m = Q110Minimum.witness ∨ m = second := by
  induction ms generalizing es with
  | nil => contradiction
  | cons t ts ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl | later
      · exact acceptSound h one
      · exact ih rest later

def sweep (e : Nat → Nat → List Evidence) :=
  (List.range 11).all fun k => (List.range 16).all fun i => checked (bucket k i) (e k i)

/-- The lower bound and a finite Boolean evaluation suffice. This
declaration does not assume any correctness of the certificate search. -/
theorem classification (min : Minimum) (e : Nat → Nat → List Evidence) (ok : sweep e = true) :
    ∀ m, IsAnswer m ↔ m = Q110Minimum.witness ∨ m = second := by
  intro m
  constructor
  · intro h
    obtain ⟨k,i,hk,hi,mem⟩ := Q120Coverage.reduction min h
    have row := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
    exact checkedSound (List.all_eq_true.mp row i (List.mem_range.mpr (by omega))) mem h
  · rintro (rfl | rfl)
    · exact Q120Pair.pair.1
    · exact Q120Pair.pair.2.1

end Problem5.Work.Q120Check
