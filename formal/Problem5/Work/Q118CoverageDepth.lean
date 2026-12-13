import Problem5.Work.Q115ShapeCover
import Lean

namespace Problem5.Work.Q118CoverageDepth
open Q115ShapeTyping (Shape shape)
open Q039LinearExpansion (nodes)
open Q001Basis (InScope)
open Lean (mkIdent mkPrivateNameCore)

/- Refer to the actual private definitions, keeping Q110 unchanged. The exported
   theorem uses only its public Boolean test. -/
local macro "fromQ110%" id:ident : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q110FiniteTyping
    (`Problem5.Work.Q110FiniteTyping ++ id.getId))

private abbrev Scheme := fromQ110% Scheme
private abbrev bot : Scheme := fromQ110% Scheme.bot
private abbrev applyResult := fromQ110% applyResult
private abbrev infer := fromQ110% infer
private abbrev lambdaResult := fromQ110% lambdaResult

/-- Feeding this many bottom arguments succeeds and yields bottom. -/
private def Bound : Nat → Scheme → Prop
  | 0, s => s = bot
  | n+1, s => ∃ t, applyResult s bot = some t ∧ Bound n t

private theorem step (h : Bound n s) : Bound (n+1) s := by
  induction n generalizing s with
  | zero =>
    change s = bot at h
    subst s
    exact ⟨bot, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨t, eq, ht⟩ := h
    exact ⟨t, eq, ih ht⟩

private theorem weaken (h : Bound n s) (le : n ≤ m) : Bound m s := by
  induction le with
  | refl => exact h
  | step _ ih => exact step ih

private theorem lamStep {g : List Scheme} {b : Term} (fuel : nodes b ≤ n)
    (body : infer n (bot :: g) b = some a) :
    ∃ s, lambdaResult b (some a) = some s ∧ applyResult s bot = some a := by
  change ∃ s,
    (if b = .var 0 then some (fromQ110% Scheme.ident)
     else if b = .lam (.var 1) then some (fromQ110% Scheme.first)
     else if b = .lam (.lam (.var 2)) then some (fromQ110% Scheme.firstThree)
     else if Q031FixedObserver.occurrences 0 b = 0 then some ((fromQ110% Scheme.const) a)
     else some ((fromQ110% Scheme.arr) bot a)) = some s ∧ applyResult s bot = some a
  split
  next eq =>
    subst b
    cases n with
    | zero => contradiction
    | succ n => cases body; exact ⟨_, rfl, rfl⟩
  next =>
    split
    next eq =>
      subst b
      change 2 ≤ n at fuel
      match n with
      | 0 | 1 => omega
      | _+2 => cases body; exact ⟨_, rfl, rfl⟩
    next =>
      split
      next eq =>
        subst b
        change 3 ≤ n at fuel
        match n with
        | 0 | 1 | 2 => omega
        | _+3 => cases body; exact ⟨_, rfl, rfl⟩
      next => split <;> exact ⟨_, rfl, rfl⟩

private def combine (f u : Option Nat) : Option Nat := do
  let x ← f
  let y ← u
  if x == 0 || y == 0 then some (x-1) else none

/-- One bound for every possible variable in this scope. Failure requests a split. -/
def depth (d : Nat) : Shape → Option Nat
  | .var => some d
  | .lam b => (depth d b).map Nat.succ
  | .app (.lam b) u => (depth d u).bind fun a => depth (max d a) b
  | .app f u => combine (depth d f) (depth d u)

private def Good (g : List Scheme) (d : Nat) := ∀ s ∈ g, Bound d s

private theorem extend (hg : Good g d) (ha : Bound e a) : Good (a :: g) (max d e) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact weaken ha (Nat.le_max_right ..)
  · exact weaken (hg _ hs) (Nat.le_max_left ..)

private def Result (o : Option Scheme) (k : Nat) : Prop :=
  ∃ s, o = some s ∧ Bound k s

private theorem combineSound {op arg : Option Scheme}
    (hf : ∀ {i}, x = some i → Result op i)
    (hu : ∀ {j}, y = some j → Result arg j)
    (ok : combine x y = some k) :
    Result (arg.bind fun a => op.bind fun f => applyResult f a) k := by
  cases x with
  | none => contradiction
  | some i =>
    cases y with
    | none => contradiction
    | some j =>
      obtain ⟨f, rfl, bf⟩ := hf rfl
      obtain ⟨a, rfl, ba⟩ := hu rfl
      cases i with
      | zero =>
        change f = bot at bf
        subst f
        cases ok
        exact ⟨bot, rfl, rfl⟩
      | succ i =>
        cases j with
        | zero =>
          change a = bot at ba
          subst a
          cases ok
          exact bf
        | succ j => simp [combine] at ok

private theorem inferBound (m : Term) (fuel : nodes m ≤ n) (scope : InScope g.length m)
    (hg : Good g d) (ok : depth d (shape m) = some k) : Result (infer n g m) k := by
  induction n generalizing m g d k with
  | zero => cases m <;> simp [nodes] at fuel
  | succ n ih =>
    cases m with
    | var i =>
      change some d = some k at ok
      cases ok
      have loc := List.getElem?_eq_getElem (l := g) (i := i) scope
      exact ⟨_, loc, hg _ (List.mem_of_getElem? loc)⟩
    | lam b =>
      have enough : nodes b ≤ n := Nat.le_of_succ_le_succ fuel
      obtain ⟨j, found, rfl⟩ := Option.map_eq_some_iff.mp ok
      have ext : Good (bot :: g) d := by simpa using extend hg (e := 0) (a := bot) rfl
      obtain ⟨a, body, ha⟩ := ih b enough scope ext found
      obtain ⟨s, eq, app⟩ := lamStep enough body
      refine ⟨s, ?_, a, app, ha⟩
      change lambdaResult b (infer n (bot :: g) b) = some s
      rw [body, eq]
    | app f u =>
      have enough : nodes f + nodes u ≤ n := Nat.le_of_succ_le_succ fuel
      cases f with
      | lam b =>
        change (depth d (shape u)).bind (fun a => depth (max d a) (shape b)) = some k at ok
        obtain ⟨j, found, rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨a, arg, ba⟩ := ih u (by omega) scope.2 hg found
        change Result ((infer n g u).bind (fun x => infer n (x :: g) b)) k
        rw [arg, Option.bind_some]
        exact ih b (by simp only [nodes] at enough; omega) scope.1 (extend hg ba) rest
      | var i =>
        exact combineSound (fun h => ih (.var i) (by omega) scope.1 hg h)
          (fun h => ih u (by omega) scope.2 hg h) ok
      | app l r =>
        exact combineSound (fun h => ih (.app l r) (by omega) scope.1 hg h)
          (fun h => ih u (by omega) scope.2 hg h) ok

theorem depthSound (scope : InScope 0 m) (ok : (depth 0 (shape m)).isSome = true) :
    Q110FiniteTyping.covered m = true := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨s, eq, _⟩ := inferBound m (Nat.le_refl _) (g := []) scope (by simp [Good]) found
  exact Bool.or_eq_true_iff.mpr (Or.inr (Option.isSome_iff_exists.mpr ⟨s, eq⟩))

end Problem5.Work.Q118CoverageDepth
