import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q115SystemFCert
open Omega
open Q043ConsumerSets (Proper SystemF)

/-- An ordinary System F derivation with the type at each term binder and instantiation. -/
inductive Certificate where
  | var (index : Nat)
  | lam (dom : Ty) (body : Certificate)
  | app (fn arg : Certificate)
  | gen (body : Certificate)
  | inst (body : Certificate) (arg : Ty)
  deriving Inhabited

def erase : Certificate → Term
  | .var i => .var i
  | .lam _ b => .lam (erase b)
  | .app f u => .app (erase f) (erase u)
  | .gen b | .inst b _ => erase b

private def proper (d : List Kind) : Ty → Bool
  | .var i => decide (d[i]? = some .star)
  | .arr a b => proper d a && proper d b
  | .all .star b => proper (.star :: d) b
  | _ => false

private theorem properSound (ok : proper d t = true) : Proper d t := by
  induction t generalizing d with
  | var i => exact .var (of_decide_eq_true ok)
  | arr a b ha hb =>
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp ok
    exact .arr (ha l) (hb r)
  | all k b ih => cases k with
    | star => exact .all (ih ok)
    | arr => contradiction
  | abs | app => contradiction

def infer (d : List Kind) (g : List Ty) : Certificate → Option Ty
  | .var i => do
    let t ← g[i]?
    if proper d t then some t else none
  | .lam a b => if proper d a then (infer d (a :: g) b).map (.arr a) else none
  | .app f u => do
    let .arr a b ← infer d g f | none
    if infer d g u = some a then some b else none
  | .gen b => (infer (.star :: d) (g.map (Ty.rename Nat.succ)) b).map (.all .star)
  | .inst f a => do
    let .all .star b ← infer d g f | none
    if proper d a then some (instantiate b a) else none

/-- A successful computation supplies the actual strict Curry System F derivation. -/
theorem inferSound (found : infer d g c = some t) : SystemF d g (erase c) t := by
  induction c generalizing d g t with
  | var i =>
    cases loc : g[i]? with
    | none => simp [infer, loc] at found
    | some x =>
      by_cases h : proper d x = true
      · simp [infer, loc, h] at found; subst t; exact .var loc (properSound h)
      · simp [infer, loc, h] at found
  | lam a b ih =>
    by_cases ka : proper d a = true
    · cases hb : infer d (a :: g) b with
      | none => simp [infer, ka, hb] at found
      | some x => simp [infer, ka, hb] at found; subst t; exact .lam (properSound ka) (ih hb)
    · simp [infer, ka] at found
  | app f u hf hu =>
    cases fn : infer d g f with
    | none => simp [infer, fn] at found
    | some s =>
      cases s with
      | arr a b =>
        by_cases arg : infer d g u = some a
        · simp [infer, fn, arg] at found; subst t; exact .app (hf fn) (hu arg)
        · simp [infer, fn, arg] at found
      | var | all | abs | app => simp [infer, fn] at found
  | gen b ih =>
    cases hb : infer (.star :: d) (g.map (Ty.rename Nat.succ)) b with
    | none => simp [infer, hb] at found
    | some x => simp [infer, hb] at found; subst t; exact .gen (ih hb)
  | inst f a ih =>
    cases fn : infer d g f with
    | none => simp [infer, fn] at found
    | some s =>
      cases s with
      | all k b =>
        cases k with
        | star =>
          by_cases ka : proper d a = true
          · simp [infer, fn, ka] at found; subst t; exact .inst (ih fn) (properSound ka)
          · simp [infer, fn, ka] at found
        | arr => simp [infer, fn] at found
      | var | arr | abs | app => simp [infer, fn] at found

end Problem5.Work.Q115SystemFCert
