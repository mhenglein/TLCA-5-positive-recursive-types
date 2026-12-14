import Problem5.Work.Q120Parts

namespace Problem5.Work.Q120Hints
open Q038SourceSemantics (Value arrow arrowInj oddInputs)
open Q112GraphThirteen (SignedWalk noOddSignedCycle)
open Q120Kernel (Resolved)
open Q120Check (Evidence target targetSound)

local macro "old%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev Edge := old% Q120Negative Edge
private abbrev src := old% Q120Negative Edge.src
private abbrev dom := old% Q120Negative Edge.dom
private abbrev cod := old% Q120Negative Edge.cod
private abbrev graph := old% Q120Negative graph
private abbrev Valid := old% Q120Negative Valid
private abbrev identify := old% Q120Negative identify

private def child (e : Edge) (b : Bool) := if b then cod e else dom e

/-- Check one selected equality of arrow components. -/
private def step (es : List Edge) (i j : Nat) (b : Bool) : Option (List Edge) := do
  let e ← es[i]?
  let f ← es[j]?
  if src e == src f then some (identify (child e b) (child f b) es) else none

private theorem stepSound (valid : Valid v es) (hit : step es i j b = some fs) : Valid v fs := by
  obtain ⟨e,he,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨f,hf,done⟩ := Option.bind_eq_some_iff.mp rest
  split at done
  next same =>
    cases done
    have left : v (src e) = arrow (v (dom e)) (v (cod e)) := valid e (List.mem_of_getElem? he)
    have right : v (src f) = arrow (v (dom f)) (v (cod f)) := valid f (List.mem_of_getElem? hf)
    have inj := arrowInj ((left.symm.trans (congrArg v (beq_iff_eq.mp same))).trans right)
    have eq : v (child e b) = v (child f b) := by
      cases b
      · exact inj.1
      · exact inj.2
    have changeSite (x) : v (if x == child e b then child f b else x) = v x := by
      by_cases h : x = child e b <;> simp [h,eq]
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    simpa only [changeSite] using valid a ha
  next => contradiction

abbrev Merge := Nat × Nat × Bool
abbrev Move := Nat × Bool

private def replay (es : List Edge) : List Merge → Option (List Edge)
  | [] => some es
  | (i,j,b)::xs => (step es i j b).bind fun fs => replay fs xs

private theorem replaySound (valid : Valid v es) (hit : replay es xs = some fs) : Valid v fs := by
  induction xs generalizing es with
  | nil => cases hit; exact valid
  | cons x xs ih =>
    obtain ⟨i,j,b⟩ := x
    obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact ih (stepSound valid one) rest

private def follow (es : List Edge) (x : Nat) : List Move → Option Nat
  | [] => some x
  | (i,b)::xs => do
    let e ← es[i]?
    if src e == x then follow es (child e b) xs else none

private theorem followSound (valid : Valid v es) (hit : follow es x xs = some y) :
    SignedWalk (fun a : Value => a) (v x) (xs.map Prod.snd) (v y) := by
  induction xs generalizing x with
  | nil => cases hit; exact .nil
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    obtain ⟨e,he,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest
    next same =>
      have eq : v (src e) = arrow (v (dom e)) (v (cod e)) := valid e (List.mem_of_getElem? he)
      rw [beq_iff_eq.mp same] at eq
      cases b
      · exact .input eq (ih rest)
      · exact .output eq (ih rest)
    next => contradiction

def cycle (m : Term) (xs : List Merge) (x : Nat) (p : List Move) : Bool :=
  oddInputs (p.map Prod.snd) &&
  ((replay (graph [] 0 m).2 xs).bind fun es => follow es x p) == some x

theorem excludes (sc : Q001Basis.InScope 0 m) (ok : cycle m xs x p = true) :
    ¬ Positive.Typable m := by
  rintro ⟨_,a,_,typed⟩
  have closed : Positive.HasType [] m a := (old% Q110OuterCall restrictSource) typed sc (by omega)
  have laws := Q038SourceSemantics.sourceEquations closed (fun _ _ => False)
  obtain ⟨v,_,all⟩ := (old% Q120Negative allocate) m (g := [])
    (v := fun _ _ => False) (show ∀ i ∈ ([] : List Nat), i < 0 by simp) laws
  obtain ⟨odd,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,merges,path⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp hit)
  have good := replaySound (all v (fun _ _ => rfl)).2 merges
  exact noOddSignedCycle (followSound good path) odd

inductive Hint where
  | negative (steps : List Merge) (start : Nat) (walk : List Move)
  | typed (cert : Evidence)

def verified (m : Term) : Hint → Bool
  | .negative steps start walk => cycle m steps start walk
  | .typed cert => target m cert

theorem solve {entries : List (Term × Hint)} (ok : entries.all (fun p : Term × Hint => verified p.1 p.2) = true) :
    Resolved (entries.map Prod.fst) := by
  intro m mem h
  obtain ⟨⟨t,hint⟩,hit,rfl⟩ := List.mem_map.mp mem
  have checked : verified t hint = true := List.all_eq_true.mp ok _ hit
  cases hint with
  | negative => exact (excludes h.1 checked h.2.2.1).elim
  | typed c => exact (targetSound (e := c) checked).resolve_right h.2.2.2

theorem done (h : Resolved ms) (eq : ts = ms) : Resolved ts := eq ▸ h

end Problem5.Work.Q120Hints
