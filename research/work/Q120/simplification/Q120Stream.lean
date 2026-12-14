import Problem5.Work.Q120Hints

namespace Problem5.Work.Q120Stream
open Q115ShapeTyping (Shape)
open Q120Kernel (Done Resolved remaining)
open Q120Hints (Hint verified)

/-- Consume exactly one hint per generated term, including the empty case. -/
def check : List Term → List Hint → Bool
  | [], [] => true
  | m::ms, h::hs => verified m h && check ms hs
  | _, _ => false

theorem sound (ok : check ms hs = true) : Resolved ms := by
  induction ms generalizing hs with
  | nil => exact Q120Kernel.nil
  | cons t ts ih =>
    cases hs with
    | nil => contradiction
    | cons hint rest =>
      obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
      have first : Resolved [t] :=
        Q120Hints.solve (entries := [(t,hint)]) (by simpa using one)
      exact Q120Kernel.appendResolved first (ih tail)

open Q001Basis (closeTerm)
open Q120Pair (IsAnswer)

local macro "old%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev surface := old% Q120Coverage surface
private abbrev closeShape := old% Q115ShapeCover closeShape
private abbrev infer := old% Q110FiniteTyping infer
private abbrev bot := old% Q110FiniteTyping Scheme.bot

/-- Give all outer variables bottom at once. No test of how an outer
    variable is used is needed for the abstraction rule. -/
private theorem openBody (hit : (infer 18 (List.replicate k bot) b).isSome = true) :
    Omega.Typable (closeTerm k b) := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hit
  have typed : (old% Q110FiniteTyping Typed) [] (List.replicate k bot) b a :=
    (old% Q110FiniteTyping inferSound) 18 ha
  apply (old% Q110OuterCall closeBottom)
  change Omega.HasType [] ((List.replicate k bot).map (old% Q110FiniteTyping Scheme.code)) b _ at typed
  rw [List.map_replicate] at typed
  exact typed

/-- A weaker uniform test can only add work. The open-body test can
    omit a term only if it has an actual target derivation. -/
def residual (k : Nat) (s : Shape) : List Term :=
  let c := closeShape k s
  if (Q120Flexible.rank c).isSome || (Q120Arity.rank 18 c).isSome then []
  else (surface k false s).filterMap fun b =>
    if (infer 18 (List.replicate k bot) b).isSome then none else some (closeTerm k b)

private theorem retained (h : IsAnswer m) (mem : m ∈ remaining k s) : m ∈ residual k s := by
  rw [remaining] at mem
  split at mem
  · contradiction
  next hard =>
    obtain ⟨b,hb,eq⟩ := List.mem_filterMap.mp mem
    dsimp only at eq
    split at eq
    · contradiction
    · cases eq
      rw [residual]
      split
      next easy =>
        apply False.elim
        apply hard
        rcases Bool.or_eq_true_iff.mp easy with left | right
        · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr left)))
        · exact Bool.or_eq_true_iff.mpr (.inr right)
      next =>
        have miss : (infer 18 (List.replicate k bot) b).isSome ≠ true :=
          fun hit => h.2.2.2 (openBody hit)
        exact List.mem_filterMap.mpr ⟨b,hb,by simp [miss]⟩

theorem fast {k : Nat} {ss : List Shape} {hs : List Hint}
    (ok : check (ss.flatMap (residual k)) hs = true) : Done k ss := by
  intro m mem h
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp mem
  exact sound ok m (List.mem_flatMap.mpr ⟨s,hs,retained h hm⟩) h

end Problem5.Work.Q120Stream
