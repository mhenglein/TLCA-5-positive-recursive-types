import Problem5.Work.Q097PendingOmega
import Problem5.Work.Q097PendingSource
import Problem5.Work.Q075Origin

namespace Problem5.Work.Q097ExposedForm

open Q013 (renameTerm)
open Q062SpineReplay (apps)
open Q097PendingSupply (Move Moves)
open Q039LinearExpansion (Context)
open Q062PrincipalGraph (Occ)
open Q075Origin (pending)

/-- Applications with a variable in function position after peeling the spine. -/
inductive Neutral : Term → Prop where
  | var : Neutral (.var i)
  | app : Neutral f → Neutral (.app f u)

/-- Every application calls either a variable-headed spine or a literal lambda. -/
def Exposed : Term → Prop
  | .var _ => True
  | .lam b => Exposed b
  | .app f u => Exposed f ∧ Exposed u ∧ (Neutral f ∨ ∃ b, f = .lam b)

/-- Normalize the syntax with its pending arguments. Shift only arguments that
    cross a binder. The recursive calls are on proper subterms of the first input. -/
def expose : Term → List Term → Term
  | .var i, us => apps (.var i) us
  | .app f u, us => expose f (expose u [] :: us)
  | .lam b, [] => .lam (expose b [])
  | .lam b, u :: us => .app (.lam (expose b (us.map (renameTerm Nat.succ)))) u

private theorem trans (p : Moves m n) (q : Moves n k) : Moves m k := by
  induction p with
  | refl => exact q
  | next e _ ih => exact .next e (ih q)

private theorem ctx (c : Context) (ps : Moves m n) : Moves (c.fill m) (c.fill n) := by
  induction ps with
  | refl => exact .refl
  | next p _ ih => exact .next (Q097PendingSupply.inContext c p) ih

private theorem headSteps (us : List Term) (ps : Moves m n) : Moves (apps m us) (apps n us) := by
  induction us generalizing m n with
  | nil => exact ps
  | cons u us ih => exact ih (ctx (.left .hole u) ps)

/-- The algorithm is reachable by contextual argument moves alone. -/
theorem exposesByMoves (m : Term) (us : List Term) : Moves (apps m us) (expose m us) := by
  induction m generalizing us with
  | var => exact .refl
  | app f u hf hu =>
    have arg := ctx (.right f .hole) (hu [])
    exact trans (headSteps us arg) (hf (expose u [] :: us))
  | lam b ih =>
    cases us with
    | nil => exact ctx (.lam .hole) (ih [])
    | cons u us =>
      exact .next (.root b u us) (ctx (.left (.lam .hole) u) (ih (us.map (renameTerm Nat.succ))))

private theorem renameNeutral (h : Neutral m) (r : Nat → Nat) : Neutral (renameTerm r m) := by
  induction h with
  | var => exact .var
  | app _ ih => exact .app ih

private theorem renameExposed (m : Term) (h : Exposed m) (r : Nat → Nat) : Exposed (renameTerm r m) := by
  induction m generalizing r with
  | var => trivial
  | lam b ih => exact ih h (upRen r)
  | app f u hf hu =>
    refine ⟨hf h.1 r,hu h.2.1 r,?_⟩
    rcases h.2.2 with e|⟨b,rfl⟩
    · exact Or.inl (renameNeutral e _)
    · exact Or.inr ⟨_,rfl⟩

private theorem neutralSpine (nf : Neutral f) (good : Exposed f) (xs : List Term)
    (args : ∀ v ∈ xs, Exposed v) : Exposed (apps f xs) := by
  induction xs generalizing f with
  | nil => exact good
  | cons u xs ih =>
    exact ih (.app nf) ⟨good,args u (.head _),Or.inl nf⟩ (fun v hv => args v (.tail _ hv))

theorem exposes (m : Term) (us : List Term) (args : ∀ u ∈ us, Exposed u) : Exposed (expose m us) := by
  induction m generalizing us with
  | var i => exact neutralSpine (.var (i := i)) trivial us args
  | app f u hf hu =>
    apply hf
    intro t ht
    rcases List.mem_cons.mp ht with rfl|hv
    · exact hu [] (by simp)
    · exact args t hv
  | lam b ih =>
    cases us with
    | nil => exact ih [] (by simp)
    | cons u us =>
      refine ⟨ih _ ?_,args u (.head _),Or.inr ⟨_,rfl⟩⟩
      intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact renameExposed v (args v (.tail _ hv)) Nat.succ

private theorem atSite (normal : Exposed M) (p : Occ M m) :
    Exposed m ∧ (0 < pending p → Neutral m ∨ (pending p = 1 ∧ ∃ b, m = .lam b)) := by
  induction p with
  | here => exact ⟨normal,by simp [pending]⟩
  | body p ih =>
    refine ⟨ih.1,?_⟩
    intro live
    have hp : 0 < pending p := by simp only [pending,Nat.pred_eq_sub_one] at live; omega
    rcases ih.2 hp with neu|⟨eq,_⟩
    · cases neu
    · simp [pending,eq] at live
  | arg _ ih => exact ⟨ih.1.2.1,by simp [pending]⟩
  | fn p ih =>
    refine ⟨ih.1.1,?_⟩
    intro _
    rcases ih.1.2.2 with neu|⟨b,eq⟩
    · exact Or.inl neu
    · refine Or.inr ⟨?_,⟨b,eq⟩⟩
      have zero : pending p = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro live
        rcases ih.2 live with neu|⟨_,_,bad⟩
        · cases neu with
          | app fn => rw [eq] at fn; cases fn
        · cases bad
      simp [pending,zero]

/-- Every lambda with an outstanding argument is the immediate function of its
    own literal redex and has exactly one pending argument. -/
theorem literalSupply (normal : Exposed M) (p : Occ M (.lam b)) (live : 0 < pending p) :
    pending p = 1 ∧ ∃ (u : Term) (q : Occ M (.app (.lam b) u)), p = .fn q := by
  have one := (atSite normal p).2 live
  have count := one.elim (fun h => nomatch h) And.left
  refine ⟨count,?_⟩
  cases p with
  | here | arg => contradiction
  | fn q => exact ⟨_,q,rfl⟩
  | body q =>
    have hq : 0 < pending q := by simp only [pending,Nat.pred_eq_sub_one] at live; omega
    rcases (atSite normal q).2 hq with neu|⟨eq,_⟩
    · cases neu
    · simp [pending,eq] at live

/-- Global TLCA separation is equivalent to separation by a subject whose
    syntactically supplied lambdas are all immediate redex functions. -/
theorem separationIffExposed : Target.Separation ↔
    ∃ m, Exposed m ∧ Positive.Typable m ∧ ¬ Omega.Typable m := by
  constructor
  · rintro ⟨m,⟨g,t,ok,h⟩,no⟩
    have steps := exposesByMoves m []
    exact ⟨expose m [],exposes m [] (by simp),⟨g,t,ok,Q097PendingSource.sourceForward steps h⟩,
      fun ht => no (Q097PendingOmega.typableOriginal steps ht)⟩
  · rintro ⟨m,_,pos,no⟩
    exact ⟨m,pos,no⟩

theorem inclusionIffExposed : Target.Inclusion ↔
    ∀ m, Exposed m → Positive.Typable m → Omega.Typable m := by
  constructor
  · intro h m _ pos
    exact h m pos
  · intro h m
    rintro ⟨g,t,ok,pos⟩
    have steps := exposesByMoves m []
    apply Q097PendingOmega.typableOriginal steps
    exact h _ (exposes m [] (by simp)) ⟨g,t,ok,Q097PendingSource.sourceForward steps pos⟩

end Problem5.Work.Q097ExposedForm
