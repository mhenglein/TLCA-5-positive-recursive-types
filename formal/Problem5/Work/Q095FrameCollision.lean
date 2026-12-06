import Problem5.Work.Q084SupplierSpine
import Problem5.Work.Q075OriginTrees

namespace Problem5.Work.Q095FrameCollision

open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex)
open Q062PrincipalGraph (Occ embedSite)
open Q071Principal (Literal Vertex vertex Edge Producer Selected Linked)
open Q071ProducerEdges (ConflictAt Link)
open Q073Reduction (AtMostTwo)
open Q075Origin (pending)
open Q076Contraction (slot operand)
open Q084SupplierSpine (Frame)

/-! A small graph-side checkpoint for Q095.

The full external-frame question asks whether two unmatched frames can have
selected inputs while the selected redex still has at most two conflict heads.
The collision theorem from the neighbouring external-supplier work reduces
that question to the case where the two frame heads are equal.  This file
records the exact kernel-checked consequences of that equality.  In
particular, the common selected input is neither conflict head.  The remaining
case is therefore genuinely different from another three-head argument: its
shared input is selected but non-conflicting.
-/

private abbrev E (M : Term) := Edge (Literal M)
private abbrev P (M : Term) := Producer (Literal M)
private abbrev S (M : Term) := Selected M
private abbrev C (M : Term) := ConflictAt (E M) (P M) (S M)

/-- Equal producer heads have equal inputs and outputs in the principal graph. -/
theorem sameFrameArrow
    {M : Term} {h a b d c : Vertex (Literal M)}
    (first : C M h a b) (second : C M h d c) : a = d ∧ b = c := by
  exact Q071Principal.deterministic (Literal M) first.1 first.2.2.1 second.2.2.1

private theorem noSelf (pos : Positive.HasType [] M ty)
    (bad : C M h a b) (same : a = h) : False := by
  obtain ⟨v, _, laws⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨vals, real⟩ := Q071Principal.realized (Literal M) (v := v) laws
  have self : Link (E M) (P M) (S M) h h :=
    by
      subst a
      exact ⟨h, b, h, b, bad, bad, .refl⟩
  exact Q071ProducerEdges.noSelfLink (vals := vals) real self

private theorem noReciprocalAtTwo (pos : Positive.HasType [] M ty)
    (two : AtMostTwo M) (outer : C M o h b)
    (frame : C M h a c) (same : a = o) : False := by
  have forward : Linked M o h := by
    exact ⟨h, b, a, c, outer, frame, .refl⟩
  have backward : Linked M h o := by
    refine ⟨a, c, h, b, frame, outer, ?_⟩
    rw [same]
    exact .refl
  exact Q075OriginTrees.noReciprocal pos two forward backward

/--
If a selected unmatched-frame collision shares the supplied redex's remaining
conflict class, deterministic arrows force one selected input.  That input is
not either conflict head.  This is the exact residual left by the two-head
bound, and is independent of the spelling of the supplier or client.

The outer conflict is written with the selected operand class `h` as its
input.  The separate `collisionInputNotConflict` theorem below adds the
standard distinction between the supplied redex head and an unmatched frame.
-/
theorem collisionInputAvoidsHeads
    (pos : Positive.HasType [] M ty) (two : AtMostTwo M)
    {o h h' a b c : Vertex (Literal M)}
    (outer : C M o h h') (frame : C M h a b)
    (_second : C M h a c)
    : a ≠ h ∧ a ≠ o := by
  constructor
  · intro same
    exact noSelf pos frame same
  · intro same
    exact noReciprocalAtTwo pos two outer frame same

/-- The previous residual stated with two frame records rather than a shared
input.  This is the form used when replaying two distinct positions. -/
theorem collisionInputAvoidsHeadsOfEqualHead
    (pos : Positive.HasType [] M ty) (two : AtMostTwo M)
    {o h h' a b d c : Vertex (Literal M)}
    (outer : C M o h h') (first : C M h a b) (second : C M h d c)
    : a = d ∧ a ≠ h ∧ a ≠ o := by
  have same := sameFrameArrow first second
  obtain ⟨sameIn, _⟩ := same
  subst d
  exact ⟨rfl, (collisionInputAvoidsHeads pos two outer first second).1,
    (collisionInputAvoidsHeads pos two outer first second).2⟩

/-- The common input cannot itself be another conflict under the same bound. -/
theorem collisionInputNotConflict
    (pos : Positive.HasType [] M ty) (two : AtMostTwo M)
    {o h h' a b c : Vertex (Literal M)}
    (outer : C M o h h') (frame : C M h a b)
    (_second : C M h a c) (apart : o ≠ h)
    (inputConflict : C M a x y) : False := by
  have avoided := collisionInputAvoidsHeads pos two outer frame _second
  obtain ⟨_, _, cover⟩ := two
  have oh := cover outer
  have fh := cover frame
  have ih := cover inputConflict
  rcases oh with oh | oh <;> rcases fh with fh | fh <;> rcases ih with ih | ih <;>
    grind

end Problem5.Work.Q095FrameCollision
