import Problem5.Work.Q074Anchors

namespace Problem5.Work.Q074Direction

open Q071ProducerEdges
open Q074Anchors (Anchor producer consumer arrow)

private theorem outputValue (e : arrow h a b) : b = .value := by unfold arrow at e; grind

private theorem conflictingPair (h : ConflictAt arrow producer (Need arrow producer consumer) i a b) :
    (i = .loop ∧ a = .kestrel) ∨ (i = .kestrel ∧ a = .value) := by
  have hi := Q074Anchors.needClass h.2.1
  have ha := Q074Anchors.needClass h.2.2.2
  have raw := h.2.2.1
  unfold arrow at raw
  grind

private theorem endpoint (p : Through arrow producer (Need arrow producer consumer) a j) :
    j = a ∨ j = .value := by
  induction p with
  | refl => exact Or.inl rfl
  | next _ _ e _ ih => have h := outputValue e; grind

/-- The only possible link in the five-label annotation goes from the applied lambda to K. -/
theorem onlyDirection (h : Link arrow producer (Need arrow producer consumer) i j) :
    i = .loop ∧ j = .kestrel := by
  obtain ⟨a,b,c,d,first,last,path⟩ := h
  have origin := conflictingPair first
  have target := conflictingPair last
  have reach := endpoint path
  grind

open Q071Principal (Linked)
open Q074Iterator (iterator)

open Q074Anchors (loopHead kestrelHead)

/-- The two literal heads are distinct. A link exists exactly from the applied lambda to K. -/
theorem uniqueLink (n : Nat) :
    loopHead (n+1) ≠ kestrelHead (n+1) ∧
    ∀ r s, Linked (iterator (n+1)) r s ↔ r = loopHead (n+1) ∧ s = kestrelHead (n+1) := by
  obtain ⟨f,images⟩ := Q072CanonicalCut.factorSites (Q074Anchors.laws (n+1)) Q074Anchors.functional
  have left : f.map (loopHead (n+1)) = .loop :=
    (images _).trans (Q074Anchors.loopSiteLabel _)
  have right : f.map (kestrelHead (n+1)) = .kestrel :=
    (images _).trans (Q074Anchors.kestrelSiteLabel _)
  have directed {r s} (path : Linked (iterator (n+1)) r s) :
      r = loopHead (n+1) ∧ s = kestrelHead (n+1) := by
    obtain ⟨src,dst⟩ := onlyDirection (Q072CanonicalCut.mapLink f path)
    obtain ⟨_,_,_,_,head,last,_⟩ := path
    have h := Q074Anchors.headAtAnchor head
    have k := Q074Anchors.headAtAnchor last
    grind
  obtain ⟨r,s,apart,path⟩ := Q074Iterator.linkedIterator n
  obtain ⟨rfl,rfl⟩ := directed path
  refine ⟨apart, fun r s => ⟨directed, ?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact path

open Q071Principal (Edge Literal Producer Selected)
open Q074Anchors (functional)

private def calledAtZero (v : Anchor) := v = .loop

private theorem zeroAnnotation : Annotations arrow producer calledAtZero [] (iterator 0) .outer := by
  apply Annotations.lam (a := .value) (b := .value) (by trivial) (by simp [arrow])
  apply Annotations.app (use := calledAtZero) (v := .loop) (a := .kestrel) rfl (by simp [arrow])
  · exact .lam (a := .kestrel) (b := .value) (by trivial) (by simp [arrow]) (.var rfl)
  · exact .lam (a := .value) (b := .value) (by trivial) (by simp [arrow])
      (.lam (a := .bottom) (b := .value) (by trivial) (by simp [arrow]) (.var rfl))

private theorem selectedAtZero (h : Need arrow producer calledAtZero i) :
    i = .loop ∨ i = .value := by
  induction h with
  | call h => exact Or.inl h
  | result _ _ edge _ => exact Or.inr (outputValue edge)

private theorem zeroLabelsHaveNoConflict {i a b : Anchor} :
    ¬ ConflictAt arrow producer (Need arrow producer calledAtZero) i a b := by
  rintro ⟨_,head,edge,input⟩
  have h := selectedAtZero head
  have k := selectedAtZero input
  rcases edge with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp_all

/-- With no calls to the supplied K, every principal head is conflict-free. -/
theorem zeroHasNoConflict {i a b} :
    ¬ ConflictAt (Edge (Literal (iterator 0))) (Producer (Literal (iterator 0)))
      (Selected (iterator 0)) i a b := by
  intro bad
  obtain ⟨f⟩ := Q072CanonicalCut.factor zeroAnnotation functional
  exact zeroLabelsHaveNoConflict (Q072CanonicalCut.mapConflict f bad)

end Problem5.Work.Q074Direction
