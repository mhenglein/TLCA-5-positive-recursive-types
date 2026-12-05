import Problem5.Work.Q074Iterator
import Problem5.Work.Q073Reduction

namespace Problem5.Work.Q074Anchors

open Problem5
open Omega
open Q010
open Q074Iterator
open Q038SourceSemantics
open Q062PrincipalGraph
open Q071ProducerEdges
open Q071Principal
open Q072CanonicalCut
open Q073Reduction

/-- The four lambda occurrences of the unreduced iterator family, plus the
    unused variable type used for the second K binder. -/
inductive Anchor where
  | outer
  | loop
  | kestrel
  | value
  | bottom
  deriving DecidableEq, Repr

def arrow (v a b : Anchor) : Prop :=
  (v = .outer ∧ a = .value ∧ b = .value) ∨
  (v = .loop ∧ a = .kestrel ∧ b = .value) ∨
  (v = .kestrel ∧ a = .value ∧ b = .value) ∨
  (v = .value ∧ a = .bottom ∧ b = .value)

def producer : Anchor → Prop
  | .bottom => False
  | _ => True

def consumer : Anchor → Prop
  | .loop | .kestrel => True
  | _ => False

def iterLabel : (n : Nat) → Site (iterTerm (.var 0) (.var 1) n) → Anchor
  | 0, .result => .value
  | n + 1, .result => .value
  | n + 1, .fn _ => .kestrel
  | n + 1, .arg q => iterLabel n q

def innerKLabel : Site (.lam (.var 1)) → Anchor
  | .result => .value
  | .binder => .bottom
  | .body _ => .value

def kLabel : Site Term.kestrel → Anchor
  | .result => .kestrel
  | .binder => .value
  | .body q => innerKLabel q

def loopLabel (n : Nat) : Site (.lam (iterTerm (.var 0) (.var 1) n)) → Anchor
  | .result => .loop
  | .binder => .kestrel
  | .body q => iterLabel n q

def applicationLabel (n : Nat) :
    Site (.app (.lam (iterTerm (.var 0) (.var 1) n)) Term.kestrel) → Anchor
  | .result => .value
  | .fn q => loopLabel n q
  | .arg q => kLabel q

def iteratorLabel (n : Nat) : Site (iterator n) → Anchor
  | .result => .outer
  | .binder => .value
  | .body q => applicationLabel n q

def loopSite (n : Nat) : Site (iterator n) := .body (.fn .result)

def kestrelSite (n : Nat) : Site (iterator n) := .body (.arg .result)

def valueSite (n : Nat) : Site (iterator n) := .body (.arg (.body .result))

theorem loopSiteLabel (n : Nat) : iteratorLabel n (loopSite n) = .loop := by
  rfl

theorem kestrelSiteLabel (n : Nat) : iteratorLabel n (kestrelSite n) = .kestrel := by
  rfl

theorem valueSiteLabel (n : Nat) : iteratorLabel n (valueSite n) = .value := by
  rfl

theorem iterLabelResult (n : Nat) : iterLabel n (.result : Site (iterTerm (.var 0) (.var 1) n)) = .value := by
  cases n <;> rfl

theorem functional : FunctionalOn arrow producer := by
  intro v a b x y _ h₁ h₂
  simp only [arrow] at h₁ h₂
  rcases h₁ with ⟨h₁v,h₁a,h₁b⟩ | ⟨h₁v,h₁a,h₁b⟩ |
    ⟨h₁v,h₁a,h₁b⟩ | ⟨h₁v,h₁a,h₁b⟩ <;>
    rcases h₂ with ⟨h₂v,h₂a,h₂b⟩ | ⟨h₂v,h₂a,h₂b⟩ |
      ⟨h₂v,h₂a,h₂b⟩ | ⟨h₂v,h₂a,h₂b⟩ <;>
    simp_all

theorem iterAnnotation (n : Nat) :
    Annotations arrow producer consumer [.kestrel, .value]
      (iterTerm (.var 0) (.var 1) n) .value := by
  induction n with
  | zero => exact .var (by rfl)
  | succ n ih =>
      exact Q071ProducerEdges.Annotations.app
        (v := Anchor.kestrel) (a := Anchor.value) (b := Anchor.value)
        (by simp [consumer]) (by simp [arrow]) (.var (by rfl)) ih

theorem kestrelAnnotation (g : List Anchor) :
    Annotations arrow producer consumer g Term.kestrel .kestrel := by
  refine Q071ProducerEdges.Annotations.lam
    (v := Anchor.kestrel) (a := Anchor.value) (b := Anchor.value)
    (by simp [producer]) (by simp [arrow]) ?_
  refine Q071ProducerEdges.Annotations.lam
    (v := Anchor.value) (a := Anchor.bottom) (b := Anchor.value)
    (by simp [producer]) (by simp [arrow]) ?_
  exact Q071ProducerEdges.Annotations.var (by simp)

theorem annotation (n : Nat) :
    Annotations arrow producer consumer [] (iterator n) .outer := by
  refine Q071ProducerEdges.Annotations.lam
    (v := Anchor.outer) (a := Anchor.value) (b := Anchor.value)
    (by simp [producer]) (by simp [arrow]) ?_
  refine Q071ProducerEdges.Annotations.app
    (v := Anchor.loop) (a := Anchor.kestrel) (b := Anchor.value)
    (by simp [consumer]) (by simp [arrow]) ?_ (kestrelAnnotation _)
  exact Q071ProducerEdges.Annotations.lam
    (v := Anchor.loop) (a := Anchor.kestrel) (b := Anchor.value)
    (by simp [producer]) (by simp [arrow]) (iterAnnotation n)

theorem iterLaws (n : Nat) :
    Laws arrow producer consumer [.kestrel, .value]
      (iterTerm (.var 0) (.var 1) n) (iterLabel n) := by
  induction n with
  | zero =>
      change ([Anchor.kestrel, Anchor.value][1]? = some Anchor.value)
      rfl
  | succ n ih =>
      simp only [iterTerm, Laws, iterLabel]
      have hresult := iterLabelResult n
      refine ⟨by simp [consumer], ?_, ?_, ?_⟩
      · rw [hresult]
        simp [arrow]
      · simp
      · simpa using ih

theorem kestrelLaws (g : List Anchor) :
    Laws arrow producer consumer g Term.kestrel kLabel := by
  change producer Anchor.kestrel ∧ arrow Anchor.kestrel Anchor.value Anchor.value ∧
    (producer Anchor.value ∧ arrow Anchor.value Anchor.bottom Anchor.value ∧
      Laws arrow producer consumer (Anchor.bottom :: Anchor.value :: g) (.var 1)
        (fun q => kLabel (.body (.body q))))
  simp [Laws, kLabel, innerKLabel, arrow, producer]

theorem laws (n : Nat) :
    Laws arrow producer consumer [] (iterator n) (iteratorLabel n) := by
  change producer Anchor.outer ∧ arrow Anchor.outer Anchor.value Anchor.value ∧
    Laws arrow producer consumer [Anchor.value]
      (.app (.lam (iterTerm (.var 0) (.var 1) n)) Term.kestrel)
      (applicationLabel n)
  refine ⟨by simp [producer], by simp [arrow], ?_⟩
  change consumer Anchor.loop ∧ arrow Anchor.loop Anchor.kestrel Anchor.value ∧
    Laws arrow producer consumer [Anchor.value]
      (.lam (iterTerm (.var 0) (.var 1) n)) (loopLabel n) ∧
    Laws arrow producer consumer [Anchor.value] Term.kestrel kLabel
  refine ⟨by simp [consumer], by simp [arrow], ?_, kestrelLaws _⟩
  simp only [Laws, loopLabel]
  refine ⟨by simp [producer], ?_, iterLaws n⟩
  rw [iterLabelResult n]
  simp [arrow]

def IsLamAt : {m : Term} → Site m → Prop
  | .var _, .result => False
  | .app _ _, .result => False
  | .lam _, .result => True
  | _, .binder => False
  | _, .body s => IsLamAt s
  | _, .fn s => IsLamAt s
  | _, .arg s => IsLamAt s

theorem embedIsLam (p : Occ M m) (s : Site m) : IsLamAt (embedSite p s) ↔ IsLamAt s := by
  induction p with
  | here => rfl
  | body p ih => exact ih (.body s)
  | fn p ih => exact ih (.fn s)
  | arg p ih => exact ih (.arg s)

theorem lamAtOfSite {s : Site M} (h : LambdaSite s) : IsLamAt s := by
  obtain ⟨b,p,rfl⟩ := h
  exact (embedIsLam p .result).2 trivial

theorem iterNoLamAt (n : Nat) (s : Site (iterTerm (.var 0) (.var 1) n)) :
    ¬ IsLamAt s := by
  induction n with
  | zero => cases s <;> simp [IsLamAt, iterTerm]
  | succ n ih =>
      cases s with
      | result => simp [IsLamAt, iterTerm]
      | fn q => cases q <;> simp [IsLamAt, iterTerm]
      | arg q => exact ih q

theorem lambdaSiteCases (n : Nat) {s : Site (iterator n)} (made : LambdaSite s) :
    s = (.result : Site (iterator n)) ∨ s = loopSite n ∨ s = kestrelSite n ∨
      s = valueSite n := by
  have lam := lamAtOfSite made
  cases s with
  | result => exact Or.inl rfl
  | binder => exact False.elim (by change False at lam; exact lam)
  | body q =>
      cases q with
      | result =>
          have impossible : False := by
            change False at lam
            exact lam
          exact impossible.elim
      | fn q =>
          cases q with
          | result => exact Or.inr (Or.inl rfl)
          | binder => exact False.elim (by change False at lam; exact lam)
          | body q => exact False.elim (iterNoLamAt n q lam)
      | arg q =>
          cases q with
          | result => exact Or.inr (Or.inr (Or.inl rfl))
          | binder => exact False.elim (by change False at lam; exact lam)
          | body q =>
              cases q with
              | result => exact Or.inr (Or.inr (Or.inr rfl))
              | binder => exact False.elim (by change False at lam; exact lam)
              | body q =>
                  cases q
                  exact False.elim (by change False at lam; exact lam)

theorem needClass {v : Anchor} (needed : Need arrow producer consumer v) :
    v = Anchor.loop ∨ v = Anchor.kestrel ∨ v = Anchor.value := by
  induction needed with
  | @call v used =>
      cases v <;> simp [consumer] at used ⊢
  | result needed _ edge ih =>
      simp only [arrow] at edge
      rcases edge with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;>
        simp_all

theorem locateConflict (n : Nat) {s : Site (iterator n)} (made : LambdaSite s)
    {a b : Anchor}
    (bad : ConflictAt arrow producer (Need arrow producer consumer)
      (iteratorLabel n s) a b) :
    s = loopSite n ∨ s = kestrelSite n := by
  obtain ⟨_, needed, edge, input⟩ := bad
  rcases lambdaSiteCases n made with rfl | rfl | rfl | rfl
  · have cls := needClass needed
    rcases cls with cls | cls | cls <;> simp_all [iteratorLabel]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have cls := needClass input
    rw [valueSiteLabel n] at edge
    simp only [arrow] at edge
    rcases edge with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;>
      simp_all [iteratorLabel, applicationLabel, kLabel, innerKLabel,
        valueSite]

abbrev loopHead (n : Nat) := vertex (Literal (iterator n)) (loopSite n)
abbrev kestrelHead (n : Nat) := vertex (Literal (iterator n)) (kestrelSite n)

/-- Every conflicting head is the class of one of the two named lambdas. -/
theorem headAtAnchor {n : Nat} {i a b : Q071Principal.Vertex (Literal (iterator n))}
    (bad : ConflictAt (Edge (Literal (iterator n))) (Producer (Literal (iterator n)))
      (Selected (iterator n)) i a b) :
    i = loopHead n ∨ i = kestrelHead n := by
  obtain ⟨s, allowed, image⟩ :=
    Q072CanonicalCut.conflictAtSites (laws n) functional
      (fun s => s = loopSite n ∨ s = kestrelSite n)
      (by
        intro s made a b bad
        exact locateConflict n made bad)
      bad
  rcases allowed with rfl | rfl
  · exact Or.inl image.symm
  · exact Or.inr image.symm

theorem iteratorAtMostTwo (n : Nat) : Q073Reduction.AtMostTwo (iterator n) :=
  ⟨loopHead n, kestrelHead n, fun bad => headAtAnchor bad⟩

end Problem5.Work.Q074Anchors
