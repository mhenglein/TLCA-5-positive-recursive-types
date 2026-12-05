import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q034NeutralObserver

open Omega Q001Basis Q031FixedObserver
open Q027NormalTest (P)

private abbrev bot := Q025UniversalDomains.bottom
private theorem pk : HasKind [] P .star := .all (.arr (.var rfl) (.var rfl))

inductive Shape where
  | flexible | marker | value | blocked
  deriving DecidableEq

private def wrap : Shape → Shape
  | .blocked => .blocked
  | _ => .value

private def use (f u : Shape) : Shape :=
  if u = .blocked then .blocked else
    match f with
    | .flexible => .flexible
    | .marker => if u = .flexible then .flexible else .value
    | _ => .blocked

def classify (i : Nat) : Term → Shape
  | .var j => if i = j then .marker else .flexible
  | .lam b => wrap (classify (i+1) b)
  | .app f u => use (classify i f) (classify i u)

private def Meaning (g : List Ty) (m : Term) : Shape → Prop
  | .flexible => ∀ t, HasKind [] t .star → HasType [] g m t
  | .marker => HasType [] g m P
  | .value => ∃ t, HasType [] g m t
  | .blocked => True

private theorem someType (sem : Meaning g m s) (ok : s ≠ .blocked) : ∃ t, HasType [] g m t := by
  cases s with
  | flexible => exact ⟨P, sem P pk⟩
  | marker => exact ⟨P,sem⟩
  | value => exact sem
  | blocked => contradiction

private theorem useMeaning (hf : Meaning g f sf) (hu : Meaning g u su) :
    Meaning g (.app f u) (use sf su) := by
  by_cases bad : su = .blocked
  · simp [use,bad,Meaning]
  obtain ⟨a,arg⟩ := someType hu bad
  cases sf with
  | flexible =>
    simp only [use,if_neg bad,Meaning]
    exact fun t kt => .app (hf _ (.arr (Q012.resultKind arg) kt)) arg
  | marker =>
    have call {t} (h : HasType [] g u t) : HasType [] g (.app f u) t :=
      .app (HasType.inst hf (Q012.resultKind h)) h
    by_cases flex : su = .flexible
    · cases flex
      exact fun t kt => call (hu t kt)
    · simpa only [use, if_neg bad, if_neg flex, Meaning] using
        (show ∃ t, HasType [] g (.app f u) t from ⟨a,call arg⟩)
  | value | blocked => simp [use,bad,Meaning]

private theorem sound (m : Term) (sc : InScope n m)
    (look : ∀ (j : Nat), j < n → g[j]? = some (if i = j then P else bot)) :
    Meaning g m (classify i m) := by
  induction m generalizing n i g with
  | var j =>
    have entry := look j sc
    by_cases same : i = j
    · simp only [classify,if_pos same,Meaning]
      exact .var (by simpa [same] using entry) pk
    · simp only [classify,if_neg same,Meaning]
      intro t kt
      have v : HasType [] g (.var j) bot := .var (by simpa [same] using entry) Q025UniversalDomains.bottomKind
      exact .inst v kt
  | lam b ih =>
    have sub := ih (n := n+1) (i := i+1) (g := bot :: g) sc (by
      intro j lt
      cases j with
      | zero => simp
      | succ j => simpa using look j (Nat.lt_of_succ_lt_succ lt))
    by_cases bad : classify (i+1) b = .blocked
    · simp [classify,bad,wrap,Meaning]
    · obtain ⟨t,body⟩ := someType sub bad
      have ok : wrap (classify (i+1) b) = .value := by cases e : classify (i+1) b <;> simp_all [wrap]
      exact (show Meaning g (.lam b) (wrap (classify (i+1) b)) from ok ▸
        (show ∃ t, HasType [] g (.lam b) t from ⟨_, .lam Q025UniversalDomains.bottomKind body⟩))
  | app f u hf hu => exact useMeaning (hf sc.1 look) (hu sc.2 look)

/-- A literal subterm (z (λx.e)) u, with the index of z shifted under each binder. -/
def Site (i : Nat) : Term → Prop
  | .var _ => False
  | .lam b => Site (i+1) b
  | .app f u => (∃ b, f = .app (.var i) (.lam b)) ∨ Site i f ∨ Site i u

private def isLam : Term → Bool
  | .lam _ => true
  | _ => false

private theorem noMark (m : Term) (hn : Q029NormalSpine.Normal m) (none : occurrences i m = 0) :
    classify i m = (if isLam m then .value else .flexible) := by
  induction m generalizing i with
  | var j =>
    by_cases same : i = j <;> simp_all [classify,occurrences,isLam]
  | lam b ih =>
    change wrap (classify (i+1) b) = .value
    rw [ih hn none]
    cases isLam b <;> rfl
  | app f u hf hu =>
    change occurrences i f + occurrences i u = 0 at none
    have ef := hf hn.1 (by omega : occurrences i f = 0)
    have eu := hu hn.2.1 (by omega : occurrences i u = 0)
    have nf : isLam f = false := by
      cases f with
      | var | app => rfl
      | lam => exact False.elim (hn.2.2 _ rfl)
    change use (classify i f) (classify i u) = .flexible
    rw [ef,eu,nf]
    cases isLam u <;> rfl

private theorem markerShape (h : classify i f = .marker) : f = .var i := by
  cases f with
  | var j => by_cases e : i = j <;> simp_all [classify]
  | lam b => cases e : classify (i+1) b <;> simp_all [classify,wrap]
  | app f u => cases e : classify i f <;> cases v : classify i u <;> simp_all [classify,use]

private theorem valueHead (hv : classify i f = .value) (nl : ∀ b, f ≠ .lam b) :
    ∃ u, f = .app (.var i) u ∧ classify i u ≠ .flexible := by
  cases f with
  | var j => simp [classify] at hv; split at hv <;> contradiction
  | lam b => exact False.elim (nl _ rfl)
  | app f u =>
    cases ef : classify i f <;> cases eu : classify i u <;> simp_all [classify,use]
    all_goals exact ⟨u,⟨markerShape ef,rfl⟩,by simp [eu]⟩

private theorem accepted (m : Term) (hn : Q029NormalSpine.Normal m)
    (once : occurrences i m ≤ 1) (no : ¬ Site i m) : classify i m ≠ .blocked := by
  induction m generalizing i with
  | var j => simp [classify]; split <;> decide
  | lam b ih =>
    have h := ih hn once no
    cases eq : classify (i+1) b <;> simp_all [classify,wrap]
  | app f u hf hu =>
    change occurrences i f + occurrences i u ≤ 1 at once
    have af := hf hn.1 (by omega : occurrences i f ≤ 1) (fun s => no (Or.inr (Or.inl s)))
    have au := hu hn.2.1 (by omega : occurrences i u ≤ 1) (fun s => no (Or.inr (Or.inr s)))
    have nf : classify i f ≠ .value := by
      intro v
      obtain ⟨x,ex,nx⟩ := valueHead v hn.2.2
      subst f
      simp [occurrences] at once
      have shape := noMark x hn.1.2.1 (by omega : occurrences i x = 0)
      cases x with
      | var | app => exact nx shape
      | lam e => exact no (Or.inl ⟨e,rfl⟩)
    cases ef : classify i f <;> cases eu : classify i u <;> simp_all [classify,use]

private theorem structural (m : Term) (h : Q027NormalTest.Normal m) : Q029NormalSpine.Normal m := by
  induction m with
  | var => trivial
  | lam b ih => exact ih (fun _ step => h _ (.lam step))
  | app f u hf hu =>
    refine ⟨hf (fun _ step => h _ (.left step)),hu (fun _ step => h _ (.right step)),?_⟩
    rintro b rfl
    exact h _ .root

/-- Across all sizes, the absence of this syntactic site gives an actual Fω typing. -/
theorem typesWithoutSite (sc : InScope 1 b) (hn : Q029NormalSpine.Normal b)
    (uses : occurrences 0 b ≤ 1) (no : ¬Site 0 b) :
    ∃ t, HasType [] [] (.lam b) (.arr P t) ∧ HasType [] [] (.app observer (.lam b)) t := by
  have sem := sound (g := [P]) (i := 0) b sc (by
    intro j lt
    obtain rfl : j = 0 := by omega
    rfl)
  obtain ⟨t,ht⟩ := someType sem (accepted b hn uses no)
  have v : HasType [] [] (.lam b) (.arr P t) := .lam pk ht
  have kt := Q012.resultKind v
  exact ⟨t,v,.app (.lam kt (.app (.var rfl kt) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))) v⟩

/-- Every fixed-observer separator in the complete one-use class contains the site. -/
theorem requiredSite (hn : Q027NormalTest.Normal (.lam b)) (uses : occurrences 0 b = 1)
    (hp : Positive.HasType [] (.app observer (.lam b)) a) (bad : ¬Typable (.app observer (.lam b))) :
    Site 0 b := by
  by_cases present : Site 0 b
  · exact present
  · obtain ⟨t,_,ht⟩ := typesWithoutSite (scopeOfPositive hp).2
      (structural (.lam b) hn) (Nat.le_of_eq uses) present
    exact False.elim (bad ⟨[],[],t,by simp,ht⟩)

theorem siteCriterion : Target.Separation ↔
    ∃ b j a, Site 0 b ∧ occurrences 0 b = 1 ∧ Q027NormalTest.Normal (.lam b) ∧
      SimplyTyped [] (.lam b) j ∧ Positive.HasType [] (.app observer (.lam b)) a ∧
      ¬Typable (.app observer (.lam b)) := by
  rw [fixedObserver]
  constructor
  · rintro ⟨b,j,a,one,hn,st,pos,bad⟩
    exact ⟨b,j,a,requiredSite hn one pos bad,one,hn,st,pos,bad⟩
  · rintro ⟨b,j,a,_,one,hn,st,pos,bad⟩
    exact ⟨b,j,a,one,hn,st,pos,bad⟩

/-- Multiple arguments are harmless when the first is the ordinary bound variable y. -/
theorem neutralFirstControl :
    ∃ t, HasType [] [] (.app observer (.lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0))))) t := by
  let b := Term.lam (.app (.app (.var 1) (.var 0)) (.var 0))
  have sc : InScope 1 b := by simp [b,InScope]
  have hn : Q029NormalSpine.Normal b := by simp [b,Q029NormalSpine.Normal]
  have no : ¬ Site 0 b := by simp [b,Site]
  obtain ⟨t,_,ht⟩ := typesWithoutSite sc hn (by decide) no
  exact ⟨t,ht⟩

/-- The syntactic site alone does not force failure. Both arguments can be I. -/
theorem siteCanType :
    Site 0 (.app (.app (.var 0) Term.identity) Term.identity) ∧
    HasType [] [] (.app observer (.lam (.app (.app (.var 0) Term.identity) Term.identity))) P := by
  refine ⟨Or.inl ⟨.var 0,rfl⟩,?_⟩
  have kp : HasKind [] (.arr P P) .star := .arr pk pk
  have idp {g} : HasType [] g Term.identity P := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have idArrow {g} : HasType [] g Term.identity (.arr P P) := .lam pk (.var rfl pk)
  have z : HasType [] [P] (.var 0) P := .var rfl pk
  have head : HasType [] [P] (.var 0) (.arr (.arr P P) (.arr P P)) := .inst z kp
  have v : HasType [] [] (.lam (.app (.app (.var 0) Term.identity) Term.identity)) (.arr P P) :=
    .lam pk (.app (.app head idArrow) idp)
  exact .app (.lam kp (.app (.var rfl kp) idp)) v

end Problem5.Work.Q034NeutralObserver
