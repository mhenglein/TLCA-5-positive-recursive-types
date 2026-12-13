import Lean
import Problem5.Work.Q110OuterCall
import Problem5.Work.Q061AliasExpansion

namespace Problem5.Work.Q110Head
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion Q110OuterCall
open Q031FixedObserver (occurrences)
open Q025UniversalDomains (bottom bottomKind)
open Q013 (Beta)
open Omega

/-- Minimal among closed competitors, regardless of their number of leading binders. -/
structure Least (m : Term) : Prop where
  closed : InScope 0 m
  sep : Separates m
  least : ∀ w, InScope 0 w → Separates w → nodes m ≤ nodes w

/-- A path through application children only. -/
inductive Frame where
  | hole
  | left (c : Frame) (u : Term)
  | right (f : Term) (c : Frame)

def Frame.fill : Frame → Term → Term
  | .hole, m => m
  | .left c u, m => .app (c.fill m) u
  | .right f c, m => .app f (c.fill m)

private theorem Frame.size (c : Frame) (m : Term) : nodes m ≤ nodes (c.fill m) := by
  induction c <;> simp only [fill, nodes] <;> omega

private theorem Frame.smaller (c : Frame) (lt : nodes n < nodes m) :
    nodes (c.fill n) < nodes (c.fill m) := by
  induction c <;> simp only [fill, nodes] <;> omega

private theorem Frame.step (c : Frame) (s : Beta m n) : Beta (c.fill m) (c.fill n) := by
  induction c with
  | hole => exact s
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

private theorem Frame.replace (c : Frame) (r : Replace k 0 m n) :
    Replace k 0 (c.fill m) (c.fill n) := by
  induction c with
  | hole => exact r
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

/- Use the existing opening, closing and substitution size proofs. -/
local macro "reuse%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private theorem sourceApp (h : Positive.HasType g m t) (e : m = .app f u) :
    (∃ a, Positive.HasType g f a) ∧ (∃ a, Positive.HasType g u a) := by
  induction h with
  | var | lam => cases e
  | app hf hu _ _ => cases e; exact ⟨⟨_,hf⟩,⟨_,hu⟩⟩
  | fold _ _ ih | unfold _ ih => exact ih e

private theorem Frame.source (c : Frame) (h : Positive.HasType g (c.fill m) t) :
    ∃ a, Positive.HasType g m a := by
  induction c generalizing t with
  | hole => exact ⟨_,h⟩
  | left _ _ ih => obtain ⟨_,hf⟩ := (sourceApp h rfl).1; exact ih hf
  | right _ _ ih => obtain ⟨_,hu⟩ := (sourceApp h rfl).2; exact ih hu

private theorem atBottom (sc : InScope k u) (typed : Typable (closeTerm k u)) :
    ∃ a, HasType [] (List.replicate k bottom) u a := by
  obtain ⟨_,g,_,_,h⟩ := Q001Basis.openOfClosed (n := k) typed
  obtain ⟨a,ha⟩ := bottomAt (n := max k g.length) h (Nat.le_max_right ..)
  exact ⟨a, Q001Basis.restrictTerm ha sc (by intro i hi; simp [hi, show i < max k g.length by omega])⟩

/-- Even an argument using every leading binder works at the site. -/
theorem available (sc : InScope k u) (typed : Typable (closeTerm k u)) :
    Available k 0 u := by
  intro d g _ _ env
  obtain ⟨_,h⟩ := atBottom sc typed
  have v := Q001Basis.typeSub (d' := d) (s := Ty.var) h (by simp)
  refine ⟨_, Q001Basis.restrictTerm v sc ?_⟩
  intro i hi
  rw [env i (by omega) (by omega), List.map_replicate]
  simp only [List.getElem?_replicate, if_pos hi]
  rfl

theorem argument {c : Frame} (h : Least (closeTerm k (c.fill (.app f u)))) :
    InScope k u ∧ Available k 0 u := by
  obtain ⟨g,t,len,ok,hg⟩ := (reuse% Q110OuterCall openSource) h.closed h.sep.1
  obtain ⟨_,hf⟩ := c.source hg
  obtain ⟨_,hu⟩ := (sourceApp hf rfl).2
  have sc := Q001Basis.scopeOfPositive hu
  rw [len] at sc
  refine ⟨sc,available sc ?_⟩
  obtain ⟨a,ha⟩ := Q001Basis.closePositive hu ok
  rw [len] at ha
  apply Classical.byContradiction
  intro bad
  have le := h.least _ (Q001Basis.scopeOfPositive ha) ⟨⟨[],a,by simp,ha⟩,bad⟩
  rw [closeSize,closeSize] at le
  have := c.size (.app f u)
  simp only [nodes] at this
  omega

theorem noVariable {c : Frame} (h : Least (closeTerm k (c.fill (.app (.var i) u)))) : False := by
  obtain ⟨g,t,len,_,hg⟩ := (reuse% Q110OuterCall openSource) h.closed h.sep.1
  obtain ⟨_,hf⟩ := c.source hg
  have sc := (Q001Basis.scopeOfPositive hf).1
  change i < g.length at sc
  have r := c.replace (Replace.here (Nat.zero_le i) (by omega) (argument h).2)
  obtain ⟨cl,sep,lt⟩ := shrink h.closed h.sep r
  exact (Nat.not_le_of_lt lt) (h.least _ cl sep)

private def Back (k : Nat) (m n : Term) : Prop :=
  ∀ {d g t}, HasType d g n t → Q015Reduction.Good d g →
    k ≤ g.length → Outer k 0 g → HasType d g m t

private theorem Frame.back (c : Frame) (back : Back k m n) : Back k (c.fill m) (c.fill n) := by
  intro d g t typed good len env
  generalize eq : c.fill n = w at typed
  induction typed generalizing c with
  | gen _ ih =>
    apply HasType.gen
    apply ih c (Q015Reduction.genGoodFull good _) (by simpa using len) _ eq
    intro i lo hi
    simp only [List.getElem?_map, env i lo hi]
    rfl
  | inst _ ka ih => exact .inst (ih c good len env eq) ka
  | conv _ e ka ih => exact .conv (ih c good len env eq) e ka
  | var loc ka =>
    cases c with
    | hole => simp only [fill] at eq; subst n; exact back (.var loc ka) good len env
    | left | right => cases eq
  | lam ka hb _ =>
    cases c with
    | hole => simp only [fill] at eq; subst n; exact back (.lam ka hb) good len env
    | left | right => cases eq
  | app hf hu ihf ihu =>
    cases c with
    | hole => simp only [fill] at eq; subst n; exact back (.app hf hu) good len env
    | left c u => simp only [fill,Term.app.injEq] at eq; obtain ⟨e,rfl⟩ := eq
                  exact .app (ihf c good len env e) hu
    | right f c => simp only [fill,Term.app.injEq] at eq; obtain ⟨rfl,e⟩ := eq
                   exact .app hf (ihu c good len env e)

private theorem forbid {c : Frame} (h : Least (closeTerm k (c.fill m)))
    (s : Beta m n) (lt : nodes n < nodes m) (back : Back k m n) : False := by
  obtain ⟨g,t,len,ok,hg⟩ := (reuse% Q110OuterCall openSource) h.closed h.sep.1
  have hn := Source.reduction hg (c.step s)
  have sn := Q001Basis.scopeOfPositive hn
  rw [len] at sn
  obtain ⟨a,ha⟩ := Q001Basis.closePositive hn ok
  rw [len] at ha
  have notTyped : ¬ Typable (closeTerm k (c.fill n)) := by
    intro typed
    obtain ⟨_,hb⟩ := atBottom sn typed
    apply h.sep.2
    apply (reuse% Q110OuterCall closeBottom)
    apply c.back back hb
    · intro i b loc
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? loc)
      exact bottomKind
    · simp
    · intro i lo hi
      simp [show i < k by omega]
  have le := h.least _ (Q001Basis.scopeOfPositive ha) ⟨⟨[],a,by simp,ha⟩,notTyped⟩
  rw [closeSize,closeSize] at le
  have := c.smaller lt
  omega

/-- A redex reached without crossing a further binder must duplicate. -/
theorem duplicate {c : Frame} (h : Least (closeTerm k (c.fill (redex b u)))) :
    2 ≤ occurrences 0 b := by
  apply Classical.byContradiction
  intro few
  have lt : nodes (contract b u) < nodes (redex b u) := by
    have count := (reuse% Q039LinearExpansion nodesSub) b (betaSub u) 0
      (by intro j ne; cases j <;> simp_all [betaSub,nodes])
    change nodes (contract b u) + occurrences 0 b = nodes b + occurrences 0 b * nodes u at count
    change nodes (contract b u) < nodes b + 1 + nodes u + 1
    have cases' : occurrences 0 b = 0 ∨ occurrences 0 b = 1 := by omega
    rcases cases' with eq | eq <;> simp [eq] at count <;> omega
  apply forbid h .root lt
  intro d g t ht good len env
  by_cases zero : occurrences 0 b = 0
  · obtain ⟨_,hu⟩ := (argument h).2 d g good (by omega) env
    exact erasingExpansion zero hu ht
  · exact linearExpansion (by omega) ht

theorem noAlias {c : Frame} (h : Least (closeTerm k (c.fill (redex b (.var i))))) : False := by
  have sc : i < k := (argument h).1
  have step : Q061AliasExpansion.AliasStep k (redex b (.var i)) (contract b (.var i)) :=
    .root sc
  exact forbid h step.beta (by have := step.size; omega)
    (fun ht good len _ => Q061AliasExpansion.contextExpansion ht step len good)

def nonvariable : Term → Bool
  | .var _ => false
  | _ => true

/-- Descend on both sides of every application. Stop at a local lambda. -/
def passes : Term → Bool
  | .var _ | .lam _ => true
  | .app f u =>
    (match f with
    | .var _ => false
    | .lam b => decide (2 ≤ occurrences 0 b) && nonvariable u
    | .app _ _ => true) && passes f && passes u

private def Frame.compose : Frame → Frame → Frame
  | .hole, b => b
  | .left c u, b => .left (c.compose b) u
  | .right f c, b => .right f (c.compose b)

private theorem Frame.nest (c b : Frame) (m : Term) :
    (c.compose b).fill m = c.fill (b.fill m) := by
  induction c <;> simp [compose,fill, *]

theorem required {m : Term} (h : Least (closeTerm k m)) : passes m = true := by
  suffices aux : ∀ (w : Term) (c : Frame), Least (closeTerm k (c.fill w)) → passes w = true from
    aux m .hole h
  intro w
  induction w with
  | var | lam => intros; rfl
  | app f u ihf ihu =>
    intro c least
    rw [passes.eq_def, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_,ihf (c.compose (.left .hole u)) ?_⟩, ihu (c.compose (.right f .hole)) ?_⟩
    · cases f with
      | var => exact False.elim (noVariable least)
      | app => rfl
      | lam b =>
        rw [Bool.and_eq_true]
        refine ⟨decide_eq_true (duplicate least), ?_⟩
        cases u with
        | var => exact False.elim (noAlias least)
        | app | lam => rfl
    · rw [Frame.nest]; exact least
    · rw [Frame.nest]; exact least

/-- A bare variable body has a target typing after any sufficient prefix. -/
theorem notProjection (h : Least (closeTerm k (.var i))) : False := by
  obtain ⟨g,t,len,_,hg⟩ := (reuse% Q110OuterCall openSource) h.closed h.sep.1
  have sc : i < g.length := Q001Basis.scopeOfPositive hg
  apply h.sep.2
  have hv : HasType [] (List.replicate k bottom) (.var i) bottom :=
    .var (by simp [show i < k by omega]) bottomKind
  exact (reuse% Q110OuterCall closeBottom) hv

/-- Head of the application spine, allowing zero or more trailing operands. -/
inductive Head : Term → Prop where
  | red : 2 ≤ occurrences 0 b → nonvariable u = true → Head (redex b u)
  | more : Head f → Head (.app f u)

private theorem headOfPass (f u : Term) (h : passes (.app f u) = true) : Head (.app f u) := by
  induction f generalizing u with
  | var => simp [passes] at h
  | lam b =>
    simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .red h.1.1.1 h.1.1.2
  | app f v ih _ =>
    rw [passes.eq_def, Bool.and_eq_true, Bool.and_eq_true] at h
    exact .more (ih v h.1.2)

/-- Strip a maximal prefix. The body has a duplicating head redex. -/
theorem head (h : Least (closeTerm k m)) (maximal : ∀ b, m ≠ .lam b) : Head m := by
  cases m with
  | var => exact False.elim (notProjection h)
  | lam b => exact False.elim (maximal b rfl)
  | app f u => exact headOfPass f u (required h)

theorem controls :
    passes (.app (.var 0) Term.identity) = false ∧
    passes (redex Term.identity (.app (.var 0) (.var 0))) = false ∧
    passes (redex (.app (.var 0) (.var 0)) (.var 0)) = false ∧
    passes (redex (.app (.var 0) (.var 0)) (.lam (.app (.var 1) (.var 0)))) = true ∧
    passes (.app (redex (.app (.var 0) (.var 0)) Term.identity)
      (redex (.var 0) Term.identity)) = false := by decide +kernel

end Problem5.Work.Q110Head
