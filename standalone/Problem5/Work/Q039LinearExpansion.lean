import Problem5.Work.IdentitySpectrum
import Problem5.Omega
import Problem5.Work.Q012
import Problem5.Work.Q013
import Problem5.Work.Q015Reduction
import Problem5.Work.Q031FixedObserver
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q039LinearExpansion
open Omega Q013
open Q031FixedObserver (occurrences)
private abbrev shift := Ty.rename Nat.succ
private def liftTerm (s : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => renameTerm Nat.succ (s i)
/-- Off the one distinguished variable the substitution is a renaming,
    preserving the declaration at every other index. -/
private def Apart (s : Nat → Term) (i : Nat) (old new : List Ty) : Prop :=
  ∀ j, j ≠ i → ∃ n, s j = .var n ∧ new[j]? = old[n]?
private theorem apartLam (h : Apart s i old new) (a : Ty) :
    Apart (liftTerm s) (i+1) (a :: old) (a :: new) := by
  intro j ne
  cases j with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ j =>
    obtain ⟨n,eq,found⟩ := h j (by omega)
    exact ⟨n+1,by simp [liftTerm,eq,renameTerm],found⟩
private theorem apartGen (h : Apart s i old new) :
    Apart s i (old.map shift) (new.map shift) := by
  intro j ne
  obtain ⟨n,eq,found⟩ := h j ne
  exact ⟨n,eq,by simp [List.getElem?_map,found]⟩
theorem weakenRen (h : HasType d g m a) (r : Nat → Nat)
    (keep : ∀ i, w[r i]? = g[i]?) : HasType d w (renameTerm r m) a := by
  induction h generalizing w r with
  | var loc ka => exact .var ((keep _).trans loc) ka
  | lam ka _ ih =>
    apply HasType.lam ka
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact keep i
  | app _ _ ihf ihu => exact .app (ihf r keep) (ihu r keep)
  | gen _ ih =>
    apply HasType.gen
    apply ih
    intro i
    simp [List.getElem?_map,keep]
  | inst _ ka ih => exact .inst (ih r keep) ka
  | conv _ eq ka ih => exact .conv (ih r keep) eq ka
theorem undoRen (h : HasType d w subject a) (m : Term) (r : Nat → Nat)
    (same : subject = renameTerm r m) (keep : ∀ i, w[r i]? = g[i]?) : HasType d g m a := by
  induction h generalizing m r g with
  | var loc ka =>
    cases m <;> cases same
    exact .var ((keep _).symm.trans loc) ka
  | lam ka _ ih =>
    cases m <;> cases same
    apply HasType.lam ka
    apply ih _ _ rfl
    intro i
    cases i with
    | zero => rfl
    | succ i => exact keep i
  | app _ _ ihf ihu =>
    cases m <;> cases same
    exact .app (ihf _ _ rfl keep) (ihu _ _ rfl keep)
  | gen _ ih =>
    apply HasType.gen
    apply ih _ _ same
    intro i
    simp [List.getElem?_map,keep]
  | inst _ ka ih => exact .inst (ih _ _ same keep) ka
  | conv _ eq ka ih => exact .conv (ih _ _ same keep) eq ka
private theorem unused (h : HasType d old subject t) (b : Term) (s : Nat → Term) (i : Nat)
    (same : subject = substTerm s b) (zero : occurrences i b = 0) (env : Apart s i old new) :
    HasType d new b t := by
  induction h generalizing b s i new with
  | gen _ ih => exact .gen (ih b s i same zero (apartGen env))
  | inst _ ka ih => exact .inst (ih b s i same zero env) ka
  | conv _ eq ka ih => exact .conv (ih b s i same zero env) eq ka
  | var loc ka =>
    cases b with
    | var j =>
      obtain ⟨n,e,entry⟩ := env j (by intro bad; simp [occurrences,bad] at zero)
      simp only [substTerm,e,Term.var.injEq] at same
      subst n
      exact .var (entry.trans loc) ka
    | lam | app => cases same
  | @lam d a old m v ka _ ih =>
    cases b with
    | var j =>
      obtain ⟨_,e,_⟩ := env j (by intro bad; simp [occurrences,bad] at zero)
      simp [substTerm,e] at same
    | app => cases same
    | lam inner =>
      cases same
      exact .lam ka (ih inner (liftTerm s) (i+1) rfl zero (apartLam env a))
  | app _ _ ihf ihu =>
    cases b with
    | var j =>
      obtain ⟨_,e,_⟩ := env j (by intro bad; simp [occurrences,bad] at zero)
      simp [substTerm,e] at same
    | lam => cases same
    | app f u =>
      cases same
      change occurrences i f + occurrences i u = 0 at zero
      exact .app (ihf f s i rfl (by omega) env) (ihu u s i rfl (by omega) env)
/-- Reconstruction works with any declaration from which the distinguished
    variable can receive the extracted argument type. -/
private def Factor (d : List Kind) (old : List Ty) (t : Ty) (b : Term) (s : Nat → Term) (i : Nat) :=
  ∃ a, HasType d old (s i) a ∧ ∀ new, Apart s i old new →
    HasType d new (.var i) a → HasType d new b t
private theorem hit (h : HasType d old subject t) (same : subject = substTerm s (.var j))
    (one : occurrences i (.var j) = 1) : Factor d old t (.var j) s i := by
  have eq : i = j := by simpa [occurrences] using one
  subst j
  change subject = s i at same
  exact ⟨t,same ▸ h,fun _ _ hx => hx⟩
private theorem extractOne (h : HasType d old subject t) (b : Term) (s : Nat → Term) (i : Nat)
    (same : subject = substTerm s b) (one : occurrences i b = 1) :
    Factor d old t b s i := by
  induction h generalizing b s i with
  | var loc ka =>
    cases b with
    | var => exact hit (.var loc ka) same one
    | lam | app => cases same
  | @lam d a old m v ka hm ih =>
    cases b with
    | var => exact hit (.lam ka hm) same one
    | app => cases same
    | lam inner =>
      cases same
      obtain ⟨ty,ht,rebuild⟩ := ih inner (liftTerm s) (i+1) rfl one
      refine ⟨ty,undoRen ht (s i) Nat.succ rfl (fun _ => rfl),?_⟩
      intro new env hx
      exact .lam ka (rebuild (a :: new) (apartLam env a) (weakenRen hx Nat.succ (fun _ => rfl)))
  | app hf hu ihf ihu =>
    cases b with
    | var => exact hit (.app hf hu) same one
    | lam => cases same
    | app f u =>
      cases same
      change occurrences i f + occurrences i u = 1 at one
      by_cases left : occurrences i f = 0
      · obtain ⟨a,ht,rebuild⟩ := ihu u s i rfl (by omega)
        exact ⟨a,ht,fun new env hx => .app (unused hf f s i rfl left env) (rebuild new env hx)⟩
      · obtain ⟨a,ht,rebuild⟩ := ihf f s i rfl (by omega)
        exact ⟨a,ht,fun new env hx => .app (rebuild new env hx) (unused hu u s i rfl (by omega) env)⟩
  | @gen k d m t old _ ih =>
    obtain ⟨a,ht,rebuild⟩ := ih b s i same one
    exact ⟨.all k a,.gen ht,fun new env hx =>
      .gen (rebuild (new.map shift) (apartGen env) (IdentitySpectrum.freshUniversal hx))⟩
  | inst _ ka ih =>
    obtain ⟨a,ht,rebuild⟩ := ih b s i same one
    exact ⟨a,ht,fun new env hx => .inst (rebuild new env hx) ka⟩
  | conv _ eq ka ih =>
    obtain ⟨a,ht,rebuild⟩ := ih b s i same one
    exact ⟨a,ht,fun new env hx => .conv (rebuild new env hx) eq ka⟩
def betaSub (u : Term) : Nat → Term
  | 0 => u
  | i+1 => .var i
abbrev contract (b u : Term) := substTerm (betaSub u) b
abbrev redex (b u : Term) := Term.app (.lam b) u
private theorem rootApart : Apart (betaSub u) 0 g (a :: g) := by
  intro j ne
  cases j with
  | zero => contradiction
  | succ n => exact ⟨n,rfl,rfl⟩
/-- Exact linear expansion, also for open arguments, with the given context and result. -/
theorem linearExpansion (one : occurrences 0 b = 1) (h : HasType d g (contract b u) t) :
    HasType d g (redex b u) t := by
  obtain ⟨a,hu,rebuild⟩ := extractOne h b (betaSub u) 0 rfl one
  have ka := Q012.resultKind hu
  exact .app (.lam ka (rebuild (a :: g) rootApart (.var rfl ka))) hu
theorem erasingExpansion (zero : occurrences 0 b = 0) (hu : HasType d g u a)
    (h : HasType d g (contract b u) t) : HasType d g (redex b u) t :=
  .app (.lam (Q012.resultKind hu) (unused h b (betaSub u) 0 rfl zero rootApart)) hu
/-- Compatible closure of one-use contractions and safe zero-use contractions. -/
inductive Step : Term → Term → Prop where
  | linear (one : occurrences 0 b = 1) : Step (redex b u) (contract b u)
  | erase (zero : occurrences 0 b = 0) (safe : ∀ d g, ∃ a, HasType d g u a) :
      Step (redex b u) (contract b u)
  | lam : Step b b' → Step (.lam b) (.lam b')
  | left : Step f f' → Step (.app f u) (.app f' u)
  | right : Step u u' → Step (.app f u) (.app f u')
theorem Step.beta (step : Step m n) : Beta m n := by
  induction step with
  | linear | erase => exact .root
  | lam _ ih => exact .lam ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
private theorem rootBack (step : Step m n) (h : HasType d g n t)
    (cong : (∀ b b', m = .lam b → n = .lam b' → Step b b' → HasType d g m t) ∧
      (∀ f f' u, m = .app f u → n = .app f' u → Step f f' → HasType d g m t) ∧
      (∀ f u u', m = .app f u → n = .app f u' → Step u u' → HasType d g m t)) :
    HasType d g m t := by
  cases step with
  | linear one => exact linearExpansion one h
  | erase zero safe =>
    obtain ⟨_,hu⟩ := safe d g
    exact erasingExpansion zero hu h
  | lam hb => exact cong.1 _ _ rfl rfl hb
  | left hf => exact cong.2.1 _ _ _ rfl rfl hf
  | right hu => exact cong.2.2 _ _ _ rfl rfl hu
/-- Exact backward transport through arbitrary term contexts, including binders. -/
theorem compatibleExpansion (h : HasType d g n t) (step : Step m n) :
    HasType d g m t := by
  induction h generalizing m with
  | gen _ ih => exact .gen (ih step)
  | inst _ ka ih => exact .inst (ih step) ka
  | conv _ eq ka ih => exact .conv (ih step) eq ka
  | var loc ka =>
    apply rootBack step (.var loc ka)
    exact ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
  | lam ka hb ih =>
    apply rootBack step (.lam ka hb)
    refine ⟨?_,by intros; contradiction,by intros; contradiction⟩
    rintro b b' rfl e st
    cases e
    exact .lam ka (ih st)
  | app hf hu ihf ihu =>
    apply rootBack step (.app hf hu)
    refine ⟨by intros; contradiction,?_,?_⟩
    · rintro f f' u rfl e st
      cases e
      exact .app (ihf st) hu
    · rintro f u u' rfl e st
      cases e
      exact .app hf (ihu st)
theorem typableIff (step : Step m n) : Omega.Typable m ↔ Omega.Typable n := by
  refine ⟨Q015Reduction.typableSubjectReduction step.beta,?_⟩
  rintro ⟨d,g,a,good,h⟩
  exact ⟨d,g,a,good,compatibleExpansion h step⟩
def nodes : Term → Nat
  | .var _ => 1
  | .lam b => nodes b + 1
  | .app f u => nodes f + nodes u + 1
namespace Source
end Source
namespace Control
local macro "proper" : tactic => `(tactic|
  repeat first | apply HasKind.arr | apply HasKind.all | exact HasKind.var rfl)

end Control
end Problem5.Work.Q039LinearExpansion
