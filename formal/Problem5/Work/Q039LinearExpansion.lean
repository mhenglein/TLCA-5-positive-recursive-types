import Problem5.Work.Q031FixedObserver
import Problem5.Work.IdentitySpectrum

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

private theorem weakenRen (h : HasType d g m a) (r : Nat → Nat)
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

private theorem undoRen (h : HasType d w subject a) (m : Term) (r : Nat → Nat)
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

private theorem argumentTyping (h : HasType d g z t) (e : z = .app f u) :
    ∃ a, HasType d g u a := by
  induction h with
  | var | lam => cases e
  | app hf hu _ _ => cases e; exact ⟨_,hu⟩
  | gen _ ih => obtain ⟨_,hu⟩ := ih e; exact ⟨_,.gen hu⟩
  | inst _ _ ih | conv _ _ _ ih => exact ih e

/-- In a well-kinded context the local argument premise is also necessary. -/
theorem erasingIff (zero : occurrences 0 b = 0) (good : Q015Reduction.Good d g) :
    HasType d g (redex b u) t ↔ HasType d g (contract b u) t ∧ ∃ a, HasType d g u a :=
  ⟨fun h => ⟨Q015Reduction.subjectReduction h good Beta.root,argumentTyping h rfl⟩,
    fun ⟨h,_,hu⟩ => erasingExpansion zero hu h⟩

/-- Closed, independently typable arguments can be erased anywhere. -/
theorem closedArgument (sc : Q001Basis.InScope 0 u) (hu : Omega.Typable u) :
    ∃ a, HasType d g u a := by
  obtain ⟨a,h⟩ := Q019FixedType.closedTarget sc hu
  have v := Q001Basis.typeSub (d' := d) (s := Ty.var) h (by simp)
  exact ⟨_,Q001Basis.restrictTerm v sc (by omega)⟩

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

theorem compatibleIff (good : Q015Reduction.Good d g) (step : Step m n) :
    HasType d g m t ↔ HasType d g n t :=
  ⟨fun h => Q015Reduction.subjectReduction h good step.beta, fun h => compatibleExpansion h step⟩

theorem typableIff (step : Step m n) : Omega.Typable m ↔ Omega.Typable n := by
  refine ⟨Q015Reduction.typableSubjectReduction step.beta,?_⟩
  rintro ⟨d,g,a,good,h⟩
  exact ⟨d,g,a,good,compatibleExpansion h step⟩

def nodes : Term → Nat
  | .var _ => 1
  | .lam b => nodes b + 1
  | .app f u => nodes f + nodes u + 1

private theorem nodesRen (b : Term) (r : Nat → Nat) : nodes (renameTerm r b) = nodes b := by
  induction b generalizing r <;> simp [renameTerm, nodes, *]

private theorem nodesSub (b : Term) (s : Nat → Term) (i : Nat) (off : ∀ j, j ≠ i → nodes (s j) = 1) :
    nodes (substTerm s b) + occurrences i b = nodes b + occurrences i b * nodes (s i) := by
  induction b generalizing s i with
  | var j =>
    by_cases eq : i = j
    · subst i; simp [substTerm,nodes,occurrences,Nat.add_comm]
    · simp [substTerm,nodes,occurrences,eq,off j (Ne.symm eq)]
  | lam b ih =>
    have under := ih (liftTerm s) (i+1) (by
      intro j ne
      cases j with
      | zero => rfl
      | succ j => simpa [liftTerm,nodesRen] using off j (by omega))
    change nodes (substTerm (liftTerm s) b) + 1 + occurrences (i+1) b =
      nodes b + 1 + occurrences (i+1) b * nodes (s i)
    simp only [liftTerm,nodesRen] at under
    omega
  | app f u ihf ihu =>
    simp only [substTerm,nodes,occurrences,Nat.add_mul]
    have := ihf s i off
    have := ihu s i off
    omega

theorem Step.smaller (step : Step m n) : nodes n < nodes m := by
  have shrink (b u : Term) (aff : occurrences 0 b ≤ 1) : nodes (contract b u) < nodes (redex b u) := by
    have count := nodesSub b (betaSub u) 0 (by intro j h; cases j <;> simp_all [betaSub,nodes])
    change nodes (contract b u) + occurrences 0 b = nodes b + occurrences 0 b * nodes u at count
    change nodes (contract b u) < nodes b + 1 + nodes u + 1
    have cases' : occurrences 0 b = 0 ∨ occurrences 0 b = 1 := by omega
    rcases cases' with h | h <;> simp [h] at count <;> omega
  induction step with
  | linear h | erase h _ => exact shrink _ _ (by omega)
  | lam _ ih | left _ ih | right _ ih => simp only [nodes]; omega

namespace Source

/-- Finite head unfolding to an actual arrow. No contractivity premise. -/
private inductive Head : Positive.Ty → Positive.Ty → Positive.Ty → Prop
  | arr : Head (.arr a b) a b
  | mu : Head (Positive.unfoldBody c) a b → Head (.mu c) a b

private theorem lambdaBody (h : Positive.HasType g m t) (eq : m = .lam body) (head : Head t a b) :
    Positive.HasType (a :: g) body b := by
  induction h with
  | var | app => cases eq
  | lam _ hb _ => cases eq; cases head; exact hb
  | fold _ _ ih => cases head with | mu inner => exact ih eq inner
  | unfold _ ih => exact ih eq (.mu head)

private theorem rename (h : Positive.HasType g m t) (r : Nat → Nat)
    (keep : ∀ i, w[r i]? = g[i]?) : Positive.HasType w (renameTerm r m) t := by
  induction h generalizing r w with
  | var loc valid => exact .var ((keep _).trans loc) valid
  | lam valid _ ih =>
    apply Positive.HasType.lam valid
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact keep i
  | app _ _ f u => exact .app (f r keep) (u r keep)
  | fold valid _ ih => exact .fold valid (ih r keep)
  | unfold _ ih => exact .unfold (ih r keep)

private theorem substitute (h : Positive.HasType g m t)
    (sub : ∀ i a, g[i]? = some a → Positive.valid a = true → Positive.HasType w (s i) a) :
    Positive.HasType w (substTerm s m) t := by
  induction h generalizing s w with
  | var loc valid => exact sub _ _ loc valid
  | lam valid _ ih =>
    apply Positive.HasType.lam valid
    apply ih
    intro i a entry ok
    cases i with
    | zero => exact .var entry ok
    | succ i => exact rename (sub i a entry ok) Nat.succ (fun _ => rfl)
  | app _ _ f u => exact .app (f sub) (u sub)
  | fold valid _ ih => exact .fold valid (ih sub)
  | unfold _ ih => exact .unfold (ih sub)

/-- Exact full compatible beta subject reduction for the project's positive rules. -/
theorem reduction (h : Positive.HasType g m t) (step : Beta m n) : Positive.HasType g n t := by
  induction h generalizing n with
  | var => cases step
  | lam valid _ ih => cases step with | lam st => exact .lam valid (ih st)
  | app hf hu f u =>
    cases step with
    | left st => exact .app (f st) hu
    | right st => exact .app hf (u st)
    | root =>
      apply substitute (lambdaBody hf rfl .arr)
      intro i a entry ok
      cases i with
      | zero => cases entry; exact hu
      | succ i => exact .var entry ok
  | fold valid _ ih => exact .fold valid (ih step)
  | unfold _ ih => exact .unfold (ih step)

end Source

def Separates (m : Term) := Positive.Typable m ∧ ¬ Omega.Typable m

theorem shrinkSeparator (sep : Separates m) (step : Step m n) : Separates n ∧ nodes n < nodes m := by
  obtain ⟨⟨g,a,ok,h⟩,no⟩ := sep
  exact ⟨⟨⟨g,a,ok,Source.reduction h step.beta⟩,fun ht => no ((typableIff step).mpr ht)⟩, step.smaller⟩

theorem minimalHasNoStep (sep : Separates m) (minimal : ∀ w, Separates w → nodes m ≤ nodes w) :
    ∀ n, ¬ Step m n := by
  intro n step
  obtain ⟨small,lt⟩ := shrinkSeparator sep step
  exact (Nat.not_le_of_lt lt) (minimal n small)

private abbrev bot := Q025UniversalDomains.bottom
private def Flexible (g : List Ty) (m : Term) := ∀ t, HasKind [] t .star → HasType [] g m t

private theorem normalTyping (b : Term) (hn : Q029NormalSpine.Normal b) (sc : Q001Basis.InScope n b)
    (atBot : ∀ i, i < n → g[i]? = some bot) :
    (∃ t, HasType [] g b t) ∧ ((∀ v, b ≠ .lam v) → Flexible g b) := by
  induction b generalizing g n with
  | var i =>
    have v : HasType [] g (.var i) bot := .var (atBot i sc) Q025UniversalDomains.bottomKind
    exact ⟨⟨_,v⟩,fun _ _ kt => .inst v kt⟩
  | lam b ih =>
    obtain ⟨⟨_,hb⟩,_⟩ := ih (g := bot :: g) hn sc (by
      intro i lt
      cases i with
      | zero => rfl
      | succ i => exact atBot i (by omega))
    exact ⟨⟨_,.lam Q025UniversalDomains.bottomKind hb⟩,fun neg => False.elim (neg b rfl)⟩
  | app f u ihf ihu =>
    obtain ⟨_,flex⟩ := ihf hn.1 sc.1 atBot
    obtain ⟨⟨a,hu⟩,_⟩ := ihu hn.2.1 sc.2 atBot
    have body : Flexible g (.app f u) := fun _ kt => .app (flex hn.2.2 _ (.arr (Q012.resultKind hu) kt)) hu
    exact ⟨⟨_,body _ Q025UniversalDomains.bottomKind⟩,fun _ => body⟩

theorem separatorHasRedex (sep : Separates m) : ∃ n, Beta m n := by
  classical
  apply Classical.byContradiction
  intro noStep
  have none : ∀ n, ¬Beta m n := fun n st => noStep ⟨n,st⟩
  have normal (z : Term) (no : ∀ n, ¬Beta z n) : Q029NormalSpine.Normal z := by
    induction z with
    | var => trivial
    | lam b ih => exact ih (fun _ step => no _ (.lam step))
    | app f u ihf ihu =>
      refine ⟨ihf (fun _ st => no _ (.left st)),ihu (fun _ st => no _ (.right st)),?_⟩
      rintro b rfl
      exact no _ Beta.root
  obtain ⟨⟨g,a,_,hs⟩,notTarget⟩ := sep
  let ctx := List.replicate g.length bot
  obtain ⟨⟨t,ht⟩,_⟩ := normalTyping m (normal m none) (Q001Basis.scopeOfPositive hs) (g := ctx)
    (by intro i lt; simp [ctx,lt])
  apply notTarget
  exact ⟨[],ctx,t,by intro v mem; obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem; exact Q025UniversalDomains.bottomKind,ht⟩

/-- Each old declaration may be retained or replaced by bottom. Bound variables
    keep their local declaration. Free variables then share the same environment. -/
private theorem replaceByBottom {new : List Ty} (h : HasType d g m t)
    (keep : ∀ (i : Nat) a, g[i]? = some a → new[i]? = some a ∨ new[i]? = some bot) :
    HasType d new m t := by
  induction h generalizing new with
  | var loc ka =>
    rcases keep _ _ loc with entry | entry
    · exact .var entry ka
    · exact .inst (.var entry Q025UniversalDomains.bottomKind) ka
  | lam ka _ ih =>
    apply HasType.lam ka
    apply ih
    intro i a entry
    cases i with
    | zero => exact Or.inl entry
    | succ i => exact keep i a entry
  | app _ _ f u => exact .app (f keep) (u keep)
  | gen _ ih =>
    apply HasType.gen
    apply ih
    intro i a entry
    simp only [List.getElem?_map,Option.map_eq_some_iff] at entry
    obtain ⟨v,loc,rfl⟩ := entry
    rcases keep i v loc with same | bottom
    · exact Or.inl (by simp [same])
    · exact Or.inr (by simp [bottom]; rfl)
  | inst _ ka ih => exact .inst (ih keep) ka
  | conv _ eq ka ih => exact .conv (ih keep) eq ka

private theorem closeBottom (h : HasType d (List.replicate n bot) m t) :
    ∃ a, HasType [] (List.replicate n bot) m a := by
  induction d generalizing t with
  | nil => exact ⟨_,h⟩
  | cons k d ih =>
    apply ih (t := .all k t)
    apply HasType.gen
    simpa only [List.map_replicate,show Ty.rename Nat.succ bot = bot from rfl] using h

private theorem bottomAt (h : HasType d g m t) (large : g.length ≤ n) :
    ∃ a, HasType [] (List.replicate n bot) m a := by
  apply closeBottom (t := t) (d := d)
  apply replaceByBottom h
  intro i a loc
  have lt := (List.getElem?_eq_some_iff.mp loc).choose
  exact Or.inr (by simp [show i < n by omega])

/-- At the root, two independent existential typings suffice even for an open
    erased argument. Result types and free-variable declarations may change. -/
theorem erasingTypableIff (zero : occurrences 0 b = 0) :
    Omega.Typable (redex b u) ↔ Omega.Typable (contract b u) ∧ Omega.Typable u := by
  constructor
  · intro h
    obtain ⟨d,g,t,ok,hm⟩ := h
    obtain ⟨a,ha⟩ := argumentTyping hm rfl
    exact ⟨Q015Reduction.typableSubjectReduction Beta.root ⟨d,g,t,ok,hm⟩,⟨d,g,a,ok,ha⟩⟩
  · rintro ⟨⟨_,g,_,_,hc⟩,⟨_,w,_,_,hu⟩⟩
    let n := max g.length w.length
    obtain ⟨t,body⟩ := bottomAt hc (n := n) (Nat.le_max_left ..)
    obtain ⟨_,arg⟩ := bottomAt hu (n := n) (Nat.le_max_right ..)
    exact ⟨[],_,t,by
      intro v mem
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
      exact Q025UniversalDomains.bottomKind,erasingExpansion zero arg body⟩

/-- A raw one-hole context. Filling it keeps the site's local de Bruijn indices. -/
inductive Context where
  | hole
  | lam (c : Context)
  | left (c : Context) (arg : Term)
  | right (fn : Term) (c : Context)

def Context.fill : Context → Term → Term
  | .hole, m => m
  | .lam c, m => .lam (c.fill m)
  | .left c arg, m => .app (c.fill m) arg
  | .right fn c, m => .app fn (c.fill m)

private theorem Context.liftStep (c : Context) (h : Step m n) : Step (c.fill m) (c.fill n) := by
  induction c with
  | hole => exact h
  | lam _ ih => exact .lam ih
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

private theorem Context.sizeBound (c : Context) (m : Term) : nodes m ≤ nodes (c.fill m) := by
  induction c <;> simp_all [Context.fill,nodes] <;> omega

private inductive Child : Term → Term → Prop
  | lam : Child b (.lam b)
  | left : Child f (.app f u)
  | right : Child u (.app f u)

private theorem sourceChild (pos : Positive.Typable m) (step : Child u m) : Positive.Typable u := by
  obtain ⟨g,a,ok,h⟩ := pos
  induction h generalizing u with
  | var => cases step
  | lam valid hb _ =>
    cases step
    exact ⟨_,_,by simpa only [List.forall_mem_cons] using And.intro valid ok,hb⟩
  | app hf hu _ _ =>
    cases step with
    | left => exact ⟨_,_,ok,hf⟩
    | right => exact ⟨_,_,ok,hu⟩
  | fold _ _ ih | unfold _ ih => exact ih step ok

private theorem Context.sourceInside (c : Context) (pos : Positive.Typable (c.fill m)) :
    Positive.Typable m := by
  induction c with
  | hole => exact pos
  | lam _ ih => exact ih (sourceChild pos .lam)
  | left _ _ ih => exact ih (sourceChild pos .left)
  | right _ _ ih => exact ih (sourceChild pos .right)

def Minimal (m : Term) := Separates m ∧ ∀ w, Separates w → nodes m ≤ nodes w

/-- Least size exists if there is any separator, with no reduction-normalization premise. -/
theorem existsMinimal (sep : Separates m) : ∃ w, Minimal w := by
  classical
  have descend (k : Nat) : ∀ z, nodes z = k → Separates z → ∃ w, Minimal w := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro z size hz
      by_cases small : ∃ s, Separates s ∧ nodes s < k
      · obtain ⟨s,hs,lt⟩ := small
        exact ih (nodes s) lt s rfl hs
      · exact ⟨z,hz,fun s hs => Nat.le_of_not_gt (fun lt => small ⟨s,hs,size ▸ lt⟩)⟩
  exact descend _ m rfl sep

private theorem typesSmaller (least : Minimal m) (pos : Positive.Typable u) (lt : nodes u < nodes m) :
    Omega.Typable u := Classical.byContradiction fun neg =>
  (Nat.not_le_of_lt lt) (least.2 u ⟨pos,neg⟩)

/-- Every actual redex of a globally smallest separator duplicates, or it is a
    proper erasing site whose local argument is open. -/
theorem minimalRedex (c : Context) (least : Minimal (c.fill (redex b u))) :
    2 ≤ occurrences 0 b ∨ (occurrences 0 b = 0 ∧ ¬ Q001Basis.InScope 0 u ∧ c ≠ .hole) := by
  classical
  by_cases dup : 2 ≤ occurrences 0 b
  · exact Or.inl dup
  have no := minimalHasNoStep least.1 least.2
  have zero : occurrences 0 b = 0 := by
    apply Classical.byContradiction
    intro one
    exact no _ (c.liftStep (Step.linear (by omega)))
  have pu : Positive.Typable u := sourceChild (c.sourceInside least.1.1) .right
  have hu := typesSmaller least pu (by
    have bound := c.sizeBound (redex b u)
    change nodes u < nodes (c.fill (redex b u))
    exact Nat.lt_of_lt_of_le (by change nodes u < nodes b + 1 + nodes u + 1; omega) bound)
  refine Or.inr ⟨zero,fun sc => no _ (c.liftStep (Step.erase zero (fun _ _ => closedArgument sc hu))),?_⟩
  rintro rfl
  change Minimal (redex b u) at least
  obtain ⟨g,a,ok,ht⟩ := least.1.1
  have positive : Positive.Typable (contract b u) := ⟨g,a,ok,Source.reduction ht Beta.root⟩
  have sz := nodesSub b (betaSub u) 0 (by intro j h; cases j <;> simp_all [betaSub,nodes])
  change nodes (contract b u) + occurrences 0 b = _ at sz
  simp only [zero,Nat.zero_mul,Nat.add_zero] at sz
  have body := typesSmaller least positive (by simp only [nodes,sz]; omega)
  exact least.1.2 ((erasingTypableIff zero).mpr ⟨body,hu⟩)

namespace Control

open Q005 (forward reverseApply triple outer)
private abbrev p := Q005.polyId
private abbrev endo (a : Ty) := Ty.arr a a
private abbrev fw := Ty.all .star (endo (endo (.var 0)))
private abbrev flip (x y : Ty) := Ty.arr x (.arr (.arr x y) y)
private abbrev rv := Ty.all .star (.all .star (flip (.var 1) (.var 0)))
private abbrev y0 := flip p p
private abbrev y1 := Ty.arr (.arr y0 p) p
private abbrev fx := endo (endo p)
private abbrev handler := Ty.arr fx (.arr y1 p)

local macro "proper" : tactic => `(tactic|
  repeat first | apply HasKind.arr | apply HasKind.all | exact HasKind.var rfl)

private theorem forwardCall : HasType d g (.app triple forward) fx := by
  have arg : HasType d g forward fw := by
    exact .gen (.lam (by proper) (.lam (by proper) (.app (.var rfl (by proper)) (.var rfl (by proper)))))
  have o : HasType d (fw :: g) (.var 0) fw := .var rfl (by proper)
  exact .app (.lam (by proper) (.app (.app (.inst o (a := fx) (by proper))
    (.inst o (a := endo p) (by proper))) (.inst o (a := p) (by proper)))) arg

private theorem reverseCall : HasType d g (.app triple reverseApply) y1 := by
  have arg : HasType d g reverseApply rv := by
    exact .gen (.gen (.lam (by proper) (.lam (by proper) (.app (.var rfl (by proper)) (.var rfl (by proper))))))
  have o : HasType d (rv :: g) (.var 0) rv := .var rfl (by proper)
  have first := HasType.inst (HasType.inst o (a := y0) (by proper)) (a := y1) (by proper)
  have second := HasType.inst (HasType.inst o (a := p) (by proper)) (a := p) (by proper)
  have third := HasType.inst (HasType.inst o (a := y0) (by proper)) (a := p) (by proper)
  exact .app (.lam (by proper) (.app (.app first second) third)) arg

/-- The literal outer beta contractum of KW-FSD §4.2. -/
def kwBody := Term.app (.app (.var 1) (.app (.var 0) forward)) (.app (.var 0) reverseApply)

theorem kwControl : occurrences 0 kwBody = 2 ∧ redex kwBody triple = outer triple ∧
    Beta (outer triple) (contract kwBody triple) ∧
    HasType [] [handler] (contract kwBody triple) p :=
  ⟨rfl,rfl,Beta.root,.app (.app (.var rfl (by proper)) forwardCall) reverseCall⟩

/-- The all-types negative premise is the published exclusion for U. -/
theorem nonlinearFailure (published : ¬Omega.Typable (outer triple)) :
    Omega.Typable (contract kwBody triple) ∧ Omega.Typable triple ∧ ¬Omega.Typable (redex kwBody triple) := by
  refine ⟨⟨[],[handler],p,?_,kwControl.2.2.2⟩,⟨[],[],_,by simp,Q005.tripleType⟩,published⟩
  intro v mem
  simp only [List.mem_singleton] at mem
  subst v
  proper

/-- A captured open argument types on its own, and contraction types the whole
    closed term. Independent typability does not suffice for contextual erasure. -/
def useTwice := Term.app (.var 0) (.var 0)
def eraseInBinder := Term.app (.lam (redex Term.identity useTwice)) Q013.witness
def erased := Term.app (.lam Term.identity) Q013.witness

theorem openEraseControl : occurrences 0 Term.identity = 0 ∧ Beta eraseInBinder erased ∧
    Omega.Typable useTwice ∧ Omega.Typable erased ∧ ¬Omega.Typable eraseInBinder := by
  have yp : HasType [] [p] (.var 0) p := .var rfl (by proper)
  have arg : HasType [] [p] useTwice p := .app (.inst yp (a := p) (by proper)) yp
  have hw : HasType [] [] Q013.witness Q005.otherShared := Q013.witnessType
  have idt : HasType [] [Q005.otherShared] Term.identity p :=
    .gen (.lam (by proper) (.var rfl (by proper)))
  refine ⟨rfl,.left (.lam Beta.root),⟨[],[p],p,?_,arg⟩,
    ⟨[],[],p,by simp,.app (.lam (Q012.resultKind hw) idt) hw⟩,?_⟩
  · intro v mem
    simp only [List.mem_singleton] at mem
    subst v
    proper
  · intro h
    have next : Beta eraseInBinder (redex Term.identity Q028PrefixObstruction.pair) := Beta.root
    obtain ⟨d,g,t,ok,ht⟩ := Q015Reduction.typableSubjectReduction next h
    obtain ⟨_,bad⟩ := argumentTyping ht rfl
    exact Q028PrefixObstruction.pairUntypable ⟨d,g,_,ok,bad⟩

end Control
end Problem5.Work.Q039LinearExpansion
