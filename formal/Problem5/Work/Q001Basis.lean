import Problem5.Work.Q013
import Problem5.Work.Q002
import Problem5.Target

namespace Problem5.Work.Q001Basis
open Positive
open Q013 (Beta renameTerm substTerm)

private theorem renameSign (a : Ty) (good : sameSign i p a = true)
    (pre : ∀ j, r j = k → j = i) : sameSign k p (a.rename r) = true := by
  induction a generalizing i k r p with
  | var j =>
    by_cases h : r j = k
    · have eq := pre j h
      have hp : p = true := by simpa [sameSign, eq] using good
      simp [Ty.rename, sameSign, hp]
    · simp [Ty.rename, sameSign, h]
  | arr a b ha hb =>
    simp only [sameSign, Bool.and_eq_true] at good
    exact Bool.and_eq_true_iff.mpr ⟨ha good.1 pre, hb good.2 pre⟩
  | mu a ih =>
    apply ih good
    intro j h
    cases j with
    | zero => simp [upRen] at h
    | succ j =>
      simp only [upRen, Nat.add_one_inj] at h
      exact congrArg Nat.succ (pre j h)

private theorem freshSign (a : Ty) (p : Bool) (fresh : ∀ j, r j ≠ k) :
    sameSign k p (a.rename r) = true := by
  induction a generalizing k r p with
  | var j => simp [Ty.rename, sameSign, fresh j]
  | arr a b ha hb => exact Bool.and_eq_true_iff.mpr ⟨ha _ fresh, hb _ fresh⟩
  | mu a ih =>
    apply ih
    intro j h
    cases j with
    | zero => simp [upRen] at h
    | succ j => exact fresh j (Nat.succ.inj h)

private theorem renameValid (a : Ty) (ok : valid a = true) (r : Nat → Nat) :
    valid (a.rename r) = true := by
  induction a generalizing r with
  | var => rfl
  | arr a b ha hb =>
    simp only [valid, Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨ha ok.1 _, hb ok.2 _⟩
  | mu a ih =>
    simp only [valid, Bool.and_eq_true] at ok
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ih ok.1 _, renameSign a ok.2 ?_⟩
    intro j h
    cases j <;> simp_all [upRen]

private theorem substSign (a : Ty) (good : sameSign i p a = true)
    (keep : ∀ j v, (j != i || v) = true → sameSign k v (s j) = true) :
    sameSign k p (a.subst s) = true := by
  induction a generalizing s i k p with
  | var j => exact keep j _ good
  | arr a b ha hb =>
    simp only [sameSign, Bool.and_eq_true] at good
    exact Bool.and_eq_true_iff.mpr ⟨ha good.1 keep, hb good.2 keep⟩
  | mu a ih =>
    apply ih good
    intro j v hj
    cases j with
    | zero => simp [sameSign]
    | succ j =>
      apply renameSign _ (keep j v (by simpa using hj))
      intro n h
      exact Nat.succ.inj h

private theorem substValid (a : Ty) (ok : valid a = true) (hs : ∀ j, valid (s j) = true) :
    valid (a.subst s) = true := by
  induction a generalizing s with
  | var j => exact hs j
  | arr a b ha hb =>
    simp only [valid, Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨ha ok.1 hs, hb ok.2 hs⟩
  | mu a ih =>
    simp only [valid, Bool.and_eq_true] at ok
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply ih ok.1
      intro j
      cases j with
      | zero => rfl
      | succ j => exact renameValid _ (hs j) _
    · apply substSign a ok.2
      intro j v hj
      cases j with
      | zero => simpa [sameSign] using hj
      | succ j => exact freshSign _ _ (fun _ => Nat.succ_ne_zero _)

private theorem unfoldValid (ok : valid (.mu b) = true) : valid (unfoldBody b) = true := by
  apply substValid _ (Bool.and_eq_true_iff.mp ok).1
  intro j
  cases j with
  | zero => exact ok
  | succ => rfl

private theorem resultValid (h : HasType g m a) : valid a = true := by
  induction h with
  | var _ ok => exact ok
  | lam ok _ ih => exact Bool.and_eq_true_iff.mpr ⟨ok, ih⟩
  | app _ _ hf _ => exact (Bool.and_eq_true_iff.mp hf).2
  | fold ok _ _ => exact ok
  | unfold _ ih => exact unfoldValid ih

/-- S = λf g x. f x (g x). -/
def substComb : Term := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Variables are allowed during bracket abstraction. A closed tree has only S, K, I and application. -/
inductive Tree where
  | var (i : Nat)
  | s | k | ident
  | app (f u : Tree)
  deriving Repr, DecidableEq

def Tree.eval (env : Nat → Term) : Tree → Term
  | .var i => env i
  | .s => substComb
  | .k => Term.kestrel
  | .ident => Term.identity
  | .app f u => .app (f.eval env) (u.eval env)

/-- The pure subject denoted by an open or closed combinator tree. -/
def Tree.term (t : Tree) := t.eval Term.var

def Tree.Scoped (n : Nat) : Tree → Prop
  | .var i => i < n
  | .s | .k | .ident => True
  | .app f u => f.Scoped n ∧ u.Scoped n

def Tree.bracket : Tree → Tree
  | .var 0 => .ident
  | .var (n+1) => .app .k (.var n)
  | .app f u => .app (.app .s f.bracket) u.bracket
  | t => .app .k t

private abbrev sTy (a b c : Ty) := Ty.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))

/-- The interiors of a certified tree use only application. An identity leaf can
    use one fold or one unfold on its bound variable. S and K have their usual types. -/
inductive Cert : List Ty → Tree → Ty → Prop where
  | var : g[i]? = some a → valid a = true → Cert g (.var i) a
  | s : valid a = true → valid b = true → valid c = true → Cert g .s (sTy a b c)
  | k : valid a = true → valid b = true → Cert g .k (.arr a (.arr b a))
  | ident : valid a = true → Cert g .ident (.arr a a)
  | up : valid (.mu body) = true → Cert g .ident (.arr (unfoldBody body) (.mu body))
  | down : valid (.mu body) = true → Cert g .ident (.arr (.mu body) (unfoldBody body))
  | app : Cert g f (.arr a b) → Cert g u a → Cert g (.app f u) b

theorem certifiedPositive (h : Cert g t a) : HasType g t.term a := by
  induction h with
  | var found ok => exact .var found ok
  | s ha hb hc =>
    apply HasType.lam (by simp [valid, ha, hb, hc])
    apply HasType.lam (by simp [valid, ha, hb])
    exact .lam ha (.app (.app (.var rfl (by simp [valid, ha, hb, hc])) (.var rfl ha))
      (.app (.var rfl (by simp [valid, ha, hb])) (.var rfl ha)))
  | k ha hb => exact .lam ha (.lam hb (.var rfl ha))
  | ident ha => exact .lam ha (.var rfl ha)
  | up h => exact .lam (unfoldValid h) (.fold h (.var rfl (unfoldValid h)))
  | down h => exact .lam h (.unfold (.var rfl h))
  | app _ _ hf hu => exact .app hf hu

theorem certificateScope (h : Cert g t a) : t.Scoped g.length := by
  induction h with
  | var found _ => exact List.getElem?_eq_some_iff.mp found |>.choose
  | app _ _ hf hu => exact ⟨hf, hu⟩
  | _ => trivial

private theorem constBracket (leaf : Cert g t b) (ha : valid a = true) :
    Cert g (.app .k t) (.arr a b) :=
  .app (.k (resultValid (certifiedPositive leaf)) ha) leaf

theorem bracketType (h : Cert (a :: g) t b) (ha : valid a = true) :
    Cert g t.bracket (.arr a b) := by
  generalize e : a :: g = ctx at h
  induction h generalizing g a with
  | @var ctx i b found ok =>
    subst ctx
    cases i with
    | zero =>
      have same : a = b := by simpa using found
      subst b
      exact .ident ha
    | succ i => exact constBracket (.var found ok) ha
  | s u v w => exact constBracket (.s u v w) ha
  | k u v => exact constBracket (.k u v) ha
  | ident u => exact constBracket (.ident u) ha
  | up u => exact constBracket (.up u) ha
  | down u => exact constBracket (.down u) ha
  | @app ctx f dom cod u hf hu ihf ihu =>
    subst ctx
    have facts := Bool.and_eq_true_iff.mp (resultValid (certifiedPositive hf))
    exact .app (.app (.s ha facts.1 facts.2) (ihf ha rfl)) (ihu ha rfl)

/-- Finite full beta reduction on the repository's pure terms. -/
inductive Steps : Term → Term → Prop where
  | refl : Steps m m
  | next : Beta m n → Steps n p → Steps m p

private theorem appendSteps (h : Steps m n) (k : Steps n p) : Steps m p := by
  induction h with
  | refl => exact k
  | next step _ ih => exact .next step (ih k)

private theorem lamSteps (h : Steps m n) : Steps (.lam m) (.lam n) := by
  induction h with
  | refl => exact .refl
  | next step _ ih => exact .next (.lam step) ih

private theorem leftSteps (h : Steps m n) : Steps (.app m u) (.app n u) := by
  induction h with
  | refl => exact .refl
  | next step _ ih => exact .next (.left step) ih

private theorem rightSteps (h : Steps u v) : Steps (.app m u) (.app m v) := by
  induction h with
  | refl => exact .refl
  | next step _ ih => exact .next (.right step) ih

private theorem appSteps (hf : Steps f f') (hu : Steps u u') : Steps (.app f u) (.app f' u') :=
  appendSteps (leftSteps hf) (rightSteps hu)

private def push (x : Term) (e : Nat → Term) : Nat → Term
  | 0 => x
  | i+1 => e i

private theorem renRen (m : Term) (r s : Nat → Nat) :
    renameTerm s (renameTerm r m) = renameTerm (fun i => s (r i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app f u hf hu => simp [renameTerm, hf, hu]
  | lam m ih =>
    simp only [renameTerm, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i <;> rfl

private theorem subRen (m : Term) (r : Nat → Nat) (s : Nat → Term) :
    substTerm s (renameTerm r m) = substTerm (fun i => s (r i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app f u hf hu => simp [renameTerm, substTerm, hf, hu]
  | lam m ih =>
    simp only [renameTerm, substTerm, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i <;> rfl

private theorem subVar (m : Term) (r : Nat → Nat) :
    substTerm (fun i => .var (r i)) m = renameTerm r m := by
  induction m generalizing r with
  | var => rfl
  | app f u hf hu => simp [renameTerm, substTerm, hf, hu]
  | lam m ih =>
    change Term.lam (substTerm _ m) = .lam (renameTerm (upRen r) m)
    rw [← ih]
    congr 2
    funext i
    cases i <;> rfl

private theorem renId (m : Term) : renameTerm id m = m := by
  induction m with
  | var => rfl
  | app f u hf hu => simp [renameTerm, hf, hu]
  | lam m ih =>
    have eq : upRen id = id := by funext i; cases i <;> rfl
    simp [renameTerm, eq, ih]

private theorem renEval (t : Tree) (env : Nat → Term) (r : Nat → Nat) :
    renameTerm r (t.eval env) = t.eval (fun i => renameTerm r (env i)) := by
  induction t with
  | app f u hf hu => simp [Tree.eval, renameTerm, hf, hu]
  | _ => rfl

private theorem sTwo (f u : Term) :
    Steps (.app (.app substComb f) u)
      (.lam (.app (.app (renameTerm Nat.succ f) (.var 0)) (.app (renameTerm Nat.succ u) (.var 0)))) := by
  apply Steps.next (.left (Beta.root (a := f)))
  apply Steps.next Beta.root
  simp only [substTerm, renameTerm, subRen, subVar, renRen]
  exact .refl

private theorem sThree (f u v : Term) :
    Steps (.app (.app (.app substComb f) u) v) (.app (.app f v) (.app u v)) := by
  apply appendSteps (leftSteps (sTwo f u))
  apply Steps.next Beta.root
  simp only [substTerm, subRen]
  have same (t : Term) : substTerm (fun i => Term.var i) t = t :=
    (subVar t id).trans (renId t)
  simp only [same]
  exact .refl

private theorem kTwo (t v : Term) : Steps (.app (.app Term.kestrel t) v) t := by
  apply Steps.next (.left (Beta.root (a := t)))
  apply Steps.next Beta.root
  simp only [substTerm, subRen]
  have same := (subVar t id).trans (renId t)
  rw [show (fun i => Term.var i) = (fun i => Term.var (id i)) from rfl, same]
  exact .refl

private theorem bracketApplied (t : Tree) (env : Nat → Term) (v : Term) :
    Steps (.app (t.bracket.eval env) v) (t.eval (push v env)) := by
  induction t with
  | var i =>
    cases i with
    | zero => exact .next Beta.root .refl
    | succ i => exact kTwo _ _
  | s | k | ident => exact kTwo _ _
  | app f u hf hu => exact appendSteps (sThree _ _ _) (appSteps hf hu)

/-- Unsaturated bracket abstraction reduces to the literal lambda, including
    its body. This theorem needs beta steps only. -/
theorem bracketReduces (t : Tree) (env : Nat → Term) :
    Steps (t.bracket.eval env) (.lam (t.eval (push (.var 0) (fun i => renameTerm Nat.succ (env i))))) := by
  cases t with
  | var i =>
    cases i with
    | zero => exact .refl
    | succ i => exact .next Beta.root .refl
  | s | k | ident => exact .next Beta.root .refl
  | app f u =>
    apply appendSteps (sTwo _ _)
    apply lamSteps
    simpa only [renEval, Tree.eval] using appSteps (bracketApplied f (fun i => renameTerm Nat.succ (env i)) (.var 0))
      (bracketApplied u (fun i => renameTerm Nat.succ (env i)) (.var 0))

/-- Compilation covers every derivation of the original positive judgment. -/
theorem compilePositive (h : HasType g m a) :
    ∃ t : Tree, Cert g t a ∧ Steps t.term m := by
  induction h with
  | @var g i a found ok => exact ⟨.var i, .var found ok, .refl⟩
  | lam ok _ ih =>
    obtain ⟨t, typed, steps⟩ := ih
    refine ⟨t.bracket, bracketType typed ok, appendSteps ?_ (lamSteps steps)⟩
    have env : push (.var 0) (fun i => renameTerm Nat.succ (Term.var i)) = Term.var := by
      funext i; cases i <;> rfl
    simpa only [Tree.term, env] using bracketReduces t Term.var
  | app _ _ ihf ihu =>
    obtain ⟨f, tf, sf⟩ := ihf
    obtain ⟨u, tu, su⟩ := ihu
    exact ⟨.app f u, .app tf tu, appSteps sf su⟩
  | @fold body g m ok _ ih =>
    obtain ⟨t, typed, steps⟩ := ih
    refine ⟨.app .ident t, .app (.up ok) typed, .next ?_ steps⟩
    exact Beta.root
  | @unfold g m body h ih =>
    obtain ⟨t, typed, steps⟩ := ih
    refine ⟨.app .ident t, .app (.down (resultValid h)) typed, .next ?_ steps⟩
    exact Beta.root

def closeTerm : Nat → Term → Term
  | 0, m => m
  | n+1, m => closeTerm n (.lam m)

def InScope (n : Nat) : Term → Prop
  | .var i => i < n
  | .lam m => InScope (n+1) m
  | .app f u => InScope n f ∧ InScope n u

private theorem scopeOfPositive (h : HasType g m a) : InScope g.length m := by
  induction h with
  | var found _ => exact List.getElem?_eq_some_iff.mp found |>.choose
  | lam _ _ ih => exact ih
  | app _ _ hf hu => exact ⟨hf,hu⟩
  | fold _ _ ih | unfold _ ih => exact ih

private theorem closePositive (h : HasType g m a) (ok : ∀ b ∈ g, valid b = true) :
    ∃ c, HasType [] (closeTerm g.length m) c := by
  induction g generalizing m a with
  | nil => exact ⟨_, h⟩
  | cons b g ih =>
    exact ih (.lam (ok b (by simp)) h) (fun t ht => ok t (by simp [ht]))

private theorem kindRen (h : Omega.HasKind d t k)
    (keep : ∀ i j, d[i]? = some j → d'[r i]? = some j) :
    Omega.HasKind d' (t.rename r) k := by
  induction h generalizing d' r with
  | var atI => exact .var (keep _ _ atI)
  | arr _ _ ha hb => exact .arr (ha keep) (hb keep)
  | app _ _ hf hu => exact .app (hf keep) (hu keep)
  | all _ ih | abs _ ih =>
    first | apply Omega.HasKind.all | apply Omega.HasKind.abs
    apply ih
    intro i j entry
    cases i with
    | zero => exact entry
    | succ i => exact keep i j entry

private def Good (d : List Omega.Kind) (g : List Omega.Ty) := ∀ b ∈ g, Omega.HasKind d b .star

private theorem genGood (ok : Good d g) : Good (k :: d) (g.map (Omega.Ty.rename Nat.succ)) := by
  intro b mem
  obtain ⟨a, memA, rfl⟩ := List.mem_map.mp mem
  exact kindRen (ok a memA) (fun _ _ found => found)

private theorem bodyOfLam (h : Omega.HasType d g m t) (ok : Good d g) (eq : m = .lam b) :
    Omega.Typable b := by
  induction h generalizing b with
  | lam ka typed _ =>
    cases eq
    exact ⟨_, _, _, (by intro t ht; rcases List.mem_cons.mp ht with rfl | ht; exact ka; exact ok t ht), typed⟩
  | gen _ ih => exact ih (genGood ok) eq
  | inst _ _ ih | conv _ _ _ ih => exact ih ok eq
  | var | app => cases eq

theorem openOfClosed (h : Omega.Typable (closeTerm n m)) : Omega.Typable m := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_, _, _, ok, typed⟩ := ih (m := .lam m) h
    exact bodyOfLam typed ok rfl

/-- The open and closed witness formulations in the draft judgments are equivalent. -/
theorem closedSeparation : Target.Separation ↔
    ∃ m, InScope 0 m ∧ Positive.Typable m ∧ ¬ Omega.Typable m := by
  constructor
  · rintro ⟨m, ⟨g, a, ok, typed⟩, no⟩
    obtain ⟨b, closed⟩ := closePositive typed ok
    exact ⟨_, scopeOfPositive closed, ⟨[], b, by simp, closed⟩, fun ht => no (openOfClosed ht)⟩
  · rintro ⟨m, _, yes, no⟩
    exact ⟨m, yes, no⟩

/-- A single possible change to the returned variable of K. -/
inductive OneCast : Ty → Ty → Prop where
  | same : valid a = true → OneCast a a
  | up : valid (.mu b) = true → OneCast (unfoldBody b) (.mu b)
  | down : valid (.mu b) = true → OneCast (.mu b) (unfoldBody b)

private theorem castValid (h : OneCast a b) : valid a = true ∧ valid b = true := by
  cases h with
  | same ok => exact ⟨ok, ok⟩
  | up ok => exact ⟨unfoldValid ok, ok⟩
  | down ok => exact ⟨ok, unfoldValid ok⟩

private theorem castResult (c : OneCast a b) (h : HasType g m a) : HasType g m b := by
  cases c with
  | same => exact h
  | up ok => exact .fold ok h
  | down => exact .unfold h

/-- The reduced grammar has S and K only. Its sole recursive rules live on
    the first variable of a K leaf, at most one rule per leaf. -/
inductive SK : List Ty → Tree → Ty → Prop where
  | var : g[i]? = some a → valid a = true → SK g (.var i) a
  | s : valid a = true → valid b = true → valid c = true → SK g .s (sTy a b c)
  | k : OneCast a c → valid b = true → SK g .k (.arr a (.arr b c))
  | app : SK g f (.arr a b) → SK g u a → SK g (.app f u) b

theorem skPositive (h : SK g t a) : HasType g t.term a := by
  induction h with
  | var atI ok => exact .var atI ok
  | s ha hb hc => exact certifiedPositive (.s ha hb hc)
  | k c hb =>
    have ha := (castValid c).1
    exact .lam ha (.lam hb (castResult c (.var rfl ha)))
  | app _ _ hf hu => exact .app hf hu

def Tree.withoutI : Tree → Tree
  | .ident => .app (.app .s .k) .k
  | .app f u => .app f.withoutI u.withoutI
  | t => t

private theorem skIdentity (c : OneCast a b) : SK g (.app (.app .s .k) .k) (.arr a b) := by
  obtain ⟨ha,hb⟩ := castValid c
  have hd : valid (.arr a a) = true := by simp [valid, ha]
  exact .app (.app (.s ha hd hb) (.k c hd)) (.k (.same ha) ha)

private theorem removeIdentity (h : Cert g t a) : SK g t.withoutI a := by
  induction h with
  | var atI ok => exact .var atI ok
  | s a b c => exact .s a b c
  | k a b => exact .k (.same a) b
  | ident a => exact skIdentity (.same a)
  | up ok => exact skIdentity (.up ok)
  | down ok => exact skIdentity (.down ok)
  | app _ _ hf hu => exact .app hf hu

private theorem withoutIReduces (t : Tree) : Steps t.withoutI.term t.term := by
  induction t with
  | ident =>
    apply appendSteps (sTwo _ _)
    exact lamSteps (kTwo (.var 0) _)
  | app f u hf hu => exact appSteps hf hu
  | _ => exact .refl

/-- Every source typing, using all positive rules, has a two-combinator
    expansion at the same type in the same context that beta-reduces to it. -/
theorem compileSK (h : HasType g m a) :
    ∃ t : Tree, SK g t a ∧ Steps t.term m := by
  obtain ⟨t, typed, steps⟩ := compilePositive h
  exact ⟨_, removeIdentity typed, appendSteps (withoutIReduces t) steps⟩

/-- Subject reduction is the explicit published metatheorem used to transport
    an impossibility claim back through the finite beta expansion. -/
def SubjectReduction := ∀ {m n : Term}, Beta m n → Omega.Typable m → Omega.Typable n

private theorem stepsKeep (sr : SubjectReduction) (steps : Steps m n) (h : Omega.Typable m) :
    Omega.Typable n := by
  induction steps with
  | refl => exact h
  | next step _ ih => exact ih (sr step h)

theorem basisSeparation (sr : SubjectReduction) : Target.Separation ↔
    ∃ t a, SK [] t a ∧ ¬ Omega.Typable t.term := by
  constructor
  · rintro ⟨m, ⟨g, a, ok, source⟩, no⟩
    obtain ⟨b, closed⟩ := closePositive source ok
    obtain ⟨t, typed, steps⟩ := compileSK closed
    exact ⟨t, b, typed, fun ht => no (openOfClosed (stepsKeep sr steps ht))⟩
  · rintro ⟨t, a, typed, no⟩
    exact ⟨_, ⟨[], _, by simp, skPositive typed⟩, no⟩

private abbrev P := Omega.Ty.all .star (.arr (.var 0) (.var 0))
private theorem pKind : Omega.HasKind d P .star := .all (.arr (.var rfl) (.var rfl))

private theorem kOmega : Omega.Typable Term.kestrel :=
  ⟨[], [], _, by simp, .lam (a := P) pKind (.lam (a := P) pKind (.var rfl pKind))⟩

private theorem sOmega : Omega.Typable substComb := by
  have pk : Omega.HasKind [] P .star := pKind
  have func := Omega.HasKind.arr pk (.arr pk pk)
  have arg := Omega.HasKind.arr pk pk
  exact ⟨[], [], _, by simp, .lam func (.lam arg (.lam pk
    (.app (.app (.var rfl func) (.var rfl pk)) (.app (.var rfl arg) (.var rfl pk)))))⟩

private theorem badBoundary (h : SK g t a) (empty : g = []) (no : ¬ Omega.Typable t.term) :
    ∃ f u b c, SK [] f (.arr b c) ∧ SK [] u b ∧ Omega.Typable f.term ∧
      Omega.Typable u.term ∧ ¬ Omega.Typable (.app f.term u.term) := by
  induction h with
  | var atI _ => subst_vars; simp at atI
  | s => exact (no sOmega).elim
  | k => exact (no kOmega).elim
  | @app g f b c u hf hu ihf ihu =>
    subst g
    by_cases tf : Omega.Typable f.term
    · by_cases tu : Omega.Typable u.term
      · exact ⟨f, u, b, c, hf, hu, tf, tu, no⟩
      · exact ihu rfl tu
    · exact ihf rfl tf

/-- At a minimal failing edge both closed children are independently Fω-typable. -/
theorem applicationBoundary (sr : SubjectReduction) : Target.Separation ↔
    ∃ f u b c, SK [] f (.arr b c) ∧ SK [] u b ∧ Omega.Typable f.term ∧
      Omega.Typable u.term ∧ ¬ Omega.Typable (.app f.term u.term) := by
  constructor
  · intro h
    obtain ⟨t, _, typed, no⟩ := (basisSeparation sr).mp h
    exact badBoundary typed rfl no
  · rintro ⟨f, u, b, c, hf, hu, _, _, no⟩
    exact (basisSeparation sr).mpr ⟨_, _, .app hf hu, no⟩

/-- An Fω application needs one shared domain in the same environment. -/
private theorem appInputs (h : Omega.HasType d g m t) (ok : Good d g) (eq : m = .app f u) :
    ∃ d' g' a b, Good d' g' ∧ Omega.HasType d' g' f (.arr a b) ∧ Omega.HasType d' g' u a := by
  induction h with
  | app hf hu _ _ =>
    cases eq
    exact ⟨_, _, _, _, ok, hf, hu⟩
  | gen _ ih => exact ih (genGood ok) eq
  | inst _ _ ih | conv _ _ _ ih => exact ih ok eq
  | var | lam => cases eq

private theorem restrictTerm (h : Omega.HasType d g m a) (sc : InScope n m)
    (keep : ∀ i, i < n → g'[i]? = g[i]?) : Omega.HasType d g' m a := by
  induction h generalizing n g' with
  | var atI k => exact .var ((keep _ sc).trans atI) k
  | lam k _ ih =>
    apply Omega.HasType.lam k
    apply ih sc
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact keep _ (Nat.lt_of_succ_lt_succ hi)
  | app _ _ hf hu => exact .app (hf sc.1 keep) (hu sc.2 keep)
  | gen _ ih =>
    apply Omega.HasType.gen
    apply ih sc
    intro i hi
    simp [List.getElem?_map, keep i hi]
  | inst _ k ih => exact .inst (ih sc keep) k
  | conv _ eq k ih => exact .conv (ih sc keep) eq k

private theorem tyRR (t : Omega.Ty) (r s : Nat → Nat) :
    (t.rename r).rename s = t.rename (fun i => s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Omega.Ty.rename, l, u]
  | all k b ih | abs k b ih =>
    simp only [Omega.Ty.rename, ih]
    congr 2
    funext i
    cases i <;> rfl

private theorem tySR (t : Omega.Ty) (r : Nat → Nat) (s : Nat → Omega.Ty) :
    (t.rename r).subst s = t.subst (fun i => s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Omega.Ty.rename, Omega.Ty.subst, l, u]
  | all k b ih | abs k b ih =>
    simp only [Omega.Ty.rename, Omega.Ty.subst, ih]
    congr 2
    funext i
    cases i <;> rfl

private theorem tyRS (t : Omega.Ty) (s : Nat → Omega.Ty) (r : Nat → Nat) :
    (t.subst s).rename r = t.subst (fun i => (s i).rename r) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Omega.Ty.rename, Omega.Ty.subst, l, u]
  | all k b ih | abs k b ih =>
    simp only [Omega.Ty.rename, Omega.Ty.subst, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [Omega.liftSub, tyRR, upRen]

private theorem tySS (t : Omega.Ty) (r s : Nat → Omega.Ty) :
    (t.subst r).subst s = t.subst (fun i => (r i).subst s) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Omega.Ty.subst, l, u]
  | all k b ih | abs k b ih =>
    simp only [Omega.Ty.subst, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [Omega.liftSub, tySR, tyRS]

private theorem tyIdentity (t : Omega.Ty) : t.subst Omega.Ty.var = t := by
  induction t with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Omega.Ty.subst, l, u]
  | all k b ih | abs k b ih =>
    have e : Omega.liftSub Omega.Ty.var = Omega.Ty.var := by funext i; cases i <;> rfl
    simp [Omega.Ty.subst, e, ih]

private theorem instSub (a b : Omega.Ty) (s : Nat → Omega.Ty) :
    (Omega.instantiate b a).subst s = Omega.instantiate (b.subst (Omega.liftSub s)) (a.subst s) := by
  simp only [Omega.instantiate, tySS]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [Omega.liftSub, tySR, tyIdentity, Omega.Ty.subst]

private theorem kindSub (h : Omega.HasKind d t k)
    (keep : ∀ i j, d[i]? = some j → Omega.HasKind d' (s i) j) :
    Omega.HasKind d' (t.subst s) k := by
  induction h generalizing d' s with
  | var atI => exact keep _ _ atI
  | app _ _ hf hu => exact .app (hf keep) (hu keep)
  | arr _ _ hl hr => exact .arr (hl keep) (hr keep)
  | all _ ih | abs _ ih =>
    first | apply Omega.HasKind.all | apply Omega.HasKind.abs
    apply ih
    intro i j entry
    cases i with
    | zero => exact .var entry
    | succ i => exact kindRen (keep i j entry) (fun _ _ eq => eq)

private theorem convSub (h : Omega.Conv a b) (s : Nat → Omega.Ty) :
    Omega.Conv (a.subst s) (b.subst s) := by
  induction h generalizing s with
  | refl => exact .refl
  | sym _ ih => exact .sym (ih _)
  | trans _ _ hl hr => exact .trans (hl _) (hr _)
  | beta => rw [instSub]; exact .beta
  | arr _ _ hl hr => exact .arr (hl _) (hr _)
  | app _ _ hl hr => exact .app (hl _) (hr _)
  | all _ ih => exact .all (ih _)
  | abs _ ih => exact .abs (ih _)

private theorem typeSub (h : Omega.HasType d g m a)
    (keep : ∀ i j, d[i]? = some j → Omega.HasKind d' (s i) j) :
    Omega.HasType d' (g.map (Omega.Ty.subst s)) m (a.subst s) := by
  induction h generalizing d' s with
  | var v k => exact .var (by simp [v]) (kindSub k keep)
  | lam k _ ih => exact .lam (kindSub k keep) (ih keep)
  | app _ _ hf hu => exact .app (hf keep) (hu keep)
  | inst ht ka ih => rw [instSub]; exact .inst (ih keep) (kindSub ka keep)
  | conv _ eq k ih => exact .conv (ih keep) (convSub eq _) (kindSub k keep)
  | @gen k d m b g ht ih =>
    apply Omega.HasType.gen
    have mapped : (g.map (Omega.Ty.rename Nat.succ)).map (Omega.Ty.subst (Omega.liftSub s)) =
        (g.map (Omega.Ty.subst s)).map (Omega.Ty.rename Nat.succ) := by
      simp only [List.map_map]
      congr 1
      funext t
      simp [tySR, tyRS, Omega.liftSub]
    rw [← mapped]
    apply ih
    intro i j hk
    cases i with
    | zero => exact .var hk
    | succ i => exact kindRen (keep i j hk) (fun _ _ eq => eq)

private def seed : Omega.Kind → Omega.Ty
  | .star => P
  | .arr k j => .abs k (seed j)

private theorem seedKind (k : Omega.Kind) : Omega.HasKind d (seed k) k := by
  induction k generalizing d with
  | star => exact pKind
  | arr k j _ ih => exact .abs ih

/-- For closed subjects F and U, typability of their application is exactly
    the existence of one common proper input in empty kind and term contexts. -/
theorem closedInterface (hf : InScope 0 f) (hu : InScope 0 u) : Omega.Typable (.app f u) ↔
    ∃ a b, Omega.HasType [] [] f (.arr a b) ∧ Omega.HasType [] [] u a := by
  constructor
  · rintro ⟨d,g,t,ok,h⟩
    obtain ⟨d',g',a,b,_,left,right⟩ := appInputs h ok rfl
    let s := fun (i : Nat) => seed ((d'[i]?).getD .star)
    have sigma : ∀ (i : Nat) j, d'[i]? = some j → Omega.HasKind [] (s i) j := by
      intro i j eq
      simpa [s, eq] using seedKind (d := []) j
    have l := typeSub (restrictTerm (g' := []) left hf (by omega)) sigma
    have r := typeSub (restrictTerm (g' := []) right hu (by omega)) sigma
    exact ⟨_, _, l, r⟩
  · rintro ⟨a,b,l,r⟩
    exact ⟨[], [], _, by simp, .app l r⟩

/-- The remaining all-kinds question is disjointness of two sets of closed
    types at a single application between independently typable S/K trees. -/
theorem closedDomainCriterion (sr : SubjectReduction) : Target.Separation ↔
    ∃ f u b c, SK [] f (.arr b c) ∧ SK [] u b ∧ Omega.Typable f.term ∧ Omega.Typable u.term ∧
      ¬ ∃ a z, Omega.HasType [] [] f.term (.arr a z) ∧ Omega.HasType [] [] u.term a := by
  rw [applicationBoundary sr]
  constructor <;> rintro ⟨f,u,b,c,hf,hu,tf,tu,no⟩ <;> refine ⟨f,u,b,c,hf,hu,tf,tu,?_⟩
  · exact fun d => no ((closedInterface (scopeOfPositive (skPositive hf)) (scopeOfPositive (skPositive hu))).mpr d)
  · exact fun ht => no ((closedInterface (scopeOfPositive (skPositive hf)) (scopeOfPositive (skPositive hu))).mp ht)

/-- The only positive, non-simply-typable S/K tree of at most six leaves
    in the exhaustive graph check. -/
def sixS : Tree := .app (.app .s .s) (.app .s (.app .s (.app .s .s)))

private theorem simpleSU (ha : valid a = true) (hb : valid b = true) (hc : valid c = true) :
    Q002.UnfoldOnly g substComb (sTy a b c) := by
  apply Q002.UnfoldOnly.lam (by simp [valid,ha,hb,hc])
  apply Q002.UnfoldOnly.lam (by simp [valid,ha,hb])
  exact .lam ha (.app (.app (.var rfl (by simp [valid,ha,hb,hc])) (.var rfl ha))
    (.app (.var rfl (by simp [valid,ha,hb])) (.var rfl ha)))

private abbrev q := Ty.var 0
private abbrev aTy := Ty.var 1
private abbrev streamBody := Ty.arr (.var 1) (.var 0)
private abbrev stream := Ty.mu streamBody
private abbrev t := Ty.arr aTy stream
private abbrev v := Ty.arr aTy q
private abbrev w := Ty.arr t v
private abbrev j := Ty.arr w t
private abbrev k := Ty.arr j w

theorem sixSUnfoldOnly :
    Q002.UnfoldOnly [] sixS.term (.arr k (.arr j v)) := by
  have last : Q002.UnfoldOnly [] substComb (.arr t (.arr v t)) := by
    apply Q002.UnfoldOnly.lam rfl
    apply Q002.UnfoldOnly.lam rfl
    apply Q002.UnfoldOnly.lam rfl
    have fx : Q002.UnfoldOnly [aTy,v,t] (.app (.var 2) (.var 0)) stream :=
      .app (.var rfl rfl) (.var rfl rfl)
    exact .app (.unfold (b := streamBody) fx) (.app (.var rfl rfl) (.var rfl rfl))
  have two := Q002.UnfoldOnly.app (simpleSU (a:=t) (b:=v) (c:=t) rfl rfl rfl) last
  have three := Q002.UnfoldOnly.app (simpleSU (a:=w) (b:=t) (c:=t) rfl rfl rfl) two
  have four := Q002.UnfoldOnly.app (simpleSU (a:=j) (b:=w) (c:=t) rfl rfl rfl) three
  have left := Q002.UnfoldOnly.app (g:=[])
    (simpleSU (a:=k) (b:=.arr j t) (c:=.arr j v) rfl rfl rfl)
    (simpleSU (a:=j) (b:=t) (c:=v) rfl rfl rfl)
  exact .app left four

theorem sixSOmega : Omega.Typable sixS.term := Q002.unfoldOnlyTypable sixSUnfoldOnly

end Problem5.Work.Q001Basis
