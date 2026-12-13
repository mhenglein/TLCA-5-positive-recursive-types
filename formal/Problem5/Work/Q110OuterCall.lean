import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q110OuterCall
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (nodes Separates)
open Q025UniversalDomains (bottom bottomKind)
open Q015Reduction (Good)

/-- At depth l below k leading binders, the leading variables occupy [l,l+k). -/
def Outer (k l : Nat) (g : List Omega.Ty) : Prop :=
  ∀ i, l ≤ i → i < l+k → g[i]? = some bottom

/-- One may choose the result type separately in each local context. -/
def Available (k l : Nat) (u : Term) : Prop :=
  ∀ d g, Good d g → l+k ≤ g.length → Outer k l g → ∃ a, Omega.HasType d g u a

theorem variableAvailable (bound : j < l+k) : Available k l (.var j) := by
  intro d g good len _
  have loc := List.getElem?_eq_getElem (l := g) (i := j) (by omega)
  exact ⟨_, .var loc (good _ _ loc)⟩

theorem closedAvailable (scope : InScope 0 u) (typed : Omega.Typable u) : Available k l u :=
  fun _ _ _ _ _ => Q039LinearExpansion.closedArgument scope typed

private theorem outerCons (h : Outer k l g) : Outer k (l+1) (a :: g) := by
  intro i lo hi
  cases i with
  | zero => omega
  | succ i => exact h i (by omega) (by omega)

theorem lambdaAvailable (h : Available k (l+1) b) : Available k l (.lam b) := by
  intro d g good len env
  obtain ⟨_, hb⟩ := h d (bottom :: g) (Q015Reduction.goodConsFull bottomKind good)
    (by simp; omega) (outerCons env)
  exact ⟨_, .lam bottomKind hb⟩

private theorem callAt (lo : l ≤ i) (hi : i < l+k) (arg : Available k l u)
    (good : Good d g) (len : l+k ≤ g.length) (env : Outer k l g)
    (want : Omega.HasKind d t .star) : Omega.HasType d g (.app (.var i) u) t := by
  obtain ⟨_, a⟩ := arg d g good len env
  exact .app (.inst (.var (env i lo hi) bottomKind) (.arr (Q012.resultKind a) want)) a

theorem callAvailable (lo : l ≤ i) (hi : i < l+k) (arg : Available k l u) :
    Available k l (.app (.var i) u) := by
  intro d g good len env
  exact ⟨bottom, callAt lo hi arg good len env bottomKind⟩

/-- Choose one site. Under l local lambdas the new outermost variable is l+k. -/
inductive Replace (k : Nat) : Nat → Term → Term → Prop where
  | here : l ≤ i → i < l+k → Available k l u →
      Replace k l (.app (.var i) u) (.var (l+k))
  | lam : Replace k (l+1) b b' → Replace k l (.lam b) (.lam b')
  | left : Replace k l f f' → Replace k l (.app f u) (.app f' u)
  | right : Replace k l u u' → Replace k l (.app f u) (.app f u')

theorem saving (h : Replace k l m n) : nodes n + 1 < nodes m := by
  induction h with
  | @here _ _ u _ _ _ =>
    have : 0 < nodes u := by cases u <;> simp [nodes]
    simp only [nodes]; omega
  | lam _ ih | left _ ih | right _ ih => simp only [nodes]; omega

section Source
open Positive

private theorem restrictSource (h : HasType g m a) (sc : InScope n m)
    (keep : ∀ i, i < n → g'[i]? = g[i]?) : HasType g' m a := by
  induction h generalizing n g' with
  | var atI k => exact .var ((keep _ sc).trans atI) k
  | lam k _ ih =>
    apply HasType.lam k
    apply ih sc
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact keep _ (Nat.lt_of_succ_lt_succ hi)
  | app _ _ hf hu => exact .app (hf sc.1 keep) (hu sc.2 keep)
  | fold vb _ ih => exact .fold vb (ih sc keep)
  | unfold _ ih => exact .unfold (ih sc keep)

private theorem extend (h : HasType g m a) : HasType (g ++ [b]) m a :=
  restrictSource h (Q001Basis.scopeOfPositive h) fun _ hi => List.getElem?_append_left hi

private theorem replaceSource (h : HasType g m a) (len : l+k = g.length)
    (r : Replace k l m n) : ∃ b, valid b = true ∧ HasType (g ++ [b]) n a := by
  induction h generalizing l n with
  | var => cases r
  | lam v _ ih =>
    cases r with
    | lam sub =>
      obtain ⟨b,vb,hb⟩ := ih (by simp; omega) sub
      exact ⟨b,vb,.lam v hb⟩
  | app hf hu ihf ihu =>
    cases r with
    | here _ _ _ =>
      have validResult := Q001Basis.resultValid (.app hf hu)
      exact ⟨_, validResult, .var (by rw [len]; simp) validResult⟩
    | left sub =>
      obtain ⟨b,vb,hb⟩ := ihf len sub
      exact ⟨b,vb,.app hb (extend hu)⟩
    | right sub =>
      obtain ⟨b,vb,hb⟩ := ihu len sub
      exact ⟨b,vb,.app (extend hf) hb⟩
  | fold vb _ ih =>
    obtain ⟨x,vx,hx⟩ := ih len r
    exact ⟨x,vx,.fold vb hx⟩
  | unfold _ ih =>
    obtain ⟨x,vx,hx⟩ := ih len r
    exact ⟨x,vx,.unfold hx⟩

private theorem body (h : HasType g m a) (eq : m = .lam b) :
    ∃ x t, valid x = true ∧ HasType (x :: g) b t := by
  induction h with
  | lam v h _ => cases eq; exact ⟨_,_,v,h⟩
  | fold _ _ ih | unfold _ ih => exact ih eq
  | var | app => cases eq

private theorem openSource (closed : InScope 0 (closeTerm k m))
    (pos : Typable (closeTerm k m)) :
    ∃ g t, g.length = k ∧ (∀ x ∈ g, valid x = true) ∧ HasType g m t := by
  induction k generalizing m with
  | zero =>
    obtain ⟨g,t,_,h⟩ := pos
    exact ⟨[],t,rfl,by simp,restrictSource h closed (by omega)⟩
  | succ k ih =>
    obtain ⟨g,t,len,ok,h⟩ := ih (m := .lam m) closed pos
    obtain ⟨x,b,vx,hb⟩ := body h rfl
    exact ⟨x::g,b,by simp [len],by simpa using And.intro vx ok,hb⟩

end Source

section Target
open Omega

private theorem recover (h : HasType d g n t) (good : Good d g) (len : l+k ≤ g.length)
    (env : Outer k l g) (r : Replace k l m n) : HasType d g m t := by
  induction h generalizing l m with
  | var _ want =>
    cases r with
    | here lo hi arg => exact callAt lo hi arg good len env want
  | lam ka _ ih =>
    cases r with
    | lam sub =>
      exact .lam ka (ih (Q015Reduction.goodConsFull ka good) (by simp; omega) (outerCons env) sub)
  | app hf hu ihf ihu =>
    cases r with
    | left sub => exact .app (ihf good len env sub) hu
    | right sub => exact .app hf (ihu good len env sub)
  | gen _ ih =>
    apply HasType.gen
    apply ih (Q015Reduction.genGoodFull good _) (by simpa using len) _ r
    intro i lo hi
    simp only [List.getElem?_map, env i lo hi]
    rfl
  | inst _ ka ih => exact .inst (ih good len env r) ka
  | conv _ eq ka ih => exact .conv (ih good len env r) eq ka

private theorem closeBottom (h : HasType [] (List.replicate k bottom) m t) :
    Typable (closeTerm k m) := by
  induction k generalizing m t with
  | zero => exact ⟨[], [], t, by simp, h⟩
  | succ k ih =>
    rw [List.replicate_succ] at h
    exact ih (.lam bottomKind h)

private theorem expand (scope : InScope k m) (r : Replace k 0 m n)
    (typed : Typable (closeTerm (k+1) n)) : Typable (closeTerm k m) := by
  obtain ⟨d,g,t,_,h⟩ := Q001Basis.openOfClosed (n := k+1) typed
  let w := max k g.length
  obtain ⟨a,ha⟩ := Q039LinearExpansion.bottomAt (n := w) h (Nat.le_max_right ..)
  have wk : k ≤ w := Nat.le_max_left ..
  have good : Good [] (List.replicate w bottom) := by
    intro i b loc
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? loc)
    exact bottomKind
  have env : Outer k 0 (List.replicate w bottom) := by
    intro i lo hi
    simp [show i < w by omega]
  have restored := recover ha good (by simp [wk]) env r
  apply closeBottom (t := a)
  exact Q001Basis.restrictTerm restored scope (by intro i hi; simp [hi, show i < w by omega])

end Target

theorem closeSize (k : Nat) (m : Term) : nodes (closeTerm k m) = nodes m + k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [closeTerm, ih, nodes]; omega

/-- The new binder costs one node. Even a variable argument gives a strict saving. -/
theorem shrink (closed : InScope 0 (closeTerm k m)) (sep : Separates (closeTerm k m))
    (r : Replace k 0 m n) :
    InScope 0 (closeTerm (k+1) n) ∧ Separates (closeTerm (k+1) n) ∧
    nodes (closeTerm (k+1) n) < nodes (closeTerm k m) := by
  obtain ⟨g,t,len,ok,h⟩ := openSource closed sep.1
  have scope := Q001Basis.scopeOfPositive h
  rw [len] at scope
  obtain ⟨b,vb,hb⟩ := replaceSource h (by omega) r
  have valid : ∀ x ∈ g ++ [b], Positive.valid x = true := by
    intro x mem
    rcases List.mem_append.mp mem with hx | hx
    · exact ok _ hx
    · simpa [List.mem_singleton.mp hx] using vb
  obtain ⟨c,hc⟩ := Q001Basis.closePositive hb valid
  rw [List.length_append, len] at hc
  refine ⟨Q001Basis.scopeOfPositive hc, ⟨⟨[], c, by simp, hc⟩, fun ht => sep.2 (expand scope r ht)⟩, ?_⟩
  rw [closeSize, closeSize]
  have := saving r
  omega

/-- Variables with any number of lambdas in front, including local projections. -/
def projection (depth : Nat) : Term → Bool
  | .var j => decide (j < depth)
  | .lam b => projection (depth+1) b
  | .app _ _ => false

private theorem projectionReady (h : projection (l+k) u = true) : Available k l u := by
  induction u generalizing l with
  | var j => exact variableAvailable (of_decide_eq_true h)
  | lam b ih =>
    apply lambdaAvailable
    apply ih
    rw [Nat.add_right_comm]
    exact h
  | app => contradiction

private def atRoot (k l : Nat) (u : Term) : Term → Bool
  | .var i => decide (l ≤ i ∧ i < l+k) && projection (l+k) u
  | _ => false

/-- Search the body after removing k leading lambdas. Count local binders in l. -/
def prune (k l : Nat) : Term → Bool
  | .var _ => false
  | .lam b => prune k (l+1) b
  | .app f u => atRoot k l u f || prune k l f || prune k l u

theorem detected (hit : prune k l m = true) : ∃ n, Replace k l m n := by
  induction m generalizing l with
  | var => contradiction
  | lam b ih =>
    obtain ⟨n,h⟩ := ih (l := l+1) hit
    exact ⟨_, .lam h⟩
  | app f u hf hu =>
    rcases Bool.or_eq_true_iff.mp hit with earlier | right
    · rcases Bool.or_eq_true_iff.mp earlier with root | left
      · cases f with
        | var i =>
          obtain ⟨bounds, arg⟩ := Bool.and_eq_true_iff.mp root
          obtain ⟨lo, hi⟩ := of_decide_eq_true bounds
          exact ⟨_, .here lo hi (projectionReady arg)⟩
        | lam | app => contradiction
      · obtain ⟨n,h⟩ := hf left
        exact ⟨_, .left h⟩
    · obtain ⟨n,h⟩ := hu right
      exact ⟨_, .right h⟩

/-- Minimality here compares only closed separators. -/
theorem least (closed : InScope 0 (closeTerm k m)) (sep : Separates (closeTerm k m))
    (minimal : ∀ w, InScope 0 w → Separates w → nodes (closeTerm k m) ≤ nodes w) :
    prune k 0 m = false := by
  cases hit : prune k 0 m with
  | false => rfl
  | true =>
    obtain ⟨n,r⟩ := detected hit
    obtain ⟨sc,s,lt⟩ := shrink closed sep r
    exact False.elim ((Nat.not_le_of_lt lt) (minimal _ sc s))

/-- Respect a local argument, shadowed operator, empty prefix and inner projection. -/
theorem controls :
    prune 1 0 (.lam (.app (.var 1) (.var 0))) = true ∧
    prune 1 0 (.lam (.app (.var 0) (.var 1))) = false ∧
    prune 0 0 (.lam (.app (.var 0) (.var 0))) = false ∧
    prune 1 0 (.app (.var 0) (.lam (.var 0))) = true := by decide

end Problem5.Work.Q110OuterCall
