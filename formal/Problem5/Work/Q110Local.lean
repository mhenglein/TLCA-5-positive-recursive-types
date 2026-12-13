import Problem5.Work.Q110Head

namespace Problem5.Work.Q110Local
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (nodes)
open Q110OuterCall (Available Replace Outer closeSize)
open Q110Head (Least)
open Q025UniversalDomains (bottom bottomKind)
open Q015Reduction (Good)
open Omega

/-- The l surrounding locals have indices [s,s+l) below s new lambdas. -/
def uses (l s : Nat) : Term → Bool
  | .var i => decide (s ≤ i ∧ i < s+l)
  | .lam b => uses l (s+1) b
  | .app f u => uses l s f || uses l s u

/-- At the root use op = false. A lambda in operator position is a redex.
    A local variable in operator position is a call on that local. -/
def demand (l s : Nat) (op : Bool) : Term → Bool
  | .var i => op && decide (s ≤ i ∧ i < s+l)
  | .lam b => op || demand l (s+1) false b
  | .app f u => demand l s true f || demand l s false u

/-- Starting under k leading binders and j locals, reach a call on a
    leading variable under l locals. Keep the literal argument u. -/
inductive Site (k : Nat) : Nat → Term → Nat → Term → Prop where
  | here : l ≤ i → i < l+k → Site k l (.app (.var i) u) l u
  | lam : Site k (j+1) b l u → Site k j (.lam b) l u
  | left : Site k j f l u → Site k j (.app f a) l u
  | right : Site k j a l u → Site k j (.app f a) l u

private theorem replace (site : Site k j m l u) (ok : Available k l u) :
    ∃ n, Replace k j m n := by
  induction site with
  | here lo hi => exact ⟨_, .here lo hi ok⟩
  | lam _ ih => obtain ⟨_,r⟩ := ih ok; exact ⟨_, .lam r⟩
  | left _ ih => obtain ⟨_,r⟩ := ih ok; exact ⟨_, .left r⟩
  | right _ ih => obtain ⟨_,r⟩ := ih ok; exact ⟨_, .right r⟩

private theorem smaller (site : Site k j m l u) : nodes u + l < nodes m + j := by
  induction site <;> simp only [nodes] <;> omega

private theorem closedArgument (site : Site k j m l u)
    (typed : Positive.HasType g m a) (len : g.length = j+k)
    (ok : ∀ t ∈ g, Positive.valid t = true) :
    ∃ t, Positive.HasType [] (closeTerm (l+k) u) t := by
  induction typed generalizing j with
  | var => cases site
  | lam valid _ ih =>
    cases site with
    | lam s => exact ih s (by simp; omega) (by simpa using And.intro valid ok)
  | app hf hu left right =>
    cases site with
    | here =>
      rw [← len]
      exact Q001Basis.closePositive hu ok
    | left s => exact left s len ok
    | right s => exact right s len ok
  | fold _ _ ih | unfold _ ih => exact ih site len ok

private theorem changeUnused (h : HasType d g m a) (sc : InScope n m)
    (absent : uses l s m = false)
    (keep : ∀ i, i < n → ¬ (s ≤ i ∧ i < s+l) → g'[i]? = g[i]?) :
    HasType d g' m a := by
  induction h generalizing n s g' with
  | var atI k =>
    simp only [uses, decide_eq_false_iff_not] at absent
    exact .var ((keep _ sc absent).trans atI) k
  | lam k _ ih =>
    apply HasType.lam k
    apply ih sc (s := s+1) absent
    intro i hi out
    cases i with
    | zero => rfl
    | succ i => exact keep i (by omega) (by omega)
  | app _ _ hf hu =>
    rw [uses, Bool.or_eq_false_iff] at absent
    exact .app (hf sc.1 absent.1 keep) (hu sc.2 absent.2 keep)
  | gen _ ih =>
    apply HasType.gen
    apply ih sc absent
    intro i hi out
    simp [List.getElem?_map, keep i hi out]
  | inst _ k ih => exact .inst (ih sc absent keep) k
  | conv _ eq k ih => exact .conv (ih sc absent keep) eq k

private theorem independent (sc : InScope (l+k) u) (typed : Typable (closeTerm (l+k) u))
    (absent : uses l 0 u = false) : Available k l u := by
  intro d g _ _ env
  obtain ⟨_,h⟩ := Q110Head.available sc typed d (List.replicate (l+k) bottom)
    (by
      intro i b loc
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? loc)
      exact bottomKind)
    (by simp) (by intro i _ hi; simp [show i < l+k by omega])
  refine ⟨_, changeUnused h sc absent ?_⟩
  intro i hi out
  rw [env i (by omega) hi]
  simp [hi]

private theorem normal (sc : InScope (s+l+k) m) (free : demand l s op m = false)
    (good : Good d g) (len : s+l+k ≤ g.length)
    (env : ∀ i, i < s+l+k → ¬ (s ≤ i ∧ i < s+l) → g[i]? = some bottom) :
    ∃ t, HasType d g m t ∧ (op = true → t = bottom) := by
  induction m generalizing s op g with
  | var i =>
    have hi : i < s+l+k := sc
    cases op with
    | false =>
      have loc := List.getElem?_eq_getElem (l := g) (i := i) (by omega)
      exact ⟨_,.var loc (good _ _ loc),by simp⟩
    | true =>
      simp [demand] at free
      exact ⟨_,.var (env i hi (by omega)) bottomKind, fun _ => rfl⟩
  | lam b ih =>
    rw [demand, Bool.or_eq_false_iff] at free
    have body : InScope (s+1+l+k) b := by
      rw [show s+1+l+k = s+l+k+1 by omega]
      exact sc
    obtain ⟨t,h,_⟩ := ih body free.2 (Q015Reduction.goodConsFull bottomKind good)
      (by simp; omega) (by
        intro i hi out
        cases i with
        | zero => rfl
        | succ i => exact env i (by omega) (by omega))
    exact ⟨_, .lam bottomKind h, by simp [free.1]⟩
  | app f u hf hu =>
    rw [demand, Bool.or_eq_false_iff] at free
    obtain ⟨t,fn,eq⟩ := hf sc.1 free.1 good len env
    obtain ⟨a,arg,_⟩ := hu sc.2 free.2 good len env
    rw [eq rfl] at fn
    exact ⟨bottom,.app (.inst fn (.arr (Q012.resultKind arg) bottomKind)) arg,fun _ => rfl⟩

local macro "openSource%" : term => do
  return Lean.mkIdent (Lean.mkPrivateNameCore `Problem5.Work.Q110OuterCall
    `Problem5.Work.Q110OuterCall.openSource)

private theorem scope (h : InScope 0 (closeTerm k m)) : InScope k m := by
  induction k generalizing m with
  | zero => exact h
  | succ _ ih => exact ih (m := .lam m) h

/-- The argument must use an intervening binder. It must also contain
    a redex or a call headed by an intervening binder. -/
theorem necessary (h : Least (closeTerm k m)) (site : Site k 0 m l u) :
    uses l 0 u = true ∧ demand l 0 false u = true := by
  obtain ⟨g,_,len,ok,hg⟩ := openSource% h.closed h.sep.1
  obtain ⟨a,ha⟩ := closedArgument site hg (by omega) ok
  have cl : InScope 0 (closeTerm (l+k) u) := Q001Basis.scopeOfPositive ha
  have sc := scope cl
  have forbidden : ¬ Available k l u := by
    intro avail
    obtain ⟨_,r⟩ := replace site avail
    obtain ⟨closed,sep,lt⟩ := Q110OuterCall.shrink h.closed h.sep r
    exact (Nat.not_le_of_lt lt) (h.least _ closed sep)
  constructor
  · cases yes : uses l 0 u with
    | true => rfl
    | false =>
      exfalso
      apply forbidden
      apply independent sc _ yes
      apply Classical.byContradiction
      intro bad
      have le := h.least _ cl ⟨⟨[],a,by simp,ha⟩,bad⟩
      rw [closeSize, closeSize] at le
      have lt := smaller site
      omega
  · cases yes : demand l 0 false u with
    | true => rfl
    | false =>
      exfalso
      apply forbidden
      intro d g good bound outer
      obtain ⟨_,proof,_⟩ := normal (s := 0) (l := l) (k := k) (by simpa using sc) yes good
        (by omega) (by intro i hi out; exact outer i (by omega) (by omega))
      exact ⟨_,proof⟩

theorem controls :
    uses 2 0 (.app (.var 1) Term.identity) = true ∧
    demand 2 0 false (.app (.var 1) Term.identity) = true ∧
    uses 1 0 (.lam (.app (.var 0) (.var 1))) = true ∧
    demand 1 0 false (.lam (.app (.var 0) (.var 1))) = false ∧
    uses 1 0 (.lam (.app (.var 2) (.var 0))) = false ∧
    demand 1 0 false (.app Term.identity (.var 0)) = true ∧
    uses 1 0 (.app Term.identity Term.identity) = false ∧
    demand 1 0 false (.app Term.identity Term.identity) = true := by decide +kernel

end Problem5.Work.Q110Local
