import Problem5.Work.Q078UnaryPackage

namespace Problem5.Work.Q080NormalValue

open Omega Q043ConsumerSets Q048OpenTails
open Q001Basis (InScope)
open Q029NormalSpine (Normal)
open Q062SpineReplay (apps)
open Q066NormalProjection (headArity maxSpine)
open Q006Confluence (tyRR tySR tyRS tyIdentity)

/-! A normal supplier with several leading formal parameters.

The important syntactic premise is `CallsAllowed`.  It says that a variable
may be the head of an application only when `allow` permits its de Bruijn
index.  Bare variables remain unrestricted, and entering a local lambda marks
the new binder as an allowed head.  Thus the leading parameters can be used as
ordinary values while local binders remain fully general.
-/

def headVar : Term → Option Nat
  | .var i => some i
  | .lam _ => none
  | .app f _ => headVar f

def underAllow (allow : Nat → Prop) : Nat → Prop
  | 0 => True
  | i+1 => allow i

def CallsAllowed (allow : Nat → Prop) : Term → Prop
  | .var _ => True
  | .lam b => CallsAllowed (underAllow allow) b
  | .app f u =>
      CallsAllowed allow f ∧ CallsAllowed allow u ∧
        match headVar f with
        | some i => allow i
        | none => True

def scheme (pre post D m : Nat) : Ty :=
  prefixTy pre
    (.all .star (.arr (prefixTy D (.var 0))
      (prefixTy (post + (D-m)) (.var 0))))

private theorem headVarSome {m : Term} :
    Q066NormalProjection.Neutral m → ∃ i, headVar m = some i := by
  intro neutral
  induction m with
  | var i => exact ⟨i, rfl⟩
  | lam b => cases neutral
  | app f u ih => exact ih neutral

def BodyEnv (d : List Kind) (g : List Ty) (n r D : Nat) (input : Ty)
    (allow : Nat → Prop) : Prop :=
  ∀ i, i < n → ∃ a, g[i]? = some a ∧
    ((i = r ∧ a = prefixTy D input) ∨
      (allow i ∧ i ≠ r ∧ a = Q025UniversalDomains.bottom) ∨
      (¬ allow i ∧ i ≠ r ∧ Proper d a))

private theorem envLam (env : BodyEnv d g n r D input allow) :
    BodyEnv d (Q025UniversalDomains.bottom :: g) (n+1) (r+1) D input (underAllow allow) := by
  intro i hi
  cases i with
  | zero =>
      refine ⟨Q025UniversalDomains.bottom, rfl, Or.inr (Or.inl ⟨trivial, by omega, rfl⟩)⟩
  | succ i =>
      have hi' : i < n := by omega
      obtain ⟨a,loc,role⟩ := env i hi'
      refine ⟨a, by simpa using loc, ?_⟩
      rcases role with ⟨head,rfl⟩ | ⟨head,notR,rfl⟩ | ⟨notHead,notR,proper⟩
      · exact Or.inl ⟨by omega, rfl⟩
      · exact Or.inr (Or.inl ⟨by simpa [underAllow] using head, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨by simpa [underAllow] using notHead, by omega, proper⟩)

private theorem callsLam {allow : Nat → Prop} {b : Term}
    (h : CallsAllowed allow (.lam b)) : CallsAllowed (underAllow allow) b := h

private theorem callsApp {allow : Nat → Prop} {f u : Term}
    (h : CallsAllowed allow (.app f u)) :
    CallsAllowed allow f ∧ CallsAllowed allow u ∧
      (∀ i, headVar f = some i → allow i) := by
  rcases h with ⟨hf,hu,head⟩
  refine ⟨hf,hu,?_⟩
  intro i eq
  simpa [eq] using head

private theorem neutralOfNormal {m : Term} (hn : Normal m)
    (notLam : ∀ b, m ≠ .lam b) : Q066NormalProjection.Neutral m := by
  cases m with
  | var => trivial
  | lam b => exact False.elim (notLam b rfl)
  | app f u =>
      change Normal f ∧ Normal u ∧ (∀ b, f ≠ .lam b) at hn
      change Q066NormalProjection.Neutral f
      exact neutralOfNormal hn.1 hn.2.2

theorem normalBody
    (hn : Normal m) (calls : CallsAllowed allow m) (sc : InScope n m)
    (bound : maxSpine m ≤ D) (pt : Proper d input)
    (env : BodyEnv d g n r D input allow) :
    ∃ a, Proper d a ∧ SystemF d g m a ∧
      (∀ {i}, headVar m = some i → allow i →
        a = prefixTy (D-headArity m) input) := by
  induction m generalizing g n r allow with
  | var i =>
      have locScope : i < n := sc
      obtain ⟨a,loc,role⟩ := env i locScope
      rcases role with ⟨eq,rfl⟩ | ⟨head,notR,rfl⟩ | ⟨notHead,notR,proper⟩
      · refine ⟨prefixTy D input,properPrefix D pt,.var loc (properPrefix D pt),?_⟩
        intro j hhead hj
        have : i = j := Option.some.inj hhead
        subst j
        simp [headArity]
      · have typed : SystemF d g (.var i) (prefixTy D input) := by
          exact openPackage (n := 0) (.var loc (properPackage 0)) (properPrefix D pt)
        refine ⟨prefixTy D input,properPrefix D pt,typed,?_⟩
        intro j hhead hj
        have : i = j := Option.some.inj hhead
        subst j
        simp [headArity]
      · refine ⟨a,proper,.var loc proper,?_⟩
        intro j hhead hj
        have : i = j := Option.some.inj hhead
        subst j
        exact False.elim (notHead hj)
  | lam b ih =>
      obtain ⟨a,pa,hb,shape⟩ := ih (g := Q025UniversalDomains.bottom :: g) (n := n+1)
        (r := r+1) (allow := underAllow allow) hn (callsLam calls)
        (by simpa [InScope] using sc) (by simpa [maxSpine] using bound) (envLam env)
      refine ⟨.arr Q025UniversalDomains.bottom a, .arr (properPackage 0) pa,
        .lam (properPackage 0) hb, ?_⟩
      intro i head allowed
      simp only [headVar] at head
      cases head
  | app f u ihf ihu =>
      have c := callsApp calls
      have hnf : Normal f := hn.1
      have hnu : Normal u := hn.2.1
      have scf : InScope n f := sc.1
      have scu : InScope n u := sc.2
      have hfBound : maxSpine f ≤ D := by
        have h : maxSpine f ≤ maxSpine (.app f u) := by
          simp [maxSpine]
          omega
        omega
      have huBound : maxSpine u ≤ D := by
        have h : maxSpine u ≤ maxSpine (.app f u) := by
          simp [maxSpine]
          omega
        omega
      obtain ⟨af,paf,hf,shape⟩ := ihf (g := g) (r := r) (allow := allow)
        hnf c.1 scf hfBound env
      obtain ⟨au,pau,hu,_⟩ := ihu (g := g) (r := r) (allow := allow)
        hnu c.2.1 scu huBound env
      obtain ⟨i,head⟩ := headVarSome (neutralOfNormal hnf hn.2.2)
      have allowed : allow i := c.2.2 i head
      have fshape := shape head allowed
      rw [fshape] at hf
      have headBound : headArity f + 1 ≤ D := by
        have h : headArity f + 1 ≤ maxSpine (.app f u) := by
          simp [maxSpine]
          omega
        omega
      have slots : D-headArity f = (D-headArity (.app f u))+1 := by
        simp [headArity]
        omega
      rw [slots] at hf
      have used := (SystemF.inst hf pau).app hu
      have used' : SystemF d g (.app f u)
          (prefixTy (D-headArity (.app f u)) input) := by
        simpa [prefixTy,instantiate,Ty.subst,tySR,tyIdentity] using used
      refine ⟨_,properPrefix (D-headArity (.app f u)) pt,used',?_⟩
      intro j hhead hj
      have jAllowed : allow j := c.2.2 j hhead
      have _ := shape hhead jAllowed
      rfl

end Problem5.Work.Q080NormalValue
