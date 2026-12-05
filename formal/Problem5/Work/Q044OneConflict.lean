import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q037UniversalObserver

namespace Problem5.Work.Q044OneConflict

open Q043ConsumerSets (Colored)
open Q031FixedObserver (observer occurrences SimplyTyped)
open Q001Basis (InScope)
open Q027NormalTest (Normal)

/-- Count actual selected-lambda/selected-domain conflicts at raw occurrences.
    Even the exceptional lambda must have selected output. -/
inductive Counted {V : Type} (S : V → Prop) : List V → Term → V → Nat → Prop where
  | var : g[i]? = some a → Counted S g (.var i) a 0
  | lam : (S c → ¬ S a ∧ S b) → Counted S (a :: g) m b n → Counted S g (.lam m) c n
  | conflict : S c → S a → S b → Counted S (a :: g) m b n → Counted S g (.lam m) c (n+1)
  | app : S c → Counted S g f c n → Counted S g u a k → Counted S g (.app f u) b (n+k)

theorem ofColored (h : Colored S g m a) : Counted S g m a 0 := by
  induction h with
  | var loc => exact .var loc
  | lam rule _ ih => exact .lam rule ih
  | app selected _ _ hf hu => exact .app selected hf hu

private theorem stripZero (h : Counted S g m a n) (zero : n = 0) : Colored S g m a := by
  induction h with
  | var loc => exact .var loc
  | lam rule _ ih => exact .lam rule (ih zero)
  | conflict => omega
  | app selected _ _ hf hu => exact .app selected (hf (by omega)) (hu (by omega))

theorem zeroIff : Counted S g m a 0 ↔ Colored S g m a :=
  ⟨fun h => stripZero h rfl, ofColored⟩

/-- Every selected coloring of L uses the exceptional lambda rule at L.
    Exceptions deeper in its body cannot pay for this occurrence. -/
theorem observerForcesConflict (h : Counted S g observer c n) (selected : S c) :
    ∃ a b k, S a ∧ S b ∧ Counted S (a :: g) (.app (.var 0) Term.identity) b k ∧ n = k+1 := by
  cases h with
  | lam rule body =>
    cases body with
    | app sk hk _ =>
      cases hk with
      | var loc => cases loc; exact False.elim ((rule selected).1 sk)
  | conflict _ domain output body => exact ⟨_,_,_,domain,output,body,rfl⟩

/-- No assumption on the operand or on the actual labels. -/
theorem observerNotColored (v : Term) : ¬ Colored S g (.app observer v) a := by
  intro h
  cases h with
  | app selected hl _ =>
    obtain ⟨_,_,k,_,_,_,eq⟩ := observerForcesConflict (ofColored hl) selected
    omega

private abbrev on := Eq true
private def color : Term → Bool
  | .lam _ => false
  | _ => true

/-- Every normal well-scoped term has an ordinary coloring in the all-true
    environment. Neutral terms have selected results. -/
private theorem normalColor (m : Term) (scope : InScope n m) (hn : Normal m) :
    Colored on (List.replicate n true) m (color m) := by
  induction m generalizing n with
  | var i =>
    have lt : i < n := scope
    exact .var (by simp [color,lt])
  | lam b ih =>
    apply Colored.lam (a := true) (b := color b) (by intro bad; cases bad)
    exact ih scope (fun _ step => hn _ (.lam step))
  | app f u hf hu =>
    have yes : on (color f) := by
      cases f with
      | var | app => rfl
      | lam => exact False.elim (hn _ Q013.Beta.root)
    exact .app yes (hf scope.1 (fun _ st => hn _ (.left st))) (hu scope.2 (fun _ st => hn _ (.right st)))

private theorem observerOne : Counted on [] observer true 1 := by
  apply Counted.conflict (S := on) (n := 0) (a := true) (b := true) rfl rfl rfl
  exact .app (c := true) rfl (.var rfl)
    (.lam (c := false) (a := true) (b := true) (by decide) (.var rfl))

/-- The witnessing derivation uses a single exceptional rule, at L itself. -/
theorem observerOneAtHead (scope : InScope 0 v) (hn : Normal v) :
    Counted on [] (.app observer v) false 1 :=
  .app rfl observerOne (ofColored (normalColor v scope hn))

/-- The labels and the assignment are existential; this is a raw closed-context test. -/
def HasCost (m : Term) (n : Nat) := ∃ (V : Type) (S : V → Prop) (a : V), Counted S [] m a n

def ExactlyOne (m : Term) := HasCost m 1 ∧ ¬ HasCost m 0

theorem zeroSystemF (h : HasCost m 0) :
    ∃ t, Q043ConsumerSets.Proper [] t ∧ Q043ConsumerSets.SystemF [] [] m t := by
  obtain ⟨_,_,_,colored⟩ := h
  exact Q043ConsumerSets.systemFTyping (zeroIff.mp colored)

theorem identityZero : HasCost Term.identity 0 :=
  ⟨Bool,on,false,Counted.lam (a := true) (b := true) (by decide) (.var rfl)⟩

theorem fixedCost (scope : InScope 0 v) (hn : Normal v) : ExactlyOne (.app observer v) :=
  ⟨⟨Bool,on,false,observerOneAtHead scope hn⟩,
   fun ⟨_,_,_,h⟩ => observerNotColored _ (zeroIff.mp h)⟩

theorem fixedOneConflict : Target.Separation ↔
    ∃ b j a, occurrences 0 b = 1 ∧ Normal (.lam b) ∧ SimplyTyped [] (.lam b) j ∧
      Positive.HasType [] (.app observer (.lam b)) a ∧ ¬Omega.Typable (.app observer (.lam b)) ∧
      ExactlyOne (.app observer (.lam b)) := by
  constructor
  · intro sep
    obtain ⟨b,j,a,once,hn,st,pos,no⟩ := Q031FixedObserver.fixedObserver.mp sep
    exact ⟨b,j,a,once,hn,st,pos,no,fixedCost (Q001Basis.scopeOfPositive pos).2 hn⟩
  · rintro ⟨b,j,a,once,hn,st,pos,no,_⟩
    exact Q031FixedObserver.fixedObserver.mpr ⟨b,j,a,once,hn,st,pos,no⟩

theorem separationIff : Target.Separation ↔
    ∃ m, ExactlyOne m ∧ Positive.Typable m ∧ ¬ Omega.Typable m := by
  constructor
  · intro sep
    obtain ⟨b,_,a,_,_,_,pos,no,one⟩ := fixedOneConflict.mp sep
    exact ⟨_,one,⟨[],a,by simp,pos⟩,no⟩
  · rintro ⟨m,_,pos,no⟩
    exact ⟨m,pos,no⟩

/-- L I already has the minimum conflict, a positive derivation and a System F derivation. -/
theorem smallControl :
    ExactlyOne (.app observer Term.identity) ∧
    Positive.HasType [] (.app observer Term.identity) (.arr (.var 0) (.var 0)) ∧
    Q043ConsumerSets.SystemF [] [] (.app observer Term.identity)
      (.arr Q027NormalTest.P Q027NormalTest.P) := by
  have sc : InScope 0 Term.identity := by change 0 < 1; decide
  have hn : Normal Term.identity := fun _ st => Q029NormalSpine.normalNoBeta (m := Term.identity) trivial st
  have kp : Q043ConsumerSets.Proper [] Q027NormalTest.P := .all (.arr (.var rfl) (.var rfl))
  have ka := Q043ConsumerSets.Proper.arr kp kp
  exact ⟨fixedCost sc hn,
    .app (.lam rfl (.app (.var rfl rfl) (.lam rfl (.var rfl rfl))))
      (.lam (a := .arr (.var 0) (.var 0)) rfl (.var rfl rfl)),
    .app (.lam (.arr ka ka) (.app (.var rfl (.arr ka ka)) (.lam kp (.var rfl kp))))
      (.lam ka (.var rfl ka))⟩

/-- Q037's uniform encoding puts every closed input at raw cost one while
    preserving the unrestricted target typability question in both directions. -/
theorem encodedBoundary (sc : InScope 0 m) :
    ExactlyOne (Q037UniversalObserver.subject m) ∧
    (Omega.Typable (Q037UniversalObserver.subject m) ↔ Omega.Typable m) := by
  have c := Q037UniversalObserver.conditions sc
  exact ⟨fixedCost c.1 c.2.1,Q037UniversalObserver.typableIff sc⟩

/-- The same raw minimum occurs for both target outcomes on Q037's literal controls. -/
theorem controls :
    ExactlyOne (Q037UniversalObserver.subject Term.identity) ∧
    Omega.Typable (Q037UniversalObserver.subject Term.identity) ∧
    ExactlyOne (Q037UniversalObserver.subject Q028PrefixObstruction.pair) ∧
    ¬ Omega.Typable (Q037UniversalObserver.subject Q028PrefixObstruction.pair) := by
  have idScope : InScope 0 Term.identity := by change 0 < 1; decide
  have pairScope : InScope 0 Q028PrefixObstruction.pair := by
    simp [Q028PrefixObstruction.pair,Q013.witness,InScope]
  exact ⟨(encodedBoundary idScope).1,⟨[],[],_,by simp,Q037UniversalObserver.controls.1⟩,
    (encodedBoundary pairScope).1,Q037UniversalObserver.controls.2⟩

end Problem5.Work.Q044OneConflict
