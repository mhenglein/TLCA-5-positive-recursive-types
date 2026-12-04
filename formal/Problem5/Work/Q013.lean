import Problem5.Work.Q005
import Problem5.Positive

namespace Problem5.Work.Q013

open Omega
open Q005 (triple forward reverseApply outer probe bottom payload constantTy otherShared)

/-- W = λx y. x x. -/
def witness : Term := .lam (.lam (.app (.var 1) (.var 1)))

private theorem botKind : HasKind d bottom .star := .all (.var rfl)
private theorem resultKind : HasKind d payload .star := .arr botKind botKind
private theorem kKind : HasKind d constantTy .star := .all (.arr (.var rfl) resultKind)

theorem witnessType : HasType d g witness otherShared := by
  apply HasType.lam kKind
  apply HasType.lam kKind
  have x : HasType d (constantTy :: constantTy :: g) (.var 1) constantTy := .var rfl kKind
  have f : HasType d _ (.var 1) (.arr constantTy payload) := .inst x kKind
  exact .app f x

/-- A direct certificate of the more general sufficient interface. -/
theorem witnessOfSelfUse (ha : HasKind d a .star) (hb : HasKind d b .star)
    (useX : HasType d (b :: a :: g) (.app (.var 1) (.var 1)) c) :
    HasType d g witness (.arr a (.arr b c)) := .lam ha (.lam hb useX)

/-- Inside ∀L, K_L = ∀Z. Z → L. -/
private def kAtVar := Ty.all .star (.arr (.var 0) (.var 1))
def family := Ty.all .star (.arr kAtVar (.arr kAtVar (.var 0)))

/-- W and both published operands share one scheme over every payload L. -/
theorem familyTypings :
    HasType d g witness family ∧ HasType d g forward family ∧ HasType d g reverseApply family := by
  have hk : HasKind (.star :: d) kAtVar .star := .all (.arr (.var rfl) (.var rfl))
  have call {ctx m n} (f : HasType (.star :: d) ctx m kAtVar)
      (u : HasType (.star :: d) ctx n kAtVar) : HasType (.star :: d) ctx (.app m n) (.var 0) := by
    have hf : HasType _ _ m (.arr kAtVar (.var 0)) := .inst f hk
    exact .app hf u
  refine ⟨?_, ?_, ?_⟩ <;> apply HasType.gen <;> apply HasType.lam hk <;> apply HasType.lam hk
  all_goals exact call (.var rfl hk) (.var rfl hk)

/-- A common asymmetric type for which W fails. The two operands type,
and the first parameter type admits the usual self-application combinator. -/
def asymFirst := Ty.arr constantTy payload
def asymmetric := Ty.arr asymFirst (.arr constantTy payload)

theorem asymmetricTest :
    HasType d g forward asymmetric ∧ HasType d g reverseApply asymmetric ∧
      HasType d g Term.selfApp asymFirst := by
  have ha : HasKind d asymFirst .star := .arr kKind resultKind
  refine ⟨.lam ha (.lam kKind (.app (.var rfl ha) (.var rfl kKind))), ?_, ?_⟩
  · apply HasType.lam ha
    apply HasType.lam kKind
    have y : HasType d (constantTy :: asymFirst :: g) (.var 0) constantTy := .var rfl kKind
    have f : HasType d _ (.var 0) (.arr asymFirst payload) := .inst y ha
    exact .app f (.var rfl ha)
  · apply HasType.lam kKind
    have x : HasType d (constantTy :: g) (.var 0) constantTy := .var rfl kKind
    have f : HasType d _ (.var 0) (.arr constantTy payload) := .inst x kKind
    exact .app f x

def renameTerm (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | .app f a => .app (renameTerm r f) (renameTerm r a)
  | .lam b => .lam (renameTerm (upRen r) b)

def substTerm (s : Nat → Term) : Term → Term
  | .var i => s i
  | .app f a => .app (substTerm s f) (substTerm s a)
  | .lam b => .lam (substTerm (fun | 0 => .var 0 | i+1 => renameTerm Nat.succ (s i)) b)

/-- Full one-step pure beta reduction, with capture-avoiding substitution. -/
inductive Beta : Term → Term → Prop where
  | root : Beta (.app (.lam b) a) (substTerm (fun | 0 => a | i+1 => .var i) b)
  | lam : Beta b b' → Beta (.lam b) (.lam b')
  | left : Beta f f' → Beta (.app f a) (.app f' a)
  | right : Beta a a' → Beta (.app f a) (.app f a')

def InfiniteBeta (m : Term) : Prop :=
  ∃ t : Nat → Term, t 0 = m ∧ ∀ n, Beta (t n) (t (n+1))

private def nest : Nat → Term → Term
  | 0, m => m
  | n+1, m => .lam (nest n m)

private theorem nestStep (step : Beta m m') (n : Nat) : Beta (nest n m) (nest n m') := by
  induction n with
  | zero => exact step
  | succ n ih => exact .lam ih

private def pair := Term.app witness witness

private def trace : Nat → Term
  | 0 => .app triple witness
  | 1 => .app pair witness
  | 2 => .app (.lam pair) witness
  | n+3 => nest n pair

private theorem nestSucc (n : Nat) : nest n (.lam pair) = nest (n+1) pair := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Term.lam ih

/-- An actual infinite path from the literal term D W. -/
theorem tripleDiverges : InfiniteBeta (.app triple witness) := by
  refine ⟨trace, rfl, ?_⟩
  intro n
  match n with
  | 0 => exact Beta.root
  | 1 => exact Beta.left (Beta.root (a := witness))
  | 2 => exact Beta.root
  | n+3 =>
    have step : Beta pair (.lam pair) := Beta.root
    change Beta (nest n pair) (nest (n+1) pair)
    rw [← nestSucc]
    exact nestStep step n

/-- Instantiating the normalization premise recovers the ordinary exclusion. -/
theorem rejectsWitnessDomain (sn : ∀ m c, HasType d g m c → ¬ InfiniteBeta m)
    (hw : HasType d g witness a) : ¬ HasType d g triple (.arr a b) :=
  fun hd => sn _ _ (.app hd hw) tripleDiverges

/-- Types used to check a simply typed replacement N which still loops on W. -/
private abbrev arr := Ty.arr
private def vTy := arr bottom (arr (arr bottom (arr bottom bottom)) bottom)
private def vConsumer := arr vTy (arr vTy bottom)
private def pTy := arr vConsumer bottom
private def jOut := arr (arr pTy bottom) bottom
private def combine := arr pTy (arr jOut bottom)
private def rTy := Ty.all .star (arr (arr pTy (.var 0)) (.var 0))

/-- P = λx. (x V) V, using V from Q005. N = λo. o P. -/
def supplyTwice : Term := .lam (.app (.app (.var 0) probe) probe)
def replacement : Term := .lam (.app (.var 0) supplyTwice)

private theorem vKind : HasKind d vTy .star :=
  .arr botKind (.arr (.arr botKind (.arr botKind botKind)) botKind)
private theorem consumerKind : HasKind d vConsumer .star := .arr vKind (.arr vKind botKind)
private theorem pKind : HasKind d pTy .star := .arr consumerKind botKind
private theorem jKind : HasKind d jOut .star := .arr (.arr pKind botKind) botKind
private theorem rKind : HasKind d rTy .star := .all (.arr (.arr pKind (.var rfl)) (.var rfl))

private theorem simpleProbe : HasType d g probe vTy := by
  apply HasType.lam botKind
  apply HasType.lam (.arr botKind (.arr botKind botKind))
  exact .app (.app (.var rfl (.arr botKind (.arr botKind botKind))) (.var rfl botKind)) (.var rfl botKind)

private theorem pTyping : HasType d g supplyTwice pTy := by
  apply HasType.lam consumerKind
  exact .app (.app (.var rfl consumerKind) simpleProbe) simpleProbe

theorem replacementType : HasType d g replacement rTy := by
  apply HasType.gen
  apply HasType.lam (.arr pKind (.var rfl))
  exact .app (.var rfl (.arr pKind (.var rfl))) pTyping

/-- N W reaches a loop under a lambda, but the original outer context types N. -/
theorem replacementInOuter : HasType [] [combine] (outer replacement) bottom := by
  apply HasType.app _ replacementType
  apply HasType.lam rKind
  have r : HasType [] [rTy, combine] (.var 0) rTy := .var rfl rKind
  have t : HasType [] [rTy, combine] forward (arr pTy pTy) :=
    .lam pKind (.lam consumerKind (.app (.var rfl pKind) (.var rfl consumerKind)))
  have j : HasType [] [rTy, combine] reverseApply (arr pTy jOut) :=
    .lam pKind (.lam (.arr pKind botKind) (.app (.var rfl (.arr pKind botKind)) (.var rfl pKind)))
  have rt : HasType [] _ (.var 0) (arr (arr pTy pTy) pTy) := .inst r pKind
  have rj : HasType [] _ (.var 0) (arr (arr pTy jOut) jOut) := .inst r jKind
  exact .app (.app (.var rfl (.arr pKind (.arr jKind botKind))) (.app rt t)) (.app rj j)

private abbrev atom := Positive.Ty.var 0
private abbrev posArr := Positive.Ty.arr
private def simpleV := posArr atom (posArr (posArr atom (posArr atom atom)) atom)
private def simpleP := posArr (posArr simpleV (posArr simpleV atom)) atom

private theorem positiveP : Positive.HasType g supplyTwice simpleP := by
  have hv {ctx} : Positive.HasType ctx probe simpleV :=
    .lam rfl (.lam rfl (.app (.app (.var rfl rfl) (.var rfl rfl)) (.var rfl rfl)))
  exact .lam rfl (.app (.app (.var rfl rfl) hv) hv)

/-- The arrow-only positive typing of N, with a free type atom. -/
theorem replacementPositive : Positive.Typable replacement :=
  ⟨[], posArr (posArr simpleP atom) atom, (fun _ h => nomatch h), .lam rfl (.app (.var rfl rfl) positiveP)⟩

private theorem prependStep (h : Beta m n) (hn : InfiniteBeta n) : InfiniteBeta m := by
  obtain ⟨t, rfl, ht⟩ := hn
  refine ⟨fun | 0 => m | k+1 => t k, rfl, ?_⟩
  intro k
  cases k with
  | zero => exact h
  | succ k => exact ht k

/-- A non-normal inhabitant of the very same domain. -/
theorem expandedWitness :
    HasType [] [] (.app Term.identity witness) otherShared ∧
      InfiniteBeta (.app triple (.app Term.identity witness)) := by
  have k : HasKind [] otherShared .star := .arr kKind (.arr kKind resultKind)
  exact ⟨.app (.lam k (.var rfl k)) witnessType,
    prependStep (Beta.right (f := triple) (Beta.root (a := witness) (b := .var 0))) tripleDiverges⟩

private def alt (a b : Term) : Nat → Term
  | 0 => a
  | 1 => b
  | n+2 => alt a b n

private theorem cyclePath (hab : Beta a b) (hba : Beta b a) : InfiniteBeta a := by
  let rec steps : (n : Nat) → Beta (alt a b n) (alt a b (n+1))
    | 0 => hab
    | 1 => hba
    | n+2 => steps n
  exact ⟨alt a b, rfl, steps⟩

private theorem suspendedLoop : InfiniteBeta (.lam (.app supplyTwice supplyTwice)) := by
  let vv := Term.app probe probe
  let vvv := Term.app vv probe
  let middle := Term.app (.lam (.app (.app (.var 0) probe) probe)) probe
  have first : Beta vvv middle := .left (Beta.root (a := probe))
  have second : Beta middle vvv := Beta.root
  have loop := cyclePath (Beta.lam (Beta.left (a := probe) first))
    (Beta.lam (Beta.left (a := probe) second))
  apply prependStep (Beta.lam (Beta.root (a := supplyTwice) (b := .app (.app (.var 0) probe) probe)))
  exact prependStep (Beta.lam (Beta.left (a := probe) (Beta.root (a := probe)
    (b := .app (.app (.var 0) probe) probe)))) loop

/-- Both positive and Fω derivations above coexist with this infinite path. -/
theorem replacementDiverges : InfiniteBeta (.app replacement witness) := by
  apply prependStep (Beta.root (a := witness) (b := .app (.var 0) supplyTwice))
  exact prependStep (Beta.root (a := supplyTwice) (b := .lam (.app (.var 1) (.var 1)))) suspendedLoop

/-- W₀ = λx y. x P. Its syntax contains no occurrence of a variable applied to itself. -/
def simpleWitness : Term := .lam (.lam (.app (.var 1) supplyTwice))

/-- A literal application with two equal subterms, using de Bruijn equality. -/
def hasSelfApplication : Term → Bool
  | .var _ => false
  | .lam b => hasSelfApplication b
  | .app f a => decide (f = a) || hasSelfApplication f || hasSelfApplication a

theorem simpleWitnessSyntax : hasSelfApplication simpleWitness = false ∧
    hasSelfApplication replacement = false := ⟨rfl, rfl⟩

theorem simpleWitnessPositive : Positive.Typable simpleWitness :=
  ⟨[], posArr (posArr simpleP atom) (posArr atom atom), (fun _ h => nomatch h),
    .lam rfl (.lam rfl (.app (.var rfl rfl) positiveP))⟩

theorem simpleWitnessFamily : HasType d g simpleWitness family := by
  have hk : HasKind (.star :: d) kAtVar .star := .all (.arr (.var rfl) (.var rfl))
  apply HasType.gen
  apply HasType.lam hk
  apply HasType.lam hk
  have x : HasType _ (kAtVar :: kAtVar :: g.map (Ty.rename Nat.succ)) (.var 1) kAtVar := .var rfl hk
  have f : HasType _ _ (.var 1) (.arr pTy (.var 0)) := .inst x pKind
  exact .app f pTyping

theorem simpleWitnessExact : HasType d g simpleWitness otherShared :=
  .inst simpleWitnessFamily resultKind

private theorem applyingSimpleWitness : InfiniteBeta (.app simpleWitness supplyTwice) :=
  prependStep (Beta.root (a := supplyTwice) (b := .lam (.app (.var 1) supplyTwice))) suspendedLoop

theorem simpleWitnessDiverges : InfiniteBeta (.app triple simpleWitness) := by
  apply prependStep (Beta.root (a := simpleWitness) (b := .app (.app (.var 0) (.var 0)) (.var 0)))
  apply prependStep (Beta.left (a := simpleWitness) (Beta.root (a := simpleWitness)
    (b := .lam (.app (.var 1) supplyTwice))))
  exact prependStep (Beta.root (a := simpleWitness) (b := .app simpleWitness supplyTwice))
    applyingSimpleWitness

theorem replacementOnSimpleWitness : InfiniteBeta (.app replacement simpleWitness) :=
  prependStep (Beta.root (a := simpleWitness) (b := .app (.var 0) supplyTwice)) applyingSimpleWitness

end Problem5.Work.Q013
