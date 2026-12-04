import Problem5.Work.Q012Clients
import Problem5.Work.Q013

namespace Problem5.Work.Q012SKControl

open Positive
open Q013 (Beta)

inductive Tree where
  | s | k | app (f u : Tree)

def Tree.term : Tree → Term
  | .s => Q012Clients.sLeaf
  | .k => Term.kestrel
  | .app f u => .app f.term u.term

def Tree.leaves : Tree → Nat
  | .s | .k => 1
  | .app f u => f.leaves + u.leaves

def comp : Tree := .app (.app .s (.app .k .s)) .k
def ident : Tree := .app (.app .s .k) .k
def numeral : Tree := .app (.app .s comp) ident
def control : Tree := .app (.app numeral numeral) .k

theorem leafCounts : (comp.leaves, ident.leaves, numeral.leaves, control.leaves) =
    (4, 3, 8, 17) := rfl

/-- Finite full beta reduction, using the project's capture-avoiding one-step relation. -/
inductive Steps : Term → Term → Prop where
  | refl : Steps m m
  | next : Beta m n → Steps n p → Steps m p

private theorem leftSteps (h : Steps m n) (u : Term) : Steps (.app m u) (.app n u) := by
  induction h with
  | refl => exact .refl
  | next h _ ih => exact .next (.left h) ih

private theorem rightSteps (f : Term) (h : Steps m n) : Steps (.app f m) (.app f n) := by
  induction h with
  | refl => exact .refl
  | next h _ ih => exact .next (.right h) ih

private theorem append (h : Steps m n) (t : Steps n p) : Steps m p := by
  induction h with
  | refl => exact t
  | next h _ ih => exact .next h (ih t)

/-- The first two contractions expose the lambda in S B I. Every further
    step is under it. The endpoint is the literal Church numeral two. -/
theorem numeralReduces : Steps numeral.term Term.two := by
  apply Steps.next (Beta.left Beta.root)
  apply Steps.next Beta.root
  apply Steps.next (Beta.lam (.left (.left (.left .root))))
  apply Steps.next (Beta.lam (.left (.left .root)))
  apply Steps.next (Beta.lam (.left .root))
  apply Steps.next (Beta.lam (.left (.left (.left .root))))
  apply Steps.next (Beta.lam (.left (.left .root)))
  apply Steps.next (Beta.lam (.left .root))
  apply Steps.next (Beta.lam .root)
  apply Steps.next (Beta.lam (.lam (.left (.left .root))))
  apply Steps.next (Beta.lam (.lam (.left .root)))
  apply Steps.next (Beta.lam (.lam (.right (.left (.left (.left .root))))))
  apply Steps.next (Beta.lam (.lam (.right (.left (.left .root)))))
  apply Steps.next (Beta.lam (.lam (.right (.left .root))))
  apply Steps.next (Beta.lam (.lam (.right (.left (.left .root)))))
  apply Steps.next (Beta.lam (.lam (.right (.left .root))))
  exact .refl

theorem controlReduces : Steps control.term Term.twoTwoK :=
  leftSteps (append (leftSteps numeralReduces numeral.term) (rightSteps Term.two numeralReduces))
    Term.kestrel

private abbrev endo (a : Ty) := Ty.arr a a
private theorem arrValid (ha : valid a = true) (hb : valid b = true) : valid (.arr a b) = true := by
  simp [valid, ha, hb]

/-- Simple arrow instances at the leaves. No recursive reassignment rule. -/
private inductive Simple : Tree → Ty → Prop where
  | s : valid a = true → valid b = true → valid c = true →
      Simple .s (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)))
  | k : valid a = true → valid b = true → Simple .k (.arr a (.arr b a))
  | app : Simple f (.arr a b) → Simple u a → Simple (.app f u) b

private theorem simpleFold (h : Simple t a) : Q012.FoldOnly [] t.term a := by
  induction h with
  | s ha hb hc =>
    have hf := arrValid ha (arrValid hb hc)
    have hg := arrValid ha hb
    exact .lam hf (.lam hg (.lam ha (.app (.app (.var rfl hf) (.var rfl ha))
      (.app (.var rfl hg) (.var rfl ha)))))
  | k ha hb => exact .lam ha (.lam hb (.var rfl ha))
  | app _ _ ihf ihu => exact .app ihf ihu

private theorem identSimple (ha : valid a = true) : Simple ident (endo a) :=
  .app (.app (.s ha (arrValid ha ha) ha) (.k ha (arrValid ha ha))) (.k ha ha)

private theorem compSimple (ha : valid a = true) : Simple comp (.arr (endo a) (endo (endo a))) := by
  have d := arrValid ha ha
  have h := arrValid ha d
  have e := arrValid d d
  exact .app (.app (.s d h e) (.app (.k (arrValid h e) d) (.s ha ha ha))) (.k d ha)

private theorem numeralSimple (ha : valid a = true) : Simple numeral (endo (endo a)) := by
  have d := arrValid ha ha
  exact .app (.app (.s d d d) (compSimple ha)) (identSimple d)

theorem numeralScheme (ha : valid a = true) : Q012.FoldOnly [] numeral.term (endo (endo a)) :=
  simpleFold (numeralSimple ha)

/-- The two numeral instances use only simple leaf typings, and all
    recursive reassignment is the single fold in the final K. -/
theorem controlFoldOnly : Q012.FoldOnly [] control.term (endo Q012.stream) := by
  have iter := Simple.app (numeralSimple (a := endo Q012.stream) rfl)
    (numeralSimple (a := Q012.stream) rfl)
  exact .app (simpleFold iter) (.lam rfl (.fold (b := Q012.body) rfl (.lam rfl (.var rfl rfl))))

theorem controlOmega : Omega.Typable control.term := Q012.foldOnlyTypable controlFoldOnly

/-- Applied to System F term typability, the two arguments are respectively
    ordinary subject reduction and the published exclusion of 22K. -/
theorem exclusionTransfer (P : Term → Prop)
    (sr : ∀ {m n}, Beta m n → P m → P n) (published : ¬ P Term.twoTwoK) : ¬ P control.term := by
  have preserve {m n} (h : Steps m n) : P m → P n := by
    induction h with
    | refl => exact id
    | next h _ ih => exact fun yes => ih (sr h yes)
  exact fun yes => published (preserve controlReduces yes)

end Problem5.Work.Q012SKControl
