import Problem5.Work.Q110Identity

namespace Problem5.Work.Q115Sub24Candidate

open Omega
open Q055PushPeel (atom R step)
open Q109UnequalGaps (gapBody twoGaps)
open Q038SourceSemantics (Equations denote arrow arrowInj noInputLoop)

/-! First constructive test: replace the two-node identity supplier in the
    24-node witness by the captured outer value `a`, saving one node. -/

def clientBodyF : Term :=
  .app (.var 0) (.lam (.app (.var 0)
    (.app (.var 2) (.app (.var 1) (.var 1)))))

def witnessF : Term := .lam (.app (.lam clientBodyF) (.lam (.lam gapBody)))

def clientBodyA : Term :=
  .app (.var 0) (.lam (.app (.var 0)
    (.app (.var 2) (.app (.var 1) (.var 2)))))

def witnessA : Term := .lam (.app (.lam clientBodyA) (.lam (.lam gapBody)))

theorem sizeF : Q039LinearExpansion.nodes witnessF = 23 := rfl
theorem sizeA : Q039LinearExpansion.nodes witnessA = 23 := rfl

/-! A second constructive route changes the callback rather than the client:
    `λg.g (λz.g z)` has two calls at different binder heights but one fewer
    node than `Q109UnequalGaps.gapBody`. -/

def simpleCallback : Term :=
  .lam (.app (.var 0) (.lam (.app (.var 1) (.var 0))))

/-- The full closed term obtained by substituting the seven-node callback into
    the 24-node client's callback slot. -/
def simpleWitness : Term :=
  .lam (.app (.lam Q110Identity.clientBody) simpleCallback)

theorem simpleSize : Q039LinearExpansion.nodes simpleWitness = 21 := rfl

theorem simpleCallbackNoPositive : ¬ Positive.Typable simpleCallback := by
  rintro ⟨g, a, good, h⟩
  have eqs := Q038SourceSemantics.sourceEquations h (fun _ _ => False)
  change Equations (List.map (fun t => denote t (fun _ _ => False)) g)
      simpleCallback (denote a (fun _ _ => False)) at eqs
  obtain ⟨x, y, outer, bodyEq⟩ := eqs
  obtain ⟨g0, gUse, argEq⟩ := bodyEq
  have gUse' : x = arrow g0 y := by simpa [Equations] using gUse
  obtain ⟨u, v, argType, argBody⟩ := argEq
  have argType' : g0 = arrow u v := by simpa [Equations] using argType
  obtain ⟨w, innerUse, zUse⟩ := argBody
  have innerUse' : x = arrow w v := by simpa [Equations] using innerUse
  have zUse' : u = w := by simpa [Equations] using zUse
  clear outer gUse argType innerUse zUse
  grind only [→ arrowInj, → noInputLoop]

private theorem appCallbackAt (h : Positive.HasType g m t)
    (eq : m = .app (.lam Q110Identity.clientBody) simpleCallback) :
    ∃ a b, Positive.HasType g (.lam Q110Identity.clientBody) (.arr a b) ∧
      Positive.HasType g simpleCallback a := by
  induction h with
  | var | lam => cases eq
  | app hf hu _ _ => cases eq; exact ⟨_, _, hf, hu⟩
  | fold _ _ ih => exact ih eq
  | unfold _ ih => exact ih eq

private theorem callbackAt (h : Positive.HasType g m t) (eq : m = simpleWitness) :
    ∃ a b, Positive.valid a = true ∧
      Positive.HasType (a :: g) simpleCallback b := by
  induction h with
  | var | app => cases eq
  | lam ha hb _ =>
    cases eq
    obtain ⟨_, _, _, hc⟩ := appCallbackAt hb rfl
    exact ⟨_, _, ha, hc⟩
  | fold _ _ ih => exact ih eq
  | unfold _ ih => exact ih eq

theorem simpleNoPositive : ¬ Positive.Typable simpleWitness := by
  rintro ⟨g, t, good, h⟩
  obtain ⟨binderTy, resultTy, binderValid, callback⟩ := callbackAt h rfl
  apply simpleCallbackNoPositive
  refine ⟨binderTy :: g, resultTy, ?_, callback⟩
  intro u hu
  simp only [List.mem_cons] at hu
  rcases hu with hhead | htail
  · subst u
    exact binderValid
  · exact good u htail

/-! A self-call `x x` forces the source denotation of `x` to be an arrow
    whose input is itself.  This is the small source-semantic obstruction used
    for the `f` seed below. -/

inductive SelfCall : Term → Prop where
  | here : SelfCall (.app (.var i) (.var i))
  | under : SelfCall b → SelfCall (.lam b)
  | fn : SelfCall f → SelfCall (.app f u)
  | arg : SelfCall u → SelfCall (.app f u)

theorem selfCallImpossible (call : SelfCall m)
    (eqs : Equations ctx m v) : False := by
  induction call generalizing ctx v with
  | @here i =>
    obtain ⟨x, fnEq, argEq⟩ := eqs
    change ctx[i]? = some (arrow x v) at fnEq
    change ctx[i]? = some x at argEq
    exact noInputLoop (Option.some.inj (argEq.symm.trans fnEq))
  | under _ ih =>
    obtain ⟨_, _, _, body⟩ := eqs
    exact ih body
  | fn _ ih =>
    obtain ⟨_, left, _⟩ := eqs
    exact ih left
  | arg _ ih =>
    obtain ⟨_, _, right⟩ := eqs
    exact ih right

theorem noPositiveF : ¬ Positive.Typable witnessF := by
  rintro ⟨g, a, good, h⟩
  exact selfCallImpossible
    (.under (.fn (.under (.arg (.under (.arg (.arg .here)))))))
    (Q038SourceSemantics.sourceEquations h (fun _ _ => False))

theorem noPositiveA : ¬ Positive.Typable witnessA := by
  rintro ⟨g, a, good, h⟩
  have eqs := Q038SourceSemantics.sourceEquations h (fun _ _ => False)
  change Equations (List.map (fun t => denote t (fun _ _ => False)) g)
      (.lam (.app (.lam clientBodyA) (.lam (.lam gapBody))))
      (denote a (fun _ _ => False)) at eqs
  simp only [Equations] at eqs
  obtain ⟨x, y, outer, appEq⟩ := eqs
  obtain ⟨f, fnEq, cbEq⟩ := appEq
  obtain ⟨p, q, fEq, clientEq⟩ := fnEq
  obtain ⟨g0, z, cbRoot, cbBodyEq⟩ := cbEq
  obtain ⟨rTy, fUse, rLam⟩ := clientEq
  have fUse' : p = arrow rTy q := by simpa [Equations] using fUse
  obtain ⟨rd, ro, rType, rBody⟩ := rLam
  obtain ⟨u, rUse, inner⟩ := rBody
  have rUse' : rd = arrow u ro := by simpa [Equations] using rUse
  obtain ⟨v, aUse, fA⟩ := inner
  have aUse' : x = arrow v u := by simpa [Equations] using aUse
  obtain ⟨t, fUse2, aArg⟩ := fA
  have fUse2' : p = arrow t v := by simpa [Equations] using fUse2
  have aArg' : x = t := by simpa [Equations] using aArg
  obtain ⟨yy, out, cbOut, gapEq⟩ := cbBodyEq
  obtain ⟨s, gCall, zLam⟩ := gapEq
  have gCall' : g0 = arrow s out := by simpa [Equations] using gCall
  obtain ⟨zd, zo, zEq, bodyEq⟩ := zLam
  obtain ⟨t2, gOuter, gInner⟩ := bodyEq
  have gOuter' : g0 = arrow t2 zo := by simpa [Equations] using gOuter
  obtain ⟨t3, gFn, yArg⟩ := gInner
  have gFn' : g0 = arrow t3 t2 := by simpa [Equations] using gFn
  have yArg' : yy = t3 := by simpa [Equations] using yArg
  clear fUse rUse aUse fUse2 aArg gCall gOuter gFn yArg
  grind only [→ arrowInj, → noInputLoop]

end Problem5.Work.Q115Sub24Candidate
