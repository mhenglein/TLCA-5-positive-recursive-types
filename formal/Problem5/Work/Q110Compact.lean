import Problem5.Work.Q109Separation

namespace Problem5.Work.Q110Compact

open Omega
open Q015Reduction (Good)
open Q109CallbackOrigin (View)
open Q109GapSpines (Gap)

/-- A literal call of variable i on argument u, possibly under other binders.
The argument is written at the call site, where those binders are in scope. -/
inductive Supplies : Nat → Term → Term → Prop where
  | here : Supplies i u (.app (.var i) u)
  | binder : Supplies (i+1) u m → Supplies i u (.lam m)
  | fn : Supplies i u f → Supplies i u (.app f x)
  | arg : Supplies i u x → Supplies i u (.app f x)

/-- Follow one call to the shared function. Its actual argument must have an
instance of the original callback parameter type, even under local binders. -/
theorem suppliedInstance (origin : Q109SharedDomain.Origin dk G e seed)
    (kg : HasKind dk G .star) (typed : HasType d ctx m b) (good : Good d ctx)
    (atCall : Supplies i u m) (loc : ctx[i]? = some v) (view : View e seed d v) :
    ∃ d' g' σ, Good d' g' ∧ Q109SharedDomain.WellSub dk d' σ ∧
      HasType d' g' u (G.subst σ) := by
  induction typed generalizing i v with
  | var => cases atCall
  | lam ka _ ih =>
    cases atCall with
    | binder inside => exact ih (Q015Reduction.goodConsFull ka good) inside loc view
  | app hf hu ihf ihu =>
    cases atCall with
    | here =>
      have useAt := Q109CallbackOrigin.variableOrderedAt hf rfl loc (good _ _ loc)
      obtain ⟨τ, wt, path⟩ := view
      obtain ⟨σ, ws, eq⟩ := Q109SharedDomain.domainAt origin wt path useAt
      exact ⟨_,_,σ,good,ws,.conv hu eq (Q001Basis.kindSub kg ws)⟩
    | fn inside => exact ihf good inside loc view
    | arg inside => exact ihu good inside loc view
  | @gen k d m b ctx _ ih =>
    have lifted : (ctx.map (Ty.rename Nat.succ))[i]? = some (v.rename Nat.succ) := by
      simpa using congrArg (Option.map (Ty.rename Nat.succ)) loc
    exact ih (Q015Reduction.genGoodFull good k) atCall lifted (Q109CallbackOrigin.viewLift view)
  | inst _ _ ih | conv _ _ _ ih => exact ih good atCall loc view

/-- The two suppliers may occur anywhere in the client body, including inside
one another. No bound is imposed on result types, contexts, or constructor kinds. -/
theorem redexSeedImpossible (zeroGap : Gap 0 0 cb) (oneGap : Gap 0 1 cb)
    (shape : Q104RigidReserve.SeedShape 0 0 extra seedBody)
    (push : Supplies 0 (.lam seedBody) body)
    (peel : Supplies 0 (.lam (.app (.var 0) u)) body) (good : Good d ctx) :
    ¬ HasType d ctx (.app (.lam body) (.lam cb)) result := by
  intro typed
  obtain ⟨e,g,t,b,wf,op,callback⟩ := Q109CallbackOrigin.appInputs typed good rfl
  obtain ⟨k,G,tail,out,kg,_,bodyTy,origin⟩ := Q109SharedDomain.generic callback wf
  have client := Q027NormalTest.lambdaBody op wf
  cases Q012.resultKind op with
  | arr kt _ =>
    have gc := Q015Reduction.goodConsFull kt wf
    obtain ⟨_,_,_,gp,wp,p⟩ := suppliedInstance origin kg client gc push rfl Q109CallbackOrigin.viewId
    obtain ⟨_,_,_,gl,wl,l⟩ := suppliedInstance origin kg client gc peel rfl Q109CallbackOrigin.viewId
    exact Q109Separation.excludeGapsSeed kg bodyTy rfl zeroGap oneGap shape p wp gp l wl gl

/-- Specialization to the original push operator K. -/
theorem redexImpossible (zeroGap : Gap 0 0 cb) (oneGap : Gap 0 1 cb)
    (push : Supplies 0 Term.kestrel body)
    (peel : Supplies 0 (.lam (.app (.var 0) u)) body) (good : Good d ctx) :
    ¬ HasType d ctx (.app (.lam body) (.lam cb)) result :=
  redexSeedImpossible zeroGap oneGap (.binder (.seed .start)) push peel good

open Q055PushPeel (atom R step)
open Q109UnequalGaps (gapBody twoGaps)

/-- In context [f,a], pass f the operation λr.r (a (f K)). -/
def clientBody : Term :=
  .app (.var 0) (.lam (.app (.var 0) (.app (.var 2) (.app (.var 1) Term.kestrel))))

/-- λa.(λf.f (λr.r (a (f K)))) (λg y.g (λz.g (g y))). -/
def witness : Term := .lam (.app (.lam clientBody) (.lam (.lam gapBody)))

theorem size : Q039LinearExpansion.nodes witness = 25 := rfl

theorem callbackPositive : Positive.HasType ctx (.lam (.lam gapBody)) (.arr step step) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := R) (.var rfl rfl)
  exact .fold (b := .arr (.var 1) (.var 0)) rfl
    (.lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl))))

theorem positive : Positive.HasType [] witness (.arr (.arr step atom) step) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := .arr step step)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := atom) (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl))
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    exact .lam rfl (.fold (b := .arr (.var 1) (.var 0)) rfl (.lam rfl (.var rfl rfl)))
  · exact callbackPositive

theorem closed : Q001Basis.InScope 0 witness := Q001Basis.scopeOfPositive positive

theorem noOmega : ¬ Omega.Typable witness := by
  rintro ⟨d,g,t,wf,h⟩
  have good : Good d g := fun _ a loc => wf a (List.mem_of_getElem? loc)
  obtain ⟨_,_,_,_,_,_,_,_,gok,_,bodyTy,_⟩ := Q109CallbackOrigin.lambdaOrigin h good
  exact redexImpossible (.binder twoGaps.1) (.binder twoGaps.2)
    (.arg (.binder (.arg (.arg .here)))) .here gok bodyTy

/-- Twenty-eight is strictly above the minimum closed separator size. -/
theorem shorterThan28 :
    ∃ m, Q001Basis.InScope 0 m ∧ Q039LinearExpansion.nodes m < 28 ∧
      Positive.Typable m ∧ ¬ Omega.Typable m :=
  ⟨witness,closed,by rw [size]; decide,⟨[],_,by simp,positive⟩,noOmega⟩

end Problem5.Work.Q110Compact
