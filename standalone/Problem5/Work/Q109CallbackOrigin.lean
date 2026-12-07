import Problem5.Work.Q024OrderedInstances
import Problem5.Work.Q026Telescope
import Problem5.Work.Q055PushPeel
import Problem5.Work.Q015Reduction
import Problem5.Work.Q027NormalTest

namespace Problem5.Work.Q109CallbackOrigin

open Omega
open Q006Confluence
open Q015Reduction (Good LambdaView lambdaView)
open Q024OrderedInstances (Elim Ordered)
open Q055PushPeel (peel)

/-!
This file isolates the typing information shared by the two calls of the
callback in the #109 held redex.  The main result is deliberately an
inversion result: it does not choose a System F type or identify the two
call-site instantiations.  It records the generic lambda declaration, the
conversion to its leading universal telescope, and the two independent
ordered variable paths.  The obstruction module can then specialize those
paths in its own ambient contexts.
-/

/-- The callback body after the captured K has been exposed.  Its immediate
    term context is `[y,g,…]`. -/
def capturedBody : Term :=
  .app (.var 1)
    (.app Term.kestrel (.app (.var 1) (.app (.var 1) (.var 0))))

/-- The argument supplied to the duplicated callback in the held redex. -/
def sharingBody : Term :=
  .app (.app (.var 0) (.lam (.app (.var 0) (.var 3))))
    (.app (.app (.var 0) Term.kestrel) (.var 1))

/-- The two outer binders are the surviving seed and the argument of its
    peel.  The callback and its two calls are kept unreduced. -/
def held : Term :=
  .lam (.lam (.app (.lam sharingBody) (.lam (.lam capturedBody))))

/-- A derivation can expose the application premises even when generalization,
    instantiation, and conversion occur above the application node. -/
theorem appInputs (h : HasType d g m t) (ok : Good d g)
    (eq : m = .app f u) :
    ∃ d' g' a b, Good d' g' ∧
      HasType d' g' f (.arr a b) ∧ HasType d' g' u a := by
  induction h with
  | app hf hu _ _ =>
    cases eq
    exact ⟨_, _, _, _, ok, hf, hu⟩
  | @gen k d m b g _ ih => exact ih (Q015Reduction.genGoodFull ok k) eq
  | inst _ _ ih | conv _ _ _ ih => exact ih ok eq
  | var | lam => cases eq

/-- Exact arrow inversion for a lambda.  `lambdaView` is what removes any
    constructor rules on the unique path to the lambda-introduction rule. -/
theorem lambdaArrow (h : HasType d g (.lam body) (.arr a b)) :
    ∃ a' b', Conv (.arr a b) (.arr a' b') ∧ HasKind d a' .star ∧
      HasType d (a' :: g) body b' := by
  obtain ⟨v, cv, view⟩ := lambdaView h
  cases view with
  | arrow ka hb =>
    exact ⟨_, _, cv, ka, hb⟩
  | all inner => exact (arrNotAll cv).elim

/-- Collect all leading universal binders on the lambda's type.  The context
    in which the lambda body is typed is existential here; the equality on its
    kind context is the useful part for telescope obstruction proofs. -/
theorem originView (view : LambdaView d g body t) (ok : Good d g) :
    ∃ ks a b d' g',
      d' = ks.reverse ++ d ∧
      Good d' (a :: g') ∧
      HasKind d' a .star ∧
      HasType d' (a :: g') body b ∧
      Conv t (Q026Telescope.telescope ks (.arr a b)) := by
  induction view with
  | @arrow d a g m b ka hb =>
    exact ⟨[], _, _, d, g, rfl, Q015Reduction.goodConsFull ka ok, ka, hb, .refl⟩
  | @all k d body t g inner ih =>
    obtain ⟨ks, a, b, d', g', hd, gok, ka, hb, cv⟩ := ih
      (Q015Reduction.genGoodFull ok k)
    refine ⟨k :: ks, a, b, d', g', ?_, gok, ka, hb, ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using hd
    · exact .all cv

/-- Lambda-origin extraction for an arbitrary typed lambda.  The result keeps
    the whole leading-universal telescope and the exact body derivation. -/
theorem lambdaOrigin
    (h : HasType d g (.lam body) t) (ok : Good d g) :
    ∃ v ks a b d' g',
      Conv t v ∧
      d' = ks.reverse ++ d ∧
      Good d' (a :: g') ∧
      HasKind d' a .star ∧
      HasType d' (a :: g') body b ∧
      Conv v (Q026Telescope.telescope ks (.arr a b)) := by
  obtain ⟨v, cv, view⟩ := lambdaView h
  obtain ⟨ks, a, b, d', g', hd, gok, ka, hb, shape⟩ := originView view ok
  exact ⟨v, ks, a, b, d', g', cv, hd, gok, ka, hb, shape⟩

/-- A variable's declared type reaches its use type through only the
    constructor rules which preserve the raw term.  `Ordered` is the public
    telescope-aware relation used by Q024. -/
theorem variableOrderedAt
    (h : HasType d g m u) (subject : m = .var i)
    (loc : g[i]? = some t)
    (kt : HasKind d t .star) : Ordered d t u := by
  induction h generalizing i t with
  | var found _ =>
    cases subject
    cases Option.some.inj (loc.symm.trans found)
    exact .elim .base
  | lam | app => cases subject
  | @gen k d m b g inner ih =>
    have subject' : m = .var i := subject
    have lifted : (g.map (Ty.rename Nat.succ))[i]? =
        some (t.rename Nat.succ) := by
      simp [loc]
    exact .gen (ih subject' lifted (Q001Basis.kindRen kt (fun _ _ e => e)))
      .refl (.all (Q012.resultKind inner))
  | inst inner ka ih =>
    exact Q024OrderedInstances.orderedInst (ih subject loc kt) ka
  | conv inner cv kb ih =>
    exact Q024OrderedInstances.orderedConv (ih subject loc kt) cv kb

/-! The next predicate is the common-origin link.  A current declaration is
    an instance of one fixed source declaration; source and target kind
    contexts may differ. -/

def WellSub (d d' : List Kind) (s : Nat → Ty) : Prop :=
  ∀ i k, d[i]? = some k → HasKind d' (s i) k

def View (d : List Kind) (a : Ty) (d' : List Kind) (u : Ty) : Prop :=
  ∃ s, WellSub d d' s ∧ Elim d' (a.subst s) u

theorem viewId : View d a d a := by
  refine ⟨Ty.var, ?_, ?_⟩
  · intro i k loc
    exact .var loc
  · simpa [Q006Confluence.tyIdentity] using (Elim.base (d := d) (u := a))

/-- Generalizing over a constructor variable preserves an instance of the original declaration. -/
theorem viewLift (h : View d a d' u) :
    View d a (k :: d') (u.rename Nat.succ) := by
  obtain ⟨s, hs, path⟩ := h
  let shift : Nat → Ty := fun i => (s i).rename Nat.succ
  have hs' : WellSub d (k :: d') shift := by
    intro i j loc
    exact Q001Basis.kindRen (hs i j loc) (fun _ _ e => e)
  have lifted := Q024OrderedInstances.elimSub path
    (s := fun i => .var (i+1))
    (d' := k :: d') (by
      intro i j loc
      exact .var loc)
  refine ⟨shift, hs', ?_⟩
  simpa only [Q006Confluence.tySS, Q023Normalization.substVarRename] using lifted

/- Carry one source declaration through application inversion. -/
theorem appInputsAt
    (seedKinds : List Kind) (seed : Ty)
    (hseed : View seedKinds seed d a)
    (h : HasType d ctx m t) (loc : ctx[0]? = some a) (ok : Good d ctx)
    (eq : m = .app f u) :
    ∃ d' g' x y, Good d' g' ∧
      HasType d' g' f (.arr x y) ∧ HasType d' g' u x ∧
      ∃ a', g'[0]? = some a' ∧ View seedKinds seed d' a' := by
  induction h generalizing a with
  | app hf hu _ _ =>
    cases eq
    exact ⟨_, _, _, _, ok, hf, hu, a, loc, hseed⟩
  | @gen k d m b g inner ih =>
    have loc' : (g.map (Ty.rename Nat.succ))[0]? =
        some (a.rename Nat.succ) := by
      simpa using congrArg (Option.map (Ty.rename Nat.succ)) loc
    obtain ⟨d', g', x, y, ok', hf, hu, a', loc, view⟩ :=
      ih (a := a.rename Nat.succ) (hseed := viewLift hseed)
        loc' (Q015Reduction.genGoodFull ok k) eq
    exact ⟨d', g', x, y, ok', hf, hu, a', loc, view⟩
  | inst _ _ ih | conv _ _ _ ih => exact ih hseed loc ok eq
  | var | lam => cases eq

def CallOrigin (seedKinds : List Kind) (seed : Ty) (term : Term) : Prop :=
  ∃ kinds context declaration input output,
    Good kinds context ∧
    context[0]? = some declaration ∧
    View seedKinds seed kinds declaration ∧
    Ordered kinds declaration (.arr input output) ∧
    HasType kinds context term input

private theorem omegaScope (h : HasType d g m t) :
    Q001Basis.InScope g.length m := by
  induction h with
  | var found _ => exact List.getElem?_eq_some_iff.mp found |>.choose
  | lam _ _ ih => exact ih
  | app _ _ ihf ihu => exact ⟨ihf, ihu⟩
  | gen _ ih => simpa using ih
  | inst _ _ ih => exact ih
  | conv _ _ _ ih => exact ih

private theorem callOriginAt
    (seedKinds : List Kind) (seed : Ty)
    (h : HasType d ctx (.app (.var 0) term) result)
    (hseed : View seedKinds seed d a) (loc : ctx[0]? = some a)
    (ok : Good d ctx) :
    CallOrigin seedKinds seed term := by
  obtain ⟨d', g', x, y, ok', hf, hu, decl, loc, view⟩ :=
    appInputsAt seedKinds seed hseed h loc ok rfl
  have scope := omegaScope hf
  cases g' with
  | nil => cases scope
  | cons dcl rest =>
    have loc' : (dcl :: rest)[0]? = some dcl := by rfl
    have same : dcl = decl := by simpa using loc
    subst decl
    have kdcl : HasKind d' dcl .star := ok' 0 dcl loc'
    exact ⟨d', dcl :: rest, dcl, x, y, ok', loc', view,
      variableOrderedAt hf rfl loc' kdcl, hu⟩

/-- Both callback calls retain one common source declaration.  Their target
    contexts, endpoint types, and constructor substitutions remain separate. -/
theorem sharedCallsAt
    (seedKinds : List Kind) (seed : Ty)
    (hseed : View seedKinds seed d a)
    (h : HasType d ctx sharingBody t) (loc : ctx[0]? = some a)
    (ok : Good d ctx) :
    CallOrigin seedKinds seed (.lam (.app (.var 0) (.var 3))) ∧
      CallOrigin seedKinds seed Term.kestrel := by
  obtain ⟨d0, g0, x0, y0, ok0, hleft, hright, a0, loc0, view0⟩ :=
    appInputsAt seedKinds seed hseed h loc ok rfl
  obtain ⟨dr, gr, xr, yr, okr, hcall, hx, ar, locr, viewr⟩ :=
    appInputsAt seedKinds seed view0 hright loc0 ok0 rfl
  exact ⟨callOriginAt seedKinds seed hleft view0 loc0 ok0,
    callOriginAt seedKinds seed hcall viewr locr okr⟩

/-- The callback lambda itself supplies a single source declaration for both
    calls.  This is the interface consumed by the Q109 shared-domain proof. -/
theorem callbackBodyCalls
    (h : HasType d g (.lam sharingBody) t) (ok : Good d g) :
    ∃ v ks a b d' g',
      Conv t v ∧
      d' = ks.reverse ++ d ∧
      Good d' (a :: g') ∧
      HasKind d' a .star ∧
      HasType d' (a :: g') sharingBody b ∧
      Conv v (Q026Telescope.telescope ks (.arr a b)) ∧
      CallOrigin d' a (.lam (.app (.var 0) (.var 3))) ∧
      CallOrigin d' a Term.kestrel := by
  obtain ⟨v, ks, a, b, d', g', cv, hd, gok, ka, hb, shape⟩ :=
    lambdaOrigin h ok
  obtain ⟨left, right⟩ :=
    sharedCallsAt d' a (viewId (d := d') (a := a)) hb rfl gok
  exact ⟨v, ks, a, b, d', g', cv, hd, gok, ka, hb, shape, left, right⟩

/-- The final syntax connection for Q109.  Any typing of the held term gives
    the same operand declaration to the captured callback and to both calls in
    its body.  The two outer lambdas and all constructor rules are removed by
    `lambdaOrigin`; the remaining redex is inverted at one exact arrow. -/
theorem heldTypableOrigin (typed : Omega.Typable held) :
    ∃ d g t, Good d g ∧
      HasType d g (.lam (.lam capturedBody)) t ∧
      CallOrigin d t (.lam (.app (.var 0) (.var 3))) ∧
      CallOrigin d t Term.kestrel := by
  obtain ⟨d, g, z, wf, h⟩ := typed
  have good : Good d g := by
    intro i a loc
    exact wf a (List.mem_of_getElem? loc)
  obtain ⟨v₁, ks₁, a₁, b₁, d₁, g₁, cv₁, shape₁, good₁, ka₁, h₁, tail₁⟩ :=
    lambdaOrigin h good
  obtain ⟨v₂, ks₂, a₂, b₂, d₂, g₂, cv₂, shape₂, good₂, ka₂, h₂, tail₂⟩ :=
    lambdaOrigin h₁ good₁
  obtain ⟨d₃, g₃, a, b, good₃, hop, harg⟩ := appInputs h₂ good₂ rfl
  cases Q012.resultKind hop with
  | arr ka kb =>
    have body := Q027NormalTest.lambdaBody hop good₃
    have bodyGood : Good d₃ (a :: g₃) :=
      Q015Reduction.goodConsFull ka good₃
    obtain ⟨left, right⟩ :=
      sharedCallsAt d₃ a (viewId (d := d₃) (a := a)) body rfl bodyGood
    exact ⟨d₃, g₃, a, good₃, harg, left, right⟩

end Problem5.Work.Q109CallbackOrigin
