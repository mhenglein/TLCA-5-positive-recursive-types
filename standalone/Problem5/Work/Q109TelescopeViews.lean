import Problem5.Work.Q026Telescope
import Problem5.Work.Q055PushPeel
import Problem5.Work.Q104SeedSubterms
import Problem5.Omega
import Problem5.Work.Q006Confluence
import Problem5.Work.Q015Reduction
import Problem5.Work.Q020Spine
import Problem5.Work.Q023Normalization
import Problem5.Work.Q025UniversalDomains
import Problem5.Work.Q103JointFamily
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q109TelescopeViews
open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q015Reduction
open Problem5.Work.Q026Telescope
open Problem5.Work.Q055PushPeel
open Problem5.Work.Q103JointFamily
open Problem5.Work.Q104SeedSubterms
/-- The substitution seen below a telescope prefix. -/
def under (ks : List Kind) (s : Nat → Ty) : Nat → Ty :=
  Q026Telescope.liftN ks.length s
/-- Repeatedly lift a term context through constructor binders. -/
def renameCtx : Nat → List Ty → List Ty
  | 0, g => g
  | n + 1, g => renameCtx n (g.map (Ty.rename Nat.succ))
/-- Goodness is preserved by the context extension produced by a telescope. -/
theorem telescopeGood {d : List Kind} {g : List Ty}
    (ks : List Kind) (good : Q015Reduction.Good d g) :
    Q015Reduction.Good (ks.reverse ++ d) (renameCtx ks.length g) := by
  induction ks generalizing d g with
  | nil => simpa [renameCtx]
  | cons k ks ih =>
      have lifted := Q015Reduction.genGoodFull good k
      have rest := ih (d := k :: d) (g := g.map (Ty.rename Nat.succ)) lifted
      simpa [renameCtx, List.reverse_cons, List.append_assoc] using rest
theorem openLambdaViewAt
    {d : List Kind} {g : List Ty} {body : Term} {v : Ty}
    (ks : List Kind) (a b : Ty)
    (view : Q015Reduction.LambdaView d g body v)
    (eq : Conv (telescope ks (.arr a b)) v) :
    ∃ a' b', Conv a a' ∧ Conv b b' ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        (.lam body) (.arr a' b') := by
  induction ks generalizing d g v with
  | nil =>
      cases view with
      | arrow ka hbody =>
          obtain ⟨ha, hb⟩ := arrInjective eq
          exact ⟨_, _, ha, hb, .lam ka hbody⟩
      | all inner => exact (arrNotAll eq).elim
  | cons k ks ih =>
      cases view with
      | arrow ka hbody => exact (allNotArr eq).elim
      | all inner =>
          obtain ⟨same, bodyEq⟩ := allBinderKind eq
          cases same
          obtain ⟨a', b', ha, hb, opened⟩ := ih inner bodyEq
          refine ⟨a', b', ha, hb, ?_⟩
          simpa [List.reverse_cons, renameCtx, List.append_assoc] using opened
private theorem normalArrowTelescope
    {d : List Kind} {n : Ty}
    (norm : Q020Spine.BetaNormal n) (kind : HasKind d n .star)
    (positive : Q020Spine.arrowSpine n > 0) :
    ∃ ks a b,
      n = telescope ks (.arr a b) ∧
      HasKind (ks.reverse ++ d) a .star ∧
      HasKind (ks.reverse ++ d) b .star := by
  induction norm generalizing d with
  | var => simp [Q020Spine.arrowSpine] at positive
  | abs hbody ih => simp [Q020Spine.arrowSpine] at positive
  | app hfn harg noAbs ihf iha =>
      simp [Q020Spine.arrowSpine] at positive
  | arr ha hb iha ihb =>
      cases kind with
      | arr ka kb => exact ⟨[], _, _, rfl, ka, kb⟩
  | all hbody ih =>
      rename_i body k
      cases kind with
      | all kb =>
          simp only [Q020Spine.arrowSpine] at positive
          obtain ⟨ks, a, b, shape, ka, kb⟩ := ih kb positive
          refine ⟨k :: ks, a, b, ?_, ?_, ?_⟩
          · simpa [telescope, List.reverse_cons, List.append_assoc] using
              congrArg (Ty.all k) shape
          · simpa [List.reverse_cons, List.append_assoc] using ka
          · simpa [List.reverse_cons, List.append_assoc] using kb
theorem oneCallNotZeroSpine
    {d : List Kind} {g : List Ty} {m : Term} {t a : Ty}
    (typed : HasType d g m t)
    (occurrence : Contains i 1 m)
    (loc : g[i]? = some a) :
    ¬Spine false (fun _ => True) a 0 := by
  intro zero
  have bound := Q104SeedSubterms.bound typed occurrence loc zero
  omega
theorem zeroLambdaSpineBound
    {d : List Kind} {g : List Ty} {m : Term} {t : Ty}
    (count : Spine true (fun _ => False) t 0)
    (typed : HasType d g m t) :
    Q020Spine.leadingLambdas m ≤ 0 :=
  Q103JointFamily.lambdaBound count typed
theorem hasKindTelescopeOrZeroSpine
    {d : List Kind} {t : Ty} (kind : HasKind d t .star) :
    (∃ ks a b,
      Conv t (telescope ks (.arr a b)) ∧
      HasKind (ks.reverse ++ d) a .star ∧
      HasKind (ks.reverse ++ d) b .star) ∨
    (∃ n, Q020Spine.BetaNormal n ∧ Conv t n ∧
      Q020Spine.arrowSpine n = 0) := by
  obtain ⟨n, norm, eq⟩ := Q023Normalization.normalizeKind kind
  by_cases positive : Q020Spine.arrowSpine n > 0
  · obtain ⟨ks, a, b, shape, ka, kb⟩ :=
      normalArrowTelescope norm (Q025UniversalDomains.normalKind kind norm eq)
        positive
    left
    refine ⟨ks, a, b, ?_, ka, kb⟩
    have normalized : Conv n (telescope ks (.arr a b)) := by
      rw [shape]
      exact .refl
    exact eq.trans normalized
  · right
    exact ⟨n, norm, eq, Nat.eq_zero_of_not_pos positive⟩
/-- Open a lambda typed at a genuine telescope, without changing its raw term.
The result gives the endpoint types after all constructor binders are exposed. -/
theorem openLambdaTelescope
    {d : List Kind} {g : List Ty} {body : Term}
    (ks : List Kind) (a b : Ty)
    (typed : HasType d g (.lam body) (telescope ks (.arr a b))) :
    ∃ a' b', Conv a a' ∧ Conv b b' ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        (.lam body) (.arr a' b') := by
  obtain ⟨v, eq, view⟩ := Q015Reduction.lambdaView typed
  exact openLambdaViewAt ks a b view eq
theorem openLambdaSubst
    {d : List Kind} {g : List Ty} {body : Term}
    (ks : List Kind) (a b : Ty) (s : Nat → Ty)
    (typed : HasType d g (.lam body)
      ((telescope ks (.arr a b)).subst s)) :
    ∃ a' b',
      Conv (a.subst (under ks s)) a' ∧
      Conv (b.subst (under ks s)) b' ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        (.lam body) (.arr a' b') := by
  have rewritten := typed
  rw [prefixSub] at rewritten
  simpa only [Ty.subst] using
    (openLambdaTelescope ks
      (a := a.subst (under ks s))
      (b := b.subst (under ks s)) rewritten)
end Problem5.Work.Q109TelescopeViews
