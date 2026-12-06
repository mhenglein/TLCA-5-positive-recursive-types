import Problem5.Work.Q026Telescope
import Problem5.Work.Q055PushPeel
import Problem5.Work.Q104SeedSubterms

namespace Problem5.Work.Q109TelescopeViews

open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q015Reduction
open Problem5.Work.Q026Telescope
open Problem5.Work.Q043ConsumerSets
open Problem5.Work.Q055PushPeel
open Problem5.Work.Q103JointFamily
open Problem5.Work.Q104SeedSubterms

/-!
This file records the reusable ``view'' operation needed when a raw lambda is
typed at a constructor telescope.  The operation is deliberately stated for
Omega's full Curry system: it preserves the term context (including captured
variables) and only moves the constructor binders into the kind context.

The first theorem is independent of any particular client.  The two named
corollaries at the end are the interfaces used for K and L/`peel`.
-/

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

/-! `LambdaView` exposes the constructor-generalization prefix of a lambda.
The view itself can contain conversion at every layer.  The next lemma peels
exactly the requested telescope, retaining the endpoint conversions. -/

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

/-! A view determines its own telescope when the original target is not yet
known. -/

theorem openLambdaView
    {d : List Kind} {g : List Ty} {body : Term} {v : Ty}
    (view : Q015Reduction.LambdaView d g body v) :
    ∃ ks a b,
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        (.lam body) (.arr a b) ∧
      Conv (telescope ks (.arr a b)) v := by
  induction view with
  | arrow ka hbody =>
      exact ⟨[], _, _, .lam ka hbody, .refl⟩
  | @all k d g body v inner ih =>
      obtain ⟨ks, a, b, opened, eq⟩ := ih
      refine ⟨k :: ks, a, b, ?_, ?_⟩
      · simpa [List.reverse_cons, renameCtx, List.append_assoc] using opened
      · exact .all eq

private theorem noVarArr {i : Nat} {a b : Ty} :
    ¬Conv (.var i) (.arr a b) := by
  intro eq
  obtain ⟨_, _, bad, _⟩ :=
    Q020Spine.normalArrView Q020Spine.BetaNormal.var eq
  cases bad

private theorem noArrVar {i : Nat} {a b : Ty} :
    ¬Conv (.arr a b) (.var i) := by
  intro eq
  exact noVarArr eq.sym

private theorem noVarAll {i : Nat} {k : Kind} {b : Ty} :
    ¬Conv (.var i) (.all k b) := by
  intro eq
  obtain ⟨_, bad, _⟩ :=
    Q020Spine.normalAllView Q020Spine.BetaNormal.var eq
  cases bad

private theorem noArrAll {a b : Ty} {k : Kind} {c : Ty} :
    ¬Conv (.arr a b) (.all k c) :=
  fun eq => allNotArr eq.sym

/-! Rebuild the typing of the whole lambda from a constructor view. -/

theorem lambdaViewTyping
    {d : List Kind} {g : List Ty} {body : Term} {v : Ty} :
    Q015Reduction.LambdaView d g body v →
      HasType d g (.lam body) v
  | .arrow ka hbody => .lam ka hbody
  | .all inner => .gen (lambdaViewTyping inner)

/-! Proper types are syntax-directed at their outer head.  Once a lambda
admits a proper declaration, its exposed endpoints can be chosen proper in
the reversed telescope context, even if its derivation used conversion. -/

theorem properLambdaShape
    {d : List Kind} {g : List Ty} {m : Term} {t : Ty}
    (proper : Proper d t)
    (typed : HasType d g (.lam m) t) :
    ∃ ks a b,
      Conv t (telescope ks (.arr a b)) ∧
      Proper (ks.reverse ++ d) a ∧
      Proper (ks.reverse ++ d) b ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        (.lam m) (.arr a b) := by
  induction proper generalizing g m with
  | var loc =>
      obtain ⟨v, eq, view⟩ := Q015Reduction.lambdaView typed
      cases view with
      | arrow ka hbody => exact (noVarArr (eq.trans .refl)).elim
      | all inner => exact (noVarAll (eq.trans .refl)).elim
  | arr pa pb =>
      exact ⟨[], _, _, .refl, pa, pb, typed⟩
  | @all d body p ih =>
      obtain ⟨v, eq, view⟩ := Q015Reduction.lambdaView typed
      cases view with
      | arrow ka hbody => exact (allNotArr eq).elim
      | all inner =>
          obtain ⟨same, bodyEq⟩ := allBinderKind eq
          cases same
          have opened : HasType (.star :: d)
              (g.map (Ty.rename Nat.succ)) (.lam m) body := by
            exact (lambdaViewTyping inner).conv
              bodyEq.sym (Q043ConsumerSets.kindOf p)
          obtain ⟨ks, a, b, shape, pa, pb, rest⟩ := ih opened
          refine ⟨.star :: ks, a, b, ?_, ?_, ?_, ?_⟩
          · simpa [telescope, List.reverse_cons, List.append_assoc] using
              Conv.all shape
          · simpa [List.reverse_cons, List.append_assoc] using pa
          · simpa [List.reverse_cons, List.append_assoc] using pb
          · simpa [List.reverse_cons, renameCtx, List.append_assoc] using rest

/-! Named instances for the two operators used by the push/peel client. -/

theorem kestrelProperShape
    {d : List Kind} {g : List Ty} {t : Ty}
    (proper : Proper d t)
    (typed : HasType d g Term.kestrel t) :
    ∃ ks a b,
      Conv t (telescope ks (.arr a b)) ∧
      Proper (ks.reverse ++ d) a ∧
      Proper (ks.reverse ++ d) b ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        Term.kestrel (.arr a b) := by
  simpa only [Term.kestrel] using properLambdaShape proper typed

theorem peelProperShape
    {d : List Kind} {g : List Ty} {t : Ty}
    (proper : Proper d t)
    (typed : HasType d g Q055PushPeel.peel t) :
    ∃ ks a b,
      Conv t (telescope ks (.arr a b)) ∧
      Proper (ks.reverse ++ d) a ∧
      Proper (ks.reverse ++ d) b ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        Q055PushPeel.peel (.arr a b) := by
  simpa only [Q055PushPeel.peel] using properLambdaShape proper typed

/-! A direct, checked form of the “generic variable is called at an arrow”
obligation.  It is useful for ruling out an ambient variable head before the
operator typing is specialized. -/

def GenericArrowCall (d : List Kind) (t : Ty) : Prop :=
  ∃ a b, HasType d [t] (.var 0) (.arr a b)

theorem applicationOperator
    {d : List Kind} {g : List Ty} {m : Term} {z : Ty} {f u : Term}
    (typed : HasType d g m z) (subject : m = .app f u) :
    ∃ d' g' a b, HasType d' g' f (.arr a b) := by
  induction typed generalizing f u with
  | var => cases subject
  | lam => cases subject
  | app hf hu => cases subject; exact ⟨_, _, _, _, hf⟩
  | gen _ ih => exact ih subject
  | inst _ _ ih => exact ih subject
  | conv _ _ _ ih => exact ih subject

theorem ambientVariableCannotCall {d : List Kind} {i : Nat}
    (proper : Proper d (.var i)) :
    ¬GenericArrowCall d (.var i) := by
  rintro ⟨a, b, called⟩
  have targetKind := Q012.resultKind called
  have rigid := Q017IdentityTypes.neutralNoUniversal
    (Q017IdentityTypes.Neutral.var i)
  obtain ⟨ks, shape⟩ :=
    (Q017IdentityTypes.rigidVariable (d := d) (g := [.var i])
      (i := 0) (u := .var i) (t := .arr a b)
      rfl (Q043ConsumerSets.kindOf proper) targetKind rigid).mp called
  cases ks with
  | nil => exact noArrVar shape
  | cons k ks =>
      exact noArrAll (by simpa [Q017IdentityTypes.vacuous] using shape)

/-! Unrestricted Fω shape.  Unlike `properLambdaShape`, this theorem keeps
arbitrary higher-kinded applications and abstractions in the endpoint types.
The normal form either has a genuine universal telescope ending in an arrow,
or has no arrow on its right spine. -/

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

/-! A one-argument occurrence rules out the zero call-spine immediately.  This
is the small bridge from a real captured term occurrence to the normal-form
dichotomy above. -/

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

/-! Ambient constructor substitutions commute with opening the telescope. -/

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

/-! The unrestricted one-argument operator is just a lambda; its operand may
be an arbitrary captured term rather than the immediate `peel` neighbor. -/

theorem unaryApplicationOpen
    {d : List Kind} {g : List Ty} {u : Term}
    (ks : List Kind) (a b : Ty) (s : Nat → Ty)
    (typed : HasType d g (.lam (.app (.var 0) u))
      ((telescope ks (.arr a b)).subst s)) :
    ∃ a' b',
      Conv (a.subst (under ks s)) a' ∧
      Conv (b.subst (under ks s)) b' ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        (.lam (.app (.var 0) u)) (.arr a' b') := by
  exact openLambdaSubst ks a b s typed

/-- K admits the same generic opening operation, including under captures. -/
theorem kestrelOpen
    {d : List Kind} {g : List Ty}
    (ks : List Kind) (a b : Ty) (s : Nat → Ty)
    (typed : HasType d g Term.kestrel
      ((telescope ks (.arr a b)).subst s)) :
    ∃ a' b',
      Conv (a.subst (under ks s)) a' ∧
      Conv (b.subst (under ks s)) b' ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        Term.kestrel (.arr a' b') := by
  simpa only [Term.kestrel] using openLambdaSubst ks a b s typed

/-- L/`peel` has the same opening interface at its actual capture index. -/
theorem peelOpen
    {d : List Kind} {g : List Ty}
    (ks : List Kind) (a b : Ty) (s : Nat → Ty)
    (typed : HasType d g Q055PushPeel.peel
      ((telescope ks (.arr a b)).subst s)) :
    ∃ a' b',
      Conv (a.subst (under ks s)) a' ∧
      Conv (b.subst (under ks s)) b' ∧
      HasType (ks.reverse ++ d) (renameCtx ks.length g)
        Q055PushPeel.peel (.arr a' b') := by
  simpa only [Q055PushPeel.peel] using openLambdaSubst ks a b s typed

end Problem5.Work.Q109TelescopeViews
