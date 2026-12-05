import Problem5.Work.Q015Reduction
import Problem5.Work.Q020Spine
import Problem5.Work.Q024OrderedInstances
import Problem5.Work.Q027NormalTest
import Problem5.Work.IdentitySpectrum
import Problem5.Work.Q049KCycle

namespace Problem5.Work.Q052KDomain

open Problem5 Omega
open Q006Confluence Q015Reduction Q020Spine Q024OrderedInstances

/-! The exact normal-form test for K.  The first helper strips the
    universals in the result of the second lambda.  The second strips those
    in the result of the retained variable.  The first lambda's type is kept
    as constructor data, and no term typing occurs in these predicates. -/

def tailAccepts (d : List Kind) (a c : Ty) : Ty → Prop
  | .all k b => tailAccepts (k :: d) (a.rename Nat.succ) (c.rename Nat.succ) b
  | e => IdentitySpectrum.outputInstances d a e

def bodyAccepts (d : List Kind) (a : Ty) : Ty → Prop
  | .all k b => bodyAccepts (k :: d) (a.rename Nat.succ) b
  | .arr c e => tailAccepts d a c e
  | _ => False

def accepts (d : List Kind) : Ty → Prop
  | .all k b => accepts (k :: d) b
  | .arr a b => bodyAccepts d a b
  | _ => False

/-! Context transport for the retained variable.  These are the two
    directions needed when the second binder is removed. -/

private theorem singletonVar {d : List Kind} {g : List Ty} {i : Nat}
    {a t : Ty} (h : HasType d g m t) (subject : m = .var i)
    (entry : g[i]? = some a) :
    HasType d [a] (.var 0) t := by
  induction h generalizing a with
  | var found k =>
      cases subject
      rw [entry] at found
      cases found
      exact .var rfl k
  | lam | app => cases subject
  | gen _ ih => exact .gen (ih subject (by simp [entry]))
  | inst _ k ih => exact .inst (ih subject entry) k
  | conv _ eq k ih => exact .conv (ih subject entry) eq k

private theorem insertHeadVar {d : List Kind} {g : List Ty} {i : Nat}
    {c t : Ty} (h : HasType d g m t) (subject : m = .var i)
    (hc : HasKind d c .star) :
    HasType d (c :: g) (.var (i + 1)) t := by
  induction h generalizing c i with
  | var found k =>
      cases subject
      exact .var (by simpa using found) k
  | lam | app => cases subject
  | gen _ ih =>
      exact .gen (ih subject (Q001Basis.kindRen hc (fun _ _ e => e)))
  | inst _ k ih => exact .inst (ih subject hc) k
  | conv _ eq k ih => exact .conv (ih subject hc) eq k

private theorem orderedNormalToElim
    (hn : BetaNormal n) (nonAll : ∀ k b, n ≠ .all k b)
    (h : Ordered d u n) : Elim d u n := by
  induction h with
  | elim h => exact h
  | gen _ eq _ =>
      obtain ⟨c, en, _⟩ := normalAllView hn eq.sym
      exact False.elim (nonAll _ _ en)

/-! The identity spectrum is reused only as a constructor relation.  This
    local version exposes the one lemma that is private in IdentitySpectrum. -/

private theorem variableInstancesK (hu : HasKind d u .star)
    (hn : BetaNormal n) :
    HasType d [u] (.var 0) n ↔ IdentitySpectrum.outputInstances d u n := by
  induction hn generalizing d u with
  | var =>
      constructor
      · intro h
        have idh := (Q021Matching.literalArrow hu).mpr h
        have ordered := (literalArrowOrdered hu).mp idh
        exact orderedNormalToElim BetaNormal.var
          (by intro k b bad; cases bad) ordered
      · intro h
        exact (Q021Matching.literalArrow hu).mp
          ((literalArrowOrdered hu).mpr (.elim h))
  | arr ha hb =>
      constructor
      · intro h
        have idh := (Q021Matching.literalArrow hu).mpr h
        have ordered := (literalArrowOrdered hu).mp idh
        exact orderedNormalToElim (BetaNormal.arr ha hb)
          (by intro k b bad; cases bad) ordered
      · intro h
        exact (Q021Matching.literalArrow hu).mp
          ((literalArrowOrdered hu).mpr (.elim h))
  | abs hb =>
      constructor
      · intro h
        have idh := (Q021Matching.literalArrow hu).mpr h
        have ordered := (literalArrowOrdered hu).mp idh
        exact orderedNormalToElim (BetaNormal.abs hb)
          (by intro k b bad; cases bad) ordered
      · intro h
        exact (Q021Matching.literalArrow hu).mp
          ((literalArrowOrdered hu).mpr (.elim h))
  | app hf ha hn =>
      constructor
      · intro h
        have idh := (Q021Matching.literalArrow hu).mpr h
        have ordered := (literalArrowOrdered hu).mp idh
        exact orderedNormalToElim (BetaNormal.app hf ha hn)
          (by intro k b bad; cases bad) ordered
      · intro h
        exact (Q021Matching.literalArrow hu).mp
          ((literalArrowOrdered hu).mpr (.elim h))
  | @all b k hb ih =>
      have ku : HasKind (k :: d) (u.rename Nat.succ) .star :=
        Q001Basis.kindRen hu (fun _ _ e => e)
      constructor
      · intro h
        exact (ih ku).mp (IdentitySpectrum.freshUniversal h)
      · intro h
        exact .gen ((ih ku).mpr h)

private theorem tailNormal (ha : HasKind d a .star) (hc : HasKind d c .star)
    (hn : BetaNormal n) :
    HasType d [c, a] (.var 1) n ↔ tailAccepts d a c n := by
  induction hn generalizing d a c with
  | var =>
      change HasType d [c, a] (.var 1) (.var _) ↔
        IdentitySpectrum.outputInstances d a (.var _)
      constructor
      · intro h
        exact (variableInstancesK ha BetaNormal.var).mp
          (singletonVar h rfl (by simp))
      · intro h
        exact insertHeadVar
          ((variableInstancesK ha BetaNormal.var).mpr h) rfl hc
  | arr haN hbN =>
      change HasType d [c, a] (.var 1) (.arr _ _) ↔
        IdentitySpectrum.outputInstances d a (.arr _ _)
      constructor
      · intro h
        exact (variableInstancesK ha (BetaNormal.arr haN hbN)).mp
          (singletonVar h rfl (by simp))
      · intro h
        exact insertHeadVar
          ((variableInstancesK ha (BetaNormal.arr haN hbN)).mpr h) rfl hc
  | abs hbN =>
      change HasType d [c, a] (.var 1) (.abs _ _) ↔
        IdentitySpectrum.outputInstances d a (.abs _ _)
      constructor
      · intro h
        exact (variableInstancesK ha (BetaNormal.abs hbN)).mp
          (singletonVar h rfl (by simp))
      · intro h
        exact insertHeadVar
          ((variableInstancesK ha (BetaNormal.abs hbN)).mpr h) rfl hc
  | app hfN haN noAbs =>
      change HasType d [c, a] (.var 1) (.app _ _) ↔
        IdentitySpectrum.outputInstances d a (.app _ _)
      constructor
      · intro h
        exact (variableInstancesK ha (BetaNormal.app hfN haN noAbs)).mp
          (singletonVar h rfl (by simp))
      · intro h
        exact insertHeadVar
          ((variableInstancesK ha (BetaNormal.app hfN haN noAbs)).mpr h) rfl hc
  | @all b k hbN ih =>
      have ha' : HasKind (k :: d) (a.rename Nat.succ) .star :=
        Q001Basis.kindRen ha (fun _ _ e => e)
      have hc' : HasKind (k :: d) (c.rename Nat.succ) .star :=
        Q001Basis.kindRen hc (fun _ _ e => e)
      constructor
      · intro h
        exact (ih ha' hc').mp (IdentitySpectrum.freshUniversal h)
      · intro h
        exact .gen ((ih ha' hc').mpr h)

private theorem bodyNormal (ha : HasKind d a .star) (hn : BetaNormal n)
    (hnk : HasKind d n .star) :
    HasType d [a] (.lam (.var 1)) n ↔ bodyAccepts d a n := by
  induction hn generalizing d a with
  | var =>
      constructor
      · intro h
        have bound := leadingLambdaBoundAt h BetaNormal.var
        simp [leadingLambdas, arrowSpine] at bound
      · intro h
        exact False.elim h
  | abs hbN =>
      constructor
      · intro h
        have bound := leadingLambdaBoundAt h (BetaNormal.abs hbN)
        simp [leadingLambdas, arrowSpine] at bound
      · intro h
        exact False.elim h
  | app hfN haN noAbs =>
      constructor
      · intro h
        have bound := leadingLambdaBoundAt h (BetaNormal.app hfN haN noAbs)
        simp [leadingLambdas, arrowSpine] at bound
      · intro h
        exact False.elim h
  | @arr c e hcN heN ihc ihe =>
      cases hnk with
      | arr kc ke =>
          constructor
          · intro h
            have body : HasType d [c, a] (.var 1) e :=
              Q027NormalTest.lambdaBody h (by
                intro i t entry
                cases i with
                | zero =>
                    have equal : a = t := by simpa using entry
                    cases equal
                    exact ha
                | succ i => simp at entry)
            exact (tailNormal ha kc heN).mp body
          · intro h
            have body : HasType d [c, a] (.var 1) e :=
              (tailNormal ha kc heN).mpr h
            exact .lam kc body
  | @all b k hbN ih =>
      cases hnk with
      | all hbK =>
          have ha' : HasKind (k :: d) (a.rename Nat.succ) .star :=
            Q001Basis.kindRen ha (fun _ _ e => e)
          constructor
          · intro h
            exact (ih ha' hbK).mp (IdentitySpectrum.freshUniversal h)
          · intro h
            exact .gen ((ih ha' hbK).mpr h)

/-- Exact constructor-only test for K on a constructor normal form. -/
theorem normalK (hn : BetaNormal n) (hnk : HasKind d n .star) :
    HasType d [] Term.kestrel n ↔ accepts d n := by
  induction hn generalizing d with
  | var =>
      constructor
      · intro h
        have bound := leadingLambdaBoundAt h BetaNormal.var
        simp [Term.kestrel, leadingLambdas, arrowSpine] at bound
      · intro h
        exact False.elim h
  | abs hbN =>
      constructor
      · intro h
        have bound := leadingLambdaBoundAt h (BetaNormal.abs hbN)
        simp [Term.kestrel, leadingLambdas, arrowSpine] at bound
      · intro h
        exact False.elim h
  | app hfN haN noAbs =>
      constructor
      · intro h
        have bound := leadingLambdaBoundAt h (BetaNormal.app hfN haN noAbs)
        simp [Term.kestrel, leadingLambdas, arrowSpine] at bound
      · intro h
        exact False.elim h
  | @arr a b haN hbN iha ihb =>
      cases hnk with
      | arr ka kb =>
          constructor
          · intro h
            have body : HasType d [a] (.lam (.var 1)) b :=
              Q027NormalTest.lambdaBody h (by simp [Q015Reduction.Good])
            exact (bodyNormal ka hbN kb).mp body
          · intro h
            exact .lam ka ((bodyNormal ka hbN kb).mpr h)
  | @all b k hbN ih =>
      cases hnk with
      | all hbK =>
          constructor
          · intro h
            exact (ih hbK).mp (IdentitySpectrum.freshUniversal h)
          · intro h
            exact .gen ((ih hbK).mpr h)

def admissible (d : List Kind) (u : Ty) : Prop :=
  ∃ n, BetaNormal n ∧ Conv u n ∧ accepts d n

theorem spectrum (ku : HasKind d u .star) :
    HasType d [] Term.kestrel u ↔ admissible d u := by
  constructor
  · intro h
    obtain ⟨n, hn, eq⟩ := Q023Normalization.normalizeKind ku
    have kn := Q025UniversalDomains.normalKind ku hn eq
    exact ⟨n, hn, eq, (normalK hn kn).mp (.conv h eq kn)⟩
  · rintro ⟨n, hn, eq, accepted⟩
    have kn := Q025UniversalDomains.normalKind ku hn eq
    exact .conv ((normalK hn kn).mpr accepted) eq.sym ku

/-! Application-level composition.  The operator is left as an arbitrary
    closed term; all information about K is now in `admissible`. -/

def commonK (f : Term) : Prop :=
  ∃ u v, HasType [] [] f (.arr u v) ∧ admissible [] u

theorem commonKIff (f : Term) : commonK f ↔
    ∃ u v, HasType [] [] f (.arr u v) ∧ HasType [] [] Term.kestrel u := by
  constructor
  · rintro ⟨u, v, hf, accepted⟩
    cases Q012.resultKind hf with
    | arr ku _ => exact ⟨u, v, hf, (spectrum ku).mpr accepted⟩
  · rintro ⟨u, v, hf, hk⟩
    exact ⟨u, v, hf, (spectrum (Q012.resultKind hk)).mp hk⟩

theorem noCommonKIff (f : Term) : ¬commonK f ↔
    ¬∃ u v, HasType [] [] f (.arr u v) ∧ HasType [] [] Term.kestrel u := by
  rw [commonKIff]

/-! Small controls used by the coordinator: ordinary K arrows pass, while
    endomorphism arrows are ruled out by the independent cycle theorem. -/

theorem positiveArrow (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasType d [] Term.kestrel (.arr a (.arr b a)) :=
  .lam ha (.lam hb (.var rfl ha))

theorem negativeEndomorphism :
    ¬HasType d [] Term.kestrel (.arr a a) :=
  fun h => Q049KCycle.noEndomorphism h

theorem positiveControl (ha : HasKind d a .star) (hb : HasKind d b .star) :
    admissible d (.arr a (.arr b a)) := by
  apply (spectrum (.arr ha (.arr hb ha))).mp
  exact positiveArrow ha hb

theorem negativeControl (ha : HasKind d a .star) :
    ¬admissible d (.arr a a) := by
  intro accepted
  exact negativeEndomorphism ((spectrum (.arr ha ha)).mpr accepted)

/-! The first projection has an exact two-lambda generation interface. -/

/-- Every arrow typing of K exposes the first lambda domain and a typing of
    the remaining literal lambda. This is independent of constructor rank. -/
theorem arrowView (h : HasType d [] Term.kestrel (.arr a b)) :
    ∃ p q, HasKind d p .star ∧ Conv a p ∧
      HasType d [p] (.lam (.var 1)) q ∧ Conv b q := by
  obtain ⟨v, eq, outer⟩ := lambdaView h
  cases outer with
  | all inner => exact False.elim (arrNotAll eq)
  | arrow kp body =>
      obtain ⟨left, right⟩ := arrInjective eq
      exact ⟨_, _, kp, left, body, right⟩

/-- Conversely, an exposed first lambda and a second-lambda typing reconstruct
    the corresponding K arrow after constructor conversion. -/
theorem arrowIntro (ha : HasKind d a .star) (hbody : HasType d [a]
    (.lam (.var 1)) b) (eq : Conv b c) (hc : HasKind d c .star) :
    HasType d [] Term.kestrel (.arr a c) :=
  .conv (.lam ha hbody) (.arr .refl eq) (.arr ha hc)

/-- The closed K admits its ordinary polymorphic principal scheme. -/
theorem polymorphic :
    HasType [] [] Term.kestrel
      (.all .star (.all .star
        (.arr (.var 1) (.arr (.var 0) (.var 1))))) := by
  exact .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))

theorem positiveCommonControl : commonK Term.identity := by
  let p : Ty := .all .star (.all .star
    (.arr (.var 1) (.arr (.var 0) (.var 1))))
  have kp : HasKind [] p .star := by
    dsimp [p]
    exact .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))
  have hid : HasType [] [] Term.identity (.arr p p) :=
    .lam kp (.var rfl kp)
  have hk : HasType [] [] Term.kestrel p := by
    dsimp [p]
    exact polymorphic
  exact (commonKIff _).mpr ⟨p, p, hid, hk⟩

end Problem5.Work.Q052KDomain
