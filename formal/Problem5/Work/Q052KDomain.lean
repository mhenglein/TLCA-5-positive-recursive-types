import Problem5.Work.Q015Reduction
import Problem5.Work.Q020Spine
import Problem5.Work.Q024OrderedInstances
import Problem5.Work.Q027NormalTest
import Problem5.Work.IdentitySpectrum
import Problem5.Work.Q049KCycle
import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q052KDomain

open Problem5 Omega
open Q006Confluence Q015Reduction Q020Spine Q024OrderedInstances

/-- Keep the first domain through the universals between the lambdas.
    Once the second arrow is exposed, the retained variable supplies its result. -/
def bodyAccepts (d : List Kind) (a : Ty) : Ty → Prop
  | .all k b => bodyAccepts (k :: d) (a.rename Nat.succ) b
  | .arr _ e => IdentitySpectrum.outputInstances d a e
  | _ => False

def accepts (d : List Kind) : Ty → Prop
  | .all k b => accepts (k :: d) b
  | .arr a b => bodyAccepts d a b
  | _ => False

/-- The ignored term binder changes the retained variable's index alone. -/
private theorem tailNormal (ha : HasKind d a .star) (c : Ty) (hn : BetaNormal n) :
    HasType d [c, a] (.var 1) n ↔ IdentitySpectrum.outputInstances d a n := by
  constructor
  · intro h
    exact (IdentitySpectrum.variableInstances ha hn).mp
      (Q039LinearExpansion.undoRen h (.var 0) Nat.succ rfl (fun _ => rfl))
  · intro ok
    exact Q039LinearExpansion.weakenRen ((IdentitySpectrum.variableInstances ha hn).mpr ok)
      Nat.succ (fun _ => rfl)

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
            exact (tailNormal ha c heN).mp body
          · intro h
            have body : HasType d [c, a] (.var 1) e :=
              (tailNormal ha c heN).mpr h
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

/-- This is the original existential Fω typability judgment on the unchanged application. -/
theorem applicationIff (sc : Q001Basis.InScope 0 f) :
    Omega.Typable (.app f Term.kestrel) ↔ commonK f :=
  (Q001Basis.closedInterface sc (show Q001Basis.InScope 0 Term.kestrel by change 1 < 2; decide)).trans (commonKIff f).symm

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
