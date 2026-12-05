import Problem5.Work.Q025UniversalDomains
import Problem5.Work.Q024OrderedInstances
import Problem5.Work.SeparationCriteria
import Problem5.Work.Q023Normalization
import Problem5.Work.Q014Translation
import Problem5.Work.Q005Stream

namespace Problem5.Work.IdentitySpectrum
open Omega Q006Confluence Q020Spine Q024OrderedInstances

/-- Open a universal typing with a fresh constructor variable, including in open term contexts. -/
theorem freshUniversal (h : HasType d g m (.all k b)) :
    HasType (k :: d) (g.map (Ty.rename Nat.succ)) m b := by
  let shift := fun i => Ty.var (Nat.succ i)
  have e : ∀ t : Ty, t.subst shift = t.rename Nat.succ := by
    intro t
    have eq := tyRS t Ty.var Nat.succ
    rw [tyIdentity] at eq
    exact eq.symm
  have lifted := Q001Basis.typeSub (s := shift) (d' := k :: d) h (by
    intro i l loc
    exact .var (by simpa [shift] using loc))
  have mapEq : g.map (Ty.subst shift) = g.map (Ty.rename Nat.succ) :=
    congrArg (fun f => g.map f) (funext e)
  rw [mapEq,e] at lifted
  have res := HasType.inst lifted (a := .var 0) (HasKind.var (i := 0) rfl)
  have opened : instantiate (b.rename (upRen Nat.succ)) (.var 0) = b := by
    unfold instantiate
    rw [tySR]
    apply Eq.trans _ (tyIdentity b)
    congr 1
    funext i
    cases i <;> rfl
  simpa only [Ty.rename,opened] using res

/-- Peel the output universals into fresh variables. Only specialization of the
    one given input type is allowed at the resulting non-universal output. -/
def outputInstances (d : List Kind) (u : Ty) : Ty → Prop
  | .all k b => outputInstances (k :: d) (u.rename Nat.succ) b
  | v => Elim d u v

/-- Constructor-only description of the literal identity's types in normal form. -/
def accepts (d : List Kind) : Ty → Prop
  | .all k b => accepts (k :: d) b
  | .arr u v => outputInstances d u v
  | _ => False

private theorem onlyElimAtHead (hu : HasKind d u .star) (hn : BetaNormal n)
    (nonAll : ∀ k b, n ≠ .all k b) : HasType d [u] (.var 0) n ↔ Elim d u n := by
  constructor
  · intro h
    have ord := (literalArrowOrdered hu).mp (HasType.lam hu h)
    cases ord with
    | elim h => exact h
    | gen _ eq _ =>
      obtain ⟨_,wrong,_⟩ := normalAllView hn eq.sym
      exact False.elim (nonAll _ _ wrong)
  · intro h
    exact (Q021Matching.literalArrow hu).mp ((literalArrowOrdered hu).mpr (.elim h))

private theorem variableInstances (hu : HasKind d u .star) (hn : BetaNormal n) :
    HasType d [u] (.var 0) n ↔ outputInstances d u n := by
  induction hn generalizing d u with
  | var | arr | abs | app =>
    exact onlyElimAtHead hu (by constructor <;> assumption) (by intro k b bad; cases bad)
  | @all b k hb ih =>
    have ku : HasKind (k :: d) (u.rename Nat.succ) .star :=
      Q001Basis.kindRen hu (fun _ _ loc => loc)
    constructor
    · intro h
      exact (ih ku).mp (freshUniversal h)
    · intro h
      exact .gen ((ih ku).mpr h)

private theorem zeroSpine (hn : BetaNormal n) (zero : arrowSpine n = 0) :
    ¬HasType d [] Term.identity n := by
  intro h
  have lim := leadingLambdaBoundAt h hn
  rw [zero] at lim
  exact Nat.not_succ_le_zero _ lim

/-- For every proper constructor normal form, decide the outer shape and
    leave only constructor-specialization witnesses, at full kind order. -/
theorem normalIdentity (hn : BetaNormal n) (kn : HasKind d n .star) :
    HasType d [] Term.identity n ↔ accepts d n := by
  induction hn generalizing d with
  | var | abs | app =>
    exact ⟨zeroSpine (by constructor <;> assumption) rfl, False.elim⟩
  | arr ha hb _ _ =>
    cases kn with
    | arr ka _ => exact (Q021Matching.literalArrow ka).trans (variableInstances ka hb)
  | all hb ih =>
    cases kn with
    | all kb => exact ⟨fun h => (ih kb).mp (freshUniversal h), fun h => .gen ((ih kb).mpr h)⟩

/-- Accept a type via a convertible normal representative and constructor-only witnesses. -/
def admissible (d : List Kind) (u : Ty) : Prop :=
  ∃ n, BetaNormal n ∧ Conv u n ∧ accepts d n

theorem identitySpectrum (ku : HasKind d u .star) :
    HasType d [] Term.identity u ↔ admissible d u := by
  constructor
  · intro h
    obtain ⟨n,hn,eq⟩ := Q023Normalization.normalizeKind ku
    have kn := Q025UniversalDomains.normalKind ku hn eq
    exact ⟨n,hn,eq,(normalIdentity hn kn).mp (.conv h eq kn)⟩
  · rintro ⟨n,hn,eq,accepted⟩
    have kn := Q025UniversalDomains.normalKind ku hn eq
    exact .conv ((normalIdentity hn kn).mpr accepted) eq.sym ku

/-- A common domain in which only the operator requires a term typing. -/
def common (f : Term) :=
  ∃ u v, HasType [] [] f (.arr u v) ∧ admissible [] u

theorem commonIff (f : Term) : common f ↔
    ∃ u v, HasType [] [] f (.arr u v) ∧ HasType [] [] Term.identity u := by
  constructor
  · rintro ⟨u,v,h,accepted⟩
    cases Q012.resultKind h with
    | arr ku _ => exact ⟨u,v,h,(identitySpectrum ku).mpr accepted⟩
  · rintro ⟨u,v,h,typed⟩
    exact ⟨u,v,h,(identitySpectrum (Q012.resultKind typed)).mp typed⟩

/-- The exact same-term separation question with the identity's typing replaced
    by tests on constructors alone. -/
theorem separation : Target.Separation ↔
    ∃ h a n, ∃ (o : Q016Identity.Slot) (z : Positive.Ty),
      Q016Identity.Ordinary [] h a ∧
      Positive.HasType [] (Q016Identity.feed n h) (.arr o.signature z) ∧
      Omega.Typable (Q016Identity.feed n h) ∧ ¬common (Q016Identity.feed n h) := by
  rw [SeparationCriteria.finalIdentityDomains]
  constructor <;> rintro ⟨h,a,n,o,z,st,src,tgt,no⟩
  · exact ⟨h,a,n,o,z,st,src,tgt,fun yes => no ((commonIff _).mp yes)⟩
  · exact ⟨h,a,n,o,z,st,src,tgt,fun yes => no ((commonIff _).mpr yes)⟩

theorem mixedStreamAcceptsIdentity : common Q005Stream.candidate :=
  (commonIff _).mpr ⟨_,_,Q005Stream.candidateAtIdentity,Omega.polymorphicIdentity⟩

private theorem rigidElim (h : Elim d u v) (rigid : Q017IdentityTypes.NoUniversal u) :
    Conv u v := by
  induction h with
  | base => exact .refl
  | conv _ eq _ ih => exact ih.trans eq
  | inst _ _ ih => exact False.elim (rigid _ _ ih)

/-- The literal identity is excluded from the indexed selector interface at
    every index. The actual selectors K and J inhabit their respective indices. -/
theorem identityRejectsStreamSelector (b : Ty) :
    ¬HasType d [] Term.identity (Q014Translation.selectorTy b) := by
  intro h
  have h3 := freshUniversal (freshUniversal (freshUniversal h))
  have hu : HasKind (.star :: .star :: (.arr .star .star) :: d)
      (.app (.var 2) (.var 1)) .star := .app (.var rfl) (.var rfl)
  have hn : BetaNormal (.app (.var 2) (.var 1)) := .app .var .var (by intro k t bad; cases bad)
  have rigid : Q017IdentityTypes.NoUniversal (.app (.var 2) (.var 1)) := by
    intro k t eq
    obtain ⟨_,bad,_⟩ := normalAllView hn eq
    cases bad
  have e := (literalArrowElim hu).mp h3
  obtain ⟨_,_,bad,_⟩ := normalArrView hn (rigidElim e rigid)
  cases bad

/-- The actual one-cycle route's selector client accepts I at another input.
    Both proof trees type the literal application before any term reduction. -/
theorem selectorClientBypass :
    (∃ t, Positive.HasType [] (.app Q014Translation.client Term.identity) t) ∧
      common Q014Translation.client ∧
      (∃ v, HasType [] [] (.app Q014Translation.client Term.identity) v) := by
  let p := Q019FixedType.P
  let q := Ty.arr p p
  let w := Ty.arr q q
  have kp : HasKind [] p .star := .all (.arr (.var rfl) (.var rfl))
  have kq : HasKind [] q .star := .arr kp kp
  have kw : HasKind [] w .star := .arr kq kq
  have ft : HasType [] [] Q014Translation.client (.arr p (.arr q (.arr p p))) := by
    apply HasType.lam kp
    apply HasType.lam kq
    apply HasType.lam kp
    have c : HasType [] [p,q,p] (.var 2) (.arr w w) := HasType.inst (.var rfl kp) kw
    exact .app (.app (.app c (.lam kq (.var rfl kq))) (.var rfl kq)) (.var rfl kp)
  let a := Positive.Ty.var 0
  let b := Positive.Ty.arr a a
  let s := Positive.Ty.arr b b
  have fs : Positive.HasType [] Q014Translation.client (.arr (.arr s s) (.arr b (.arr a a))) := by
    apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    exact .app (.app (.app (.var rfl rfl) (.lam (a := b) rfl (.var rfl rfl)))
      (.var rfl rfl)) (.var rfl rfl)
  exact ⟨⟨_,.app fs (.lam rfl (.var rfl rfl))⟩,(commonIff _).mpr ⟨_,_,ft,Omega.polymorphicIdentity⟩,
    ⟨_,.app ft Omega.polymorphicIdentity⟩⟩


open Q014Translation (prefixTy branches branchingClient)

private theorem branchAtP (m : Nat) (ka : HasKind d a .star) (kb : HasKind d b .star)
    (atArg : g[k]? = some a) (atSeed : g[k+1]? = some (prefixTy a m b))
    (atC : g[k+2]? = some Q019FixedType.P) : HasType d g (branches m k).term b := by
  induction m generalizing k b g with
  | zero => exact .var atSeed kb
  | succ m ih =>
    let tail := Ty.arr a b
    have kt : HasKind d tail .star := .arr ka kb
    have pk : HasKind d Q019FixedType.P .star := .all (.arr (.var rfl) (.var rfl))
    have seed : g[k+1]? = some (prefixTy a m tail) :=
      atSeed.trans (congrArg some (Q014Translation.prefixAdd a m 1 b))
    have right : HasType d g (branches m k).term tail := ih kt atArg seed atC
    have left : HasType d g (.lam (branches m (k+1)).term) (.arr tail tail) :=
      .lam kt (ih (k := k+1) (g := tail :: g) kt atArg seed atC)
    have c : HasType d g (.var (k+2)) (.arr (.arr tail tail) (.arr tail tail)) :=
      HasType.inst (.var atC pk) (.arr kt kt)
    exact .app (.app (.app c left) right) (.var atArg ka)

/-- The same P input accepts I at every nesting depth in the one-body branching family. -/
theorem allBranchingOperators (m : Nat) (ka : HasKind d a .star) (kb : HasKind d b .star) :
    HasType d [] (branchingClient m)
      (.arr Q019FixedType.P (.arr (prefixTy a m b) (.arr a b))) :=
  .lam (.all (.arr (.var rfl) (.var rfl))) (.lam (Q014Translation.prefixKind ka kb m)
    (.lam ka (branchAtP m ka kb (g := [a,prefixTy a m b,Q019FixedType.P]) (k := 0) rfl rfl rfl)))

theorem allBranchingAtIdentity (m : Nat) (ka : HasKind [] a .star) (kb : HasKind [] b .star) :
    HasType [] [] (.app (branchingClient m) Term.identity) (.arr (prefixTy a m b) (.arr a b)) :=
  .app (allBranchingOperators m ka kb) Omega.polymorphicIdentity


end Problem5.Work.IdentitySpectrum
