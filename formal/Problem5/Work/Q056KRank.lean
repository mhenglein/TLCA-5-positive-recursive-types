import Problem5.Work.Q050CycleConsumer
import Problem5.Work.Q026Telescope

namespace Problem5.Work.Q056KRank

open Omega Q020Spine Q049KCycle Q050CycleConsumer

/-- On any well-kinded type this is the right-arrow count of its unique normal form. -/
noncomputable def rank (a : Ty) : Nat := by
  classical
  exact if h : ∃ n, BetaNormal n ∧ Conv a n then arrowSpine h.choose else 0

theorem rankNormal (hn : BetaNormal n) (cv : Conv a n) : rank a = arrowSpine n := by
  classical
  have existsNormal : ∃ t, BetaNormal t ∧ Conv a t := ⟨n, hn, cv⟩
  rw [rank, dif_pos existsNormal]
  obtain ⟨w, left, right⟩ := Q006Confluence.convJoin (existsNormal.choose_spec.2.sym.trans cv)
  rw [← normalStarEq existsNormal.choose_spec.1 left, normalStarEq hn right]

theorem rankBound (h : HasType d g m a) : leadingLambdas m ≤ rank a := by
  obtain ⟨n, hn, cv⟩ := Q023Normalization.normalizeKind (Q012.resultKind h)
  rw [rankNormal hn cv]
  exact leadingLambdaBound h hn cv

abbrev bottom := Q025UniversalDomains.bottom
private theorem bottomKind : HasKind d bottom .star := .all (.var rfl)

private theorem attainSpine {e : List Ty} {i : Nat} (n : Ty) (kn : HasKind d n .star) (seed : e[i]? = some bottom) :
    ∃ m, HasType d e m n ∧ leadingLambdas m = arrowSpine n := by
  induction n generalizing d e i with
  | var | app | abs =>
    exact ⟨.var i, (HasType.var seed bottomKind).inst kn, rfl⟩
  | arr a b _ ih =>
    cases kn with
    | arr ka kb =>
      obtain ⟨body, hb, height⟩ := ih kb (show (a :: e)[i+1]? = some bottom from seed)
      exact ⟨.lam body, .lam ka hb, congrArg (· + 1) height⟩
  | all k b ih =>
    cases kn with
    | all kb =>
      have seed' : (e.map (Ty.rename Nat.succ))[i]? = some bottom := by simp [seed]; rfl
      obtain ⟨body, hb, height⟩ := ih kb seed'
      exact ⟨body, .gen hb, height⟩

/-- One polymorphic free variable suffices to attain the upper bound, even if A has no closed inhabitant. -/
theorem rankAttained (ka : HasKind d a .star) :
    ∃ m, HasType d [bottom] m a ∧ leadingLambdas m = rank a := by
  obtain ⟨n, hn, cv⟩ := Q023Normalization.normalizeKind ka
  obtain ⟨m, hm, size⟩ := attainSpine n (Q025UniversalDomains.normalKind ka hn cv)
    (show [bottom][0]? = some bottom from rfl)
  exact ⟨m, .conv hm cv.sym ka, size.trans (rankNormal hn cv).symm⟩

/-- Each edge of the path consumes one unit of the endpoint's finite lambda bound. -/
theorem chainBudget (h : Chain d a n b) (ka : HasKind d a .star) :
    rank a + n ≤ rank b := by
  obtain ⟨m, hm, size⟩ := rankAttained ka
  have valid : Q015Reduction.Good d [bottom] := by
    intro i t hit
    cases i with
    | zero => cases hit; exact bottomKind
    | succ i => simp at hit
  obtain ⟨out, typed, count⟩ := chainRaises h valid hm
  simpa only [count, size] using rankBound typed

theorem arrowRaises (h : HasType d g Term.kestrel (.arr a b)) : rank a < rank b := by
  cases Q012.resultKind h with
  | arr ka _ => exact chainBudget (.step (.empty _) h) ka

def RankFailure (d : List Kind) (y : Ty) :=
  ∃ a b, HasType d [y] (.var 0) (.arr a b) ∧ rank b ≤ rank a

theorem rankRejectsK (bad : RankFailure d y) (hk : HasType d [] Term.kestrel y) : False := by
  obtain ⟨a, b, instanceAt, down⟩ := bad
  have atArrow := Q015Reduction.fullBetaRoot instanceAt hk
    (show Q015Reduction.Good d [] by intro i t hit; simp at hit)
  exact (Nat.not_lt_of_ge down) (arrowRaises atArrow)

theorem cycleHasFailure (cyc : CycleDomain d y) : RankFailure d y := by
  by_cases no : RankFailure d y
  · exact no
  apply False.elim
  have increasing {a b} (h : HasType d [y] (.var 0) (.arr a b)) : rank a < rank b :=
    Nat.lt_of_not_ge (fun le => no ⟨a,b,h,le⟩)
  have path {a b n} (h : Instances d y a n b) : rank a + n ≤ rank b := by
    induction h with
    | empty => exact Nat.le_refl _
    | step _ edge ih => have := increasing edge; omega
  obtain ⟨a,n,pos,walk⟩ := cyc
  have := path walk
  omega

/-- A single non-increasing arrow instance at each accepted input suffices. -/
theorem separatorOfRank
    (hp : Positive.HasType [] h (.arr (.arr stream stream) t))
    (forces : ∀ y z, HasType [] [] h (.arr y z) → RankFailure [] y) :
    Target.Separation := by
  refine ⟨_, ⟨[], t, by simp, .app hp positiveEndomorphism⟩, ?_⟩
  intro ty
  have kClosed : Q001Basis.InScope 0 Term.kestrel := by change 1 < 2; decide
  obtain ⟨y, z, op, k⟩ := (Q001Basis.closedInterface (Q001Basis.scopeOfPositive hp) kClosed).mp ty
  exact rankRejectsK (forces y z op) k

theorem rankConvert (ka : HasKind d a .star) (cv : Conv a b) : rank a = rank b := by
  obtain ⟨n, hn, an⟩ := Q023Normalization.normalizeKind ka
  exact (rankNormal hn an).trans (rankNormal hn (cv.sym.trans an)).symm

theorem rankArrow (ka : HasKind d a .star) (kb : HasKind d b .star) :
    rank (.arr a b) = rank b + 1 := by
  obtain ⟨a', ha, ac⟩ := Q023Normalization.normalizeKind ka
  obtain ⟨b', hb, bc⟩ := Q023Normalization.normalizeKind kb
  rw [rankNormal (.arr ha hb) (.arr ac bc), rankNormal hb bc]
  rfl

namespace Control

abbrev P := Q010.domain
private theorem properP : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
private theorem idAtP : HasType d g Term.identity P := .gen (.lam (.var rfl) (.var rfl (.var rfl)))

/-- This inhabited domain has strictly decreasing arrows at every variable instance. -/
def peel := Ty.all .star (.arr (.arr P (.var 0)) (.var 0))
private theorem peelKind : HasKind d peel .star := .all (.arr (.arr properP (.var rfl)) (.var rfl))

theorem peelInhabitant : HasType d g Q031FixedObserver.observer peel :=
  .gen (.lam (.arr properP (.var rfl)) (.app (.var rfl (.arr properP (.var rfl))) idAtP))

theorem peelDecreases (edge : HasType d [peel] (.var 0) (.arr a b)) : rank a = rank b + 1 := by
  cases Q012.resultKind edge with
  | arr ka kb =>
    have match' := (Q026Telescope.manyArrow d [.star] (.arr P (.var 0)) (.var 0)
      a b peelKind ka kb).mp (.lam peelKind edge)
    obtain ⟨x, kx, dom, cod⟩ := match'
    change Conv (.arr P x) a at dom
    change Conv x b at cod
    rw [←rankConvert (.arr properP kx) dom, ← rankConvert kx cod, rankArrow properP kx]

theorem peelHasFailure : RankFailure d peel := by
  have edge : HasType d [peel] (.var 0) (.arr (.arr P P) P) :=
    .inst (.var rfl peelKind) properP
  exact ⟨_, _, edge, by have := peelDecreases edge; omega⟩

theorem peelNoCycle : ¬ CycleDomain d peel := by
  have decreases {a b n} (h : Instances d peel a n b) : rank b + n = rank a := by
    induction h with
    | empty => rfl
    | step _ edge ih => have := peelDecreases edge; omega
  rintro ⟨_, _, pos, cycle⟩
  have := decreases cycle
  omega

/-- The opposite boundary: all variable instances grow and K still cannot inhabit the domain. -/
abbrev growing := Ty.arr P (.arr P (.arr P (.arr P P)))
private theorem growingKind : HasKind d growing .star := .arr properP (.arr properP (.arr properP (.arr properP properP)))

theorem growingInhabitant : HasType d g (.lam (.lam (.lam (.lam Term.identity)))) growing :=
  .lam properP (.lam properP (.lam properP (.lam properP idAtP)))

theorem growingRejectsK : ¬ HasType d [] Term.kestrel growing := by
  intro h
  have one := Q027NormalTest.lambdaBody h (by simp [Q015Reduction.Good])
  have env : Q015Reduction.Good d [P] := by
    intro i t hit
    cases i with
    | zero => cases hit; exact properP
    | succ => simp at hit
  have two := Q027NormalTest.lambdaBody one env
  have clash := (Q017IdentityTypes.markerArrow (i := 1) (g := [P,P]) rfl properP (.arr properP properP)).mp two
  exact Q006Confluence.allNotArr clash

theorem growingNoFailure : ¬ RankFailure d growing := by
  rintro ⟨a,b,edge,down⟩
  cases Q012.resultKind edge with
  | arr ka kb =>
    have match' := (Q026Telescope.manyArrow d [] P (.arr P (.arr P (.arr P P))) a b
      growingKind ka kb).mp (.lam growingKind edge)
    obtain ⟨dom,cod⟩ := match'
    change Conv P a at dom
    change Conv (.arr P (.arr P (.arr P P))) b at cod
    rw [← rankConvert (properP (d := d)) dom,
      ← rankConvert (.arr (properP (d := d)) (.arr properP (.arr properP properP))) cod] at down
    rw [rankArrow (properP (d := d)) (.arr properP (.arr properP properP)),
      rankArrow (properP (d := d)) (.arr properP properP), rankArrow (properP (d := d)) properP] at down
    omega

end Control
end Problem5.Work.Q056KRank
