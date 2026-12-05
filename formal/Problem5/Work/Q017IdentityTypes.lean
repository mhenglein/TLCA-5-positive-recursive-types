import Problem5.Work.Q006Confluence
import Problem5.Work.Q012

namespace Problem5.Work.Q017IdentityTypes

open Omega Q006Confluence

abbrev P := Ty.all .star (.arr (.var 0) (.var 0))

private theorem pKind : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))

private theorem convSub (eq : Conv a b) (s : Nat → Ty) : Conv (a.subst s) (b.subst s) := by
  induction eq generalizing s with
  | refl => exact .refl
  | sym _ ih => exact (ih s).sym
  | trans _ _ ih jh => exact (ih s).trans (jh s)
  | arr _ _ ih jh => exact .arr (ih s) (jh s)
  | app _ _ ih jh => exact .app (ih s) (jh s)
  | all _ ih => exact .all (ih (liftSub s))
  | abs _ ih => exact .abs (ih (liftSub s))
  | beta => rw [instSub]; exact .beta

/-- Any number of leading universals over an arrow with equal endpoints,
    closed under constructor conversion. -/
private inductive Uniform : Ty → Prop where
  | arr (a : Ty) : Uniform (.arr a a)
  | all (k : Kind) : Uniform a → Uniform (.all k a)
  | conv : Uniform a → Conv a b → Uniform b

private theorem uniformSub (h : Uniform t) (s : Nat → Ty) : Uniform (t.subst s) := by
  induction h generalizing s with
  | arr => exact .arr _
  | all _ _ ih => exact .all _ (ih _)
  | conv _ eq ih => exact .conv (ih s) (convSub eq s)

private theorem uniformBody (h : Uniform t) (eq : Conv t (.all k b)) : Uniform b := by
  induction h with
  | arr => exact False.elim (arrNotAll eq)
  | all _ body _ => exact .conv body (allBinderKind eq).2
  | conv _ prev ih => exact ih (prev.trans eq)

private theorem uniformArrow (h : Uniform t) (eq : Conv t (.arr a b)) : Conv a b := by
  induction h with
  | arr =>
    obtain ⟨l,r⟩ := arrInjective eq
    exact l.sym.trans r
  | all => exact False.elim (allNotArr eq)
  | conv _ prev ih => exact ih (prev.trans eq)

private theorem lookupP (h : HasType d g m t) (subject : m = .var i)
    (entry : g[i]? = some P) : Uniform t := by
  induction h with
  | var found _ =>
    cases subject
    rw [entry] at found
    cases found
    exact .all _ (.arr _)
  | lam | app => cases subject
  | gen _ ih =>
    exact .all _ (ih subject (by simp [entry]; rfl))
  | inst _ _ ih => exact uniformSub (uniformBody (ih subject entry) .refl) _
  | conv _ eq _ ih => exact .conv (ih subject entry) eq

theorem markerArrow (entry : g[i]? = some P) (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasType d g (.var i) (.arr a b) ↔ Conv a b := by
  constructor
  · intro h; exact uniformArrow (lookupP h rfl entry) .refl
  · intro eq
    have same : HasType d g (.var i) (.arr a a) := HasType.inst (.var entry pKind) ha
    exact .conv same (.arr .refl eq) (.arr ha hb)

private theorem eraseMarker (h : HasType d g m t) (subj : m = .app (.var i) u)
    (entry : g[i]? = some P) : HasType d g u t := by
  induction h with
  | var | lam => cases subj
  | app hf hu _ _ =>
    cases subj
    have eq := uniformArrow (lookupP hf rfl entry) .refl
    have result := Q012.resultKind hf
    cases result with
    | arr _ kb => exact .conv hu eq kb
  | gen _ ih => exact .gen (ih subj (by simp [entry]; rfl))
  | inst _ hk ih => exact .inst (ih subj entry) hk
  | conv _ eq hk ih => exact .conv (ih subj entry) eq hk

/-- A marker call can be inserted or removed at its exact result type.
    The argument can itself contain the marker. -/
theorem saturatedMarker (entry : g[i]? = some P) :
    HasType d g (.app (.var i) u) t ↔ HasType d g u t := by
  constructor
  · intro h; exact eraseMarker h rfl entry
  · intro h
    have endo : HasType d g (.var i) (.arr t t) := HasType.inst (.var entry pKind) (Q012.resultKind h)
    exact .app endo h

/-- The literal identity can use the type of its term argument. -/
theorem literalControl :
    let bot := Ty.all .star (.var 0)
    let out := Ty.arr P P
    HasType [] [] Term.identity (.arr bot out) ∧
      ¬ HasType [] [P] (.var 0) (.arr bot out) := by
  intro bot out
  have kb : HasKind [] bot .star := .all (.var rfl)
  have ko : HasKind [] out .star := .arr pKind pKind
  refine ⟨.lam kb (HasType.inst (.var rfl kb) ko), ?_⟩
  intro h
  exact allNotArr ((markerArrow (i := 0) (g := [P]) rfl kb ko).mp h)

/-- U cannot expose a leading universal by constructor conversion. -/
def NoUniversal (u : Ty) := ∀ k b, ¬Conv u (.all k b)

private theorem cancelLift (a b : Ty) : instantiate (a.rename Nat.succ) b = a := by
  rw [instantiate, tySR]
  exact tyIdentity a

private theorem noUniversalLift (h : NoUniversal t) : NoUniversal (t.rename Nat.succ) := by
  intro k b eq
  have reduced := convSub eq (fun | 0 => Ty.var 0 | n+1 => .var n)
  change Conv (instantiate (t.rename Nat.succ) (.var 0)) _ at reduced
  rw [cancelLift] at reduced
  exact h _ _ reduced

/-- Prefix fresh quantifiers, shifting the original type under each binder. -/
def vacuous : List Kind → Ty → Ty
  | [], t => t
  | k :: ks, t => .all k (vacuous ks (t.rename Nat.succ))

private theorem vacuousSub (ks : List Kind) (t : Ty) (s : Nat → Ty) :
    (vacuous ks t).subst s = vacuous ks (t.subst s) := by
  induction ks generalizing t s with
  | nil => rfl
  | cons k ks ih =>
    simp only [vacuous, Ty.subst, ih, tySR, tyRS]
    rfl

private theorem rigidLookup (h : HasType d g m t) (subject : m = .var i)
    (entry : g[i]? = some u) (rigid : NoUniversal u) :
    ∃ ks, Conv t (vacuous ks u) := by
  induction h generalizing u with
  | var found _ =>
    cases subject; rw [entry] at found; cases found
    exact ⟨[], .refl⟩
  | lam | app => cases subject
  | @gen k _ _ _ _ _ ih =>
    obtain ⟨ks, eq⟩ := ih subject (by simp [entry]) (noUniversalLift rigid)
    exact ⟨k::ks, .all eq⟩
  | @inst _ _ _ k body arg _ _ ih =>
    obtain ⟨ks, eq⟩ := ih subject entry rigid
    cases ks with
    | nil => exact False.elim (rigid _ _ eq.sym)
    | cons l ks =>
      obtain ⟨rfl, bodyEq⟩ := allBinderKind eq
      have result := convSub bodyEq (fun | 0 => arg | n+1 => Ty.var n)
      change Conv (instantiate body arg) (instantiate (vacuous ks (u.rename Nat.succ)) arg) at result
      refine ⟨ks, ?_⟩
      simpa only [instantiate, vacuousSub, tySR, tyIdentity] using result
  | conv _ eq _ ih =>
    obtain ⟨ks, prior⟩ := ih subject entry rigid
    exact ⟨ks, eq.sym.trans prior⟩

private theorem kindRen (h : HasKind d t k) (r : Nat → Nat)
    (keep : ∀ i j, d[i]? = some j → e[r i]? = some j) : HasKind e (t.rename r) k := by
  induction h generalizing e r with
  | var eq => exact .var (keep _ _ eq)
  | arr _ _ ih jh => exact .arr (ih r keep) (jh r keep)
  | app _ _ ih jh => exact .app (ih r keep) (jh r keep)
  | all _ ih | abs _ ih =>
    first | apply HasKind.all | apply HasKind.abs
    apply ih; intro i _ eq
    cases i with
    | zero => exact eq
    | succ n => exact keep n _ eq

private theorem genVacuous (ks : List Kind) (entry : g[i]? = some u) (hu : HasKind d u .star) :
    HasType d g (.var i) (vacuous ks u) := by
  induction ks generalizing d g u with
  | nil => exact .var entry hu
  | cons k ks ih =>
    exact .gen (ih (by simp [entry]) (kindRen hu Nat.succ (fun _ _ h => h)))

theorem rigidVariable (entry : g[i]? = some u) (hu : HasKind d u .star) (ht : HasKind d t .star)
    (rigid : NoUniversal u) : HasType d g (.var i) t ↔ ∃ ks, Conv t (vacuous ks u) := by
  constructor
  · intro h; exact rigidLookup h rfl entry rigid
  · rintro ⟨ks, eq⟩; exact .conv (genVacuous ks entry hu) eq.sym ht

/-- A constructor variable with any number of arguments. Its arguments may
    themselves contain redexes. -/
inductive Neutral : Ty → Prop where
  | var (i : Nat) : Neutral (.var i)
  | app : Neutral f → Neutral (.app f t)

private theorem parNeutral (h : Neutral t) (p : Par t u) : Neutral u := by
  induction h generalizing u with
  | var => cases p; exact .var _
  | app hn ih =>
    cases p with
    | app hf _ => exact .app (ih hf)
    | beta => cases hn

private theorem starNeutral (p : Star t u) (h : Neutral t) : Neutral u := by
  induction p with
  | refl => exact h
  | tail _ step ih => exact parNeutral ih step

theorem neutralNoUniversal (h : Neutral t) : NoUniversal t := by
  intro k b eq
  obtain ⟨_, l, r⟩ := convJoin eq
  obtain ⟨_, rfl, _⟩ := starAllInv r
  cases starNeutral l h

theorem arrowNoUniversal (a b : Ty) : NoUniversal (.arr a b) :=
  fun _ _ => arrNotAll

end Problem5.Work.Q017IdentityTypes
