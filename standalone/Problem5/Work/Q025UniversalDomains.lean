import Problem5.Work.Q021Matching
import Problem5.Work.Q020Spine

namespace Problem5.Work.Q025UniversalDomains

open Omega Q006Confluence Q020Spine

def bottom : Ty := .all .star (.var 0)

theorem bottomKind : HasKind d bottom .star := .all (.var rfl)

/-- Inspect a constructor normal form, passing through leading universals. -/
def endsInArrow : Ty → Bool
  | .all _ b => endsInArrow b
  | .arr _ _ => true
  | _ => false

private inductive ArrowFamily : Ty → Prop where
  | arrow (a b : Ty) : ArrowFamily (.arr a b)
  | all (k : Kind) : ArrowFamily t → ArrowFamily (.all k t)
  | conv : ArrowFamily t → Conv t u → ArrowFamily u

private theorem familyOfEnd (h : endsInArrow t = true) : ArrowFamily t := by
  induction t with
  | arr => exact .arrow _ _
  | all k _ ih => exact .all k (ih h)
  | var | abs | app => cases h

private theorem familySub (h : ArrowFamily t) (s : Nat → Ty) : ArrowFamily (t.subst s) := by
  induction h generalizing s with
  | arrow => exact .arrow _ _
  | all _ _ ih => exact .all _ (ih _)
  | conv _ eq ih => exact .conv (ih _) (Q001Basis.convSub eq _)

private theorem familyRen (h : ArrowFamily t) (r : Nat → Nat) : ArrowFamily (t.rename r) := by
  have e := tyRS t Ty.var r
  rw [tyIdentity] at e
  rw [e]
  exact familySub h _

private theorem familyBody (h : ArrowFamily t) (e : Conv t (.all k b)) : ArrowFamily b := by
  induction h with
  | arrow => exact False.elim (arrNotAll e)
  | all _ h _ => exact .conv h (allBinderKind e).2
  | conv _ previous ih => exact ih (previous.trans e)

private theorem familyVariable (h : HasType d g m t) (subj : m = .var i)
    (entry : g[i]? = some u) (hu : ArrowFamily u) : ArrowFamily t := by
  induction h generalizing u with
  | var loc _ =>
    cases subj
    rw [entry] at loc
    cases loc
    exact hu
  | lam | app => cases subj
  | gen _ ih => exact .all _ (ih subj (by simp [entry]) (familyRen hu Nat.succ))
  | inst _ _ ih => exact familySub (familyBody (ih subj entry hu) .refl) _
  | conv _ eq _ ih => exact .conv (ih subj entry hu) eq

private theorem familyNotVar (h : ArrowFamily t) (e : Conv t (.var v)) : False := by
  induction h with
  | arrow =>
    obtain ⟨_,_,bad,_⟩ := normalArrView BetaNormal.var e.sym
    cases bad
  | all =>
    obtain ⟨_,bad,_⟩ := normalAllView BetaNormal.var e.sym
    cases bad
  | conv _ prev ih => exact ih (prev.trans e)

private theorem familyNotBottom (h : ArrowFamily bottom) : False :=
  familyNotVar (familyBody h (k := .star) (b := .var 0) .refl) .refl

/-- At kind κ this is the closed constant returning bottom after all its arguments. -/
private def constantBottom : Kind → Ty
  | .star => bottom
  | .arr k l => .abs k (constantBottom l)

private theorem constantKind (k : Kind) : HasKind d (constantBottom k) k := by
  induction k generalizing d with
  | star => exact bottomKind
  | arr k l _ ih => exact .abs ih

private theorem constantSub (k : Kind) (s : Nat → Ty) :
    (constantBottom k).subst s = constantBottom k := by
  induction k generalizing s with
  | star => rfl
  | arr _ _ _ ih => exact congrArg (Ty.abs _) (ih _)

private def seeds : List Kind → Nat → Ty
  | [], n => .var n
  | k :: _, 0 => constantBottom k
  | _ :: d, n + 1 => seeds d n

private theorem seedAt (e : d[i]? = some k) : seeds d i = constantBottom k := by
  induction d generalizing i with
  | nil => simp at e
  | cons j d ih =>
    cases i with
    | zero =>
      have hj : j = k := by simpa using e
      cases hj
      rfl
    | succ n => exact ih e

private theorem openSeeds (b : Ty) (k : Kind) (d : List Kind) :
    instantiate (b.subst (liftSub (seeds d))) (constantBottom k) = b.subst (seeds (k :: d)) := by
  unfold instantiate
  rw [tySS]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ n => simp [liftSub,tySR,tyIdentity,seeds]

private inductive Neutral : Ty → Prop where
  | var : Neutral (.var i)
  | app : Neutral f → Neutral (.app f a)

private theorem neutralOfFunction (hn : BetaNormal f) (hk : HasKind d f (.arr k j))
    (nonAbs : ∀ l b, f ≠ .abs l b) : Neutral f := by
  induction hn generalizing d k j with
  | var => exact .var
  | arr | all => cases hk
  | abs => exact False.elim (nonAbs _ _ rfl)
  | app _ _ nabs ih _ =>
    cases hk with
    | app hf _ => exact .app (ih hf nabs)

private theorem neutralSeed (h : Neutral t) (hk : HasKind d t k) :
    Conv (t.subst (seeds d)) (constantBottom k) := by
  induction h generalizing k with
  | var =>
    cases hk with
    | var loc => rw [Ty.subst,seedAt loc]; exact .refl
  | app _ ih =>
    cases hk with
    | app hf _ =>
      apply Conv.trans (Conv.app (ih hf) .refl)
      apply Conv.trans Conv.beta
      rw [instantiate,constantSub]
      exact .refl

private theorem exposeBottom (hn : BetaNormal n) (hk : HasKind d n .star)
    (shape : endsInArrow n = false) (ht : HasType [] g m (n.subst (seeds d))) :
    HasType [] g m bottom := by
  induction hn generalizing d with
  | var => exact .conv ht (neutralSeed .var hk) bottomKind
  | arr => cases shape
  | abs => cases hk
  | app _ _ nonAbs _ _ =>
    obtain ⟨_,hf⟩ : ∃ k, HasKind d _ (.arr k .star) := by
      cases hk with | app hf _ => exact ⟨_,hf⟩
    exact .conv ht (neutralSeed (.app (neutralOfFunction ‹BetaNormal _› hf nonAbs)) hk) bottomKind
  | @all b k _ ih =>
    cases hk with
    | all hb =>
      have one := HasType.inst ht (constantKind k)
      rw [openSeeds] at one
      exact ih hb shape one

private theorem stepKind (hp : Par a b) (hk : HasKind d a k) : HasKind d b k := by
  induction hp generalizing d k with
  | var => exact hk
  | arr _ _ ihl ihr =>
    cases hk with | arr hl hr => exact .arr (ihl hl) (ihr hr)
  | all _ ih =>
    cases hk with | all h => exact .all (ih h)
  | abs _ ih =>
    cases hk with | abs h => exact .abs (ih h)
  | app _ _ ihf iha =>
    cases hk with | app hf ha => exact .app (ihf hf) (iha ha)
  | beta _ _ ihb iha =>
    cases hk with
    | app hf ha =>
      cases hf with
      | abs hb =>
        apply Q001Basis.kindSub (ihb hb)
        intro i l loc
        cases i with
        | zero =>
          have eq := Option.some.inj loc
          cases eq
          exact iha ha
        | succ i => exact .var loc

private theorem manyKind (hp : Star a b) (hk : HasKind d a k) : HasKind d b k := by
  induction hp with
  | refl => exact hk
  | tail _ h ih => exact stepKind h ih

/-- Conversion to an actual constructor normal form preserves kind, even through raw expansions. -/
theorem normalKind (ku : HasKind d u k) (hn : BetaNormal n) (un : Conv u n) : HasKind d n k := by
  obtain ⟨w,hw,hnw⟩ := convJoin un
  cases normalStarEq hn hnw
  exact manyKind hw ku


private theorem variableBottom (hn : BetaNormal n) (kn : HasKind [] n .star)
    (ku : HasKind [] u .star) (un : Conv u n) :
    HasType [] [u] (.var 0) bottom ↔ endsInArrow n = false := by
  constructor
  · intro typed
    cases h : endsInArrow n with
    | false => rfl
    | true =>
      have hu := ArrowFamily.conv (familyOfEnd h) un.sym
      exact False.elim (familyNotBottom (familyVariable typed rfl rfl hu))
  · intro h
    have varN : HasType [] [u] (.var 0) n := .conv (.var rfl ku) un kn
    apply exposeBottom hn kn h
    simpa [seeds,tyIdentity] using varN

/-- A single closed bottom output tests whether this identity input can produce every proper result. -/
theorem bottomTest (ku : HasKind [] u .star) :
    HasType [] [] Term.identity (.arr u bottom) ↔
      ∀ v, HasKind [] v .star → HasType [] [] Term.identity (.arr u v) := by
  constructor
  · intro hb v kv
    have varB := (Q021Matching.literalArrow ku).mp hb
    exact (Q021Matching.literalArrow ku).mpr (HasType.inst varB kv)
  · intro h
    exact h bottom bottomKind

/-- Complete classification at a closed input with a given proper normal representative. -/
theorem universalDomains (ku : HasKind [] u .star) (hn : BetaNormal n)
    (un : Conv u n) :
    (∀ v, HasKind [] v .star → HasType [] [] Term.identity (.arr u v)) ↔
      endsInArrow n = false :=
  (bottomTest ku).symm.trans ((Q021Matching.literalArrow ku).trans (variableBottom hn (normalKind ku hn un) ku un))

private theorem stepsPreserve (hs : Q001Basis.Steps m n) (ht : HasType d g m u)
    (good : Q015Reduction.Good d g) : HasType d g n u := by
  induction hs with
  | refl => exact ht
  | next h _ ih => exact ih (Q015Reduction.subjectReduction ht good h)

/-- An operand reducing to a lambda rules out the universal-output bypass at its type. -/
theorem lambdaOperandExcludesBottom (hm : HasType [] [] m u) (hs : Q001Basis.Steps m (.lam body)) :
    ¬HasType [] [] Term.identity (.arr u bottom) := by
  intro h
  have lam := stepsPreserve hs hm (by intro i a loc; simp at loc)
  have applied := HasType.app h lam
  have out := Q015Reduction.subjectReduction applied (by intro i a loc; simp at loc)
    (Q013.Beta.root (b := .var 0) (a := .lam body))
  have lim := leadingLambdaBoundAt out (BetaNormal.all BetaNormal.var)
  change leadingLambdas body + 1 ≤ 0 at lim
  omega

/-- The higher-kinded scheme ∀F:*→*.∀X:*.F X permits every closed output. -/
theorem appliedVariableControl : ∀ v, HasKind [] v .star →
    HasType [] [] Term.identity (.arr (.all (.arr .star .star)
      (.all .star (.app (.var 1) (.var 0)))) v) := by
  let n := Ty.all (.arr .star .star) (.all .star (.app (.var 1) (.var 0)))
  have k : HasKind [] n .star := .all (.all (.app (.var rfl) (.var rfl)))
  have bn : BetaNormal n := .all (.all (.app .var .var (by intro _ _ h; cases h)))
  exact (universalDomains k bn .refl).mpr rfl

/-- At the quantified arrow P = ∀X.X→X, the bottom output is impossible. -/
theorem quantifiedArrowControl :
    ¬HasType [] [] Term.identity (.arr Q019FixedType.P bottom) := by
  intro h
  have k : HasKind [] Q019FixedType.P .star := .all (.arr (.var rfl) (.var rfl))
  have hn : BetaNormal Q019FixedType.P := .all (.arr .var .var)
  have bad := (universalDomains k hn .refl).mp ((bottomTest k).mp h)
  cases bad

end Problem5.Work.Q025UniversalDomains
