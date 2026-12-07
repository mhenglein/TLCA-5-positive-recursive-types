import Problem5.Work.Q026Telescope
import Problem5.Work.Q027NormalTest

namespace Problem5.Work.Q017CommonArrows
open Omega Q006Confluence Q024OrderedInstances

/-- The selected alternative holds at every exposed arrow of this declaration. -/
inductive Mode where
  | diagonal | universalInput | universalOutput

def HasUniversal (t : Ty) := ∃ k b, Conv t (.all k b)

def Endpoints : Mode → Ty → Ty → Prop
  | .diagonal, a, b => Conv a b
  | .universalInput, a, _ => HasUniversal a
  | .universalOutput, _, b => HasUniversal b

inductive Shape (tag : Mode) : Ty → Prop where
  | arrow : Endpoints tag a b → Conv (.arr a b) t → Shape tag t
  | all : Shape tag b → Conv (.all k b) t → Shape tag t

theorem Shape.convert (h : Shape tag t) (e : Conv t v) : Shape tag v := by
  cases h with
  | arrow ok cv => exact .arrow ok (cv.trans e)
  | all ok cv => exact .all ok (cv.trans e)

private theorem HasUniversal.sub (h : HasUniversal t) (s : Nat → Ty) : HasUniversal (t.subst s) := by
  obtain ⟨k,b,e⟩ := h
  exact ⟨k,b.subst (liftSub s),Q001Basis.convSub e s⟩

private theorem Shape.sub (h : Shape tag t) (s : Nat → Ty) : Shape tag (t.subst s) := by
  induction h generalizing s with
  | @arrow a b t ok cv =>
    apply Shape.arrow (a:=a.subst s) (b:=b.subst s) _ (Q001Basis.convSub cv s)
    cases tag with
    | diagonal => exact Q001Basis.convSub ok s
    | universalInput | universalOutput => exact HasUniversal.sub ok s
  | all _ cv ih => exact .all (ih (liftSub s)) (Q001Basis.convSub cv s)

theorem Shape.shift (h : Shape tag t) : Shape tag (t.rename Nat.succ) := by
  have eq := tyRS t Ty.var Nat.succ
  rw [tyIdentity] at eq
  exact eq ▸ h.sub (fun i => .var (Nat.succ i))

private theorem Shape.body (h : Shape tag (.all k b)) : Shape tag b := by
  cases h with
  | arrow _ cv => exact False.elim (arrNotAll cv)
  | all ok cv => exact ok.convert (allBinderKind cv).2

private theorem Shape.endpoints (h : Shape tag (.arr a b)) : Endpoints tag a b := by
  cases h with
  | all _ cv => exact False.elim (allNotArr cv)
  | arrow ok cv =>
    obtain ⟨l,r⟩ := arrInjective cv
    cases tag with
    | diagonal => exact l.sym.trans (ok.trans r)
    | universalInput =>
      obtain ⟨k,t,e⟩ := ok
      exact ⟨k,t,l.sym.trans e⟩
    | universalOutput =>
      obtain ⟨k,t,e⟩ := ok
      exact ⟨k,t,r.sym.trans e⟩

private theorem exactArrow (h : HasType d [] Term.identity (.arr a b)) :
    ∃ tag, Endpoints tag a b := by
  cases Q012.resultKind h with
  | arr ka _ =>
    cases (literalArrowOrdered ka).mp h with
    | gen _ cv _ => exact ⟨.universalOutput,_,_,cv.sym⟩
    | elim path =>
      by_cases aq : HasUniversal a
      · exact ⟨.universalInput,aq⟩
      · exact ⟨.diagonal,Q026Telescope.rigidElim path (fun k v e => aq ⟨k,v,e⟩)⟩

theorem identityShape (h : HasType d g m y) (subject : m = Term.identity) :
    ∃ tag, Shape tag y := by
  induction h with
  | var | app => cases subject
  | lam ka hm =>
    cases subject
    have atI := HasType.lam ka hm
    have scope : Q001Basis.InScope 0 Term.identity := by change 0 < 1; decide
    obtain ⟨tag,ok⟩ := exactArrow (Q001Basis.restrictTerm atI scope (fun i hi => by omega))
    exact ⟨tag,.arrow ok .refl⟩
  | gen _ ih =>
    obtain ⟨tag,ok⟩ := ih subject
    exact ⟨tag,.all ok .refl⟩
  | inst _ _ ih =>
    obtain ⟨tag,ok⟩ := ih subject
    exact ⟨tag,ok.body.sub _⟩
  | conv _ cv _ ih =>
    obtain ⟨tag,ok⟩ := ih subject
    exact ⟨tag,ok.convert cv⟩

private theorem variableShape (h : HasType d g v t) (subject : v = .var i)
    (loc : g[i]? = some y) (s : Shape tag y) : Shape tag t := by
  induction h generalizing y with
  | var hit _ => cases subject; rw [loc] at hit; cases hit; exact s
  | app | lam => cases subject
  | gen _ ih => exact .all (ih subject (by simp [loc]) s.shift) .refl
  | inst _ _ ih => exact (ih subject loc s).body.sub _
  | conv _ cv _ ih => exact (ih subject loc s).convert cv

/-- One tag per identity declaration, fixed before choosing any variable arrow instance. -/
theorem trichotomy (h : HasType d g Term.identity y) :
    ∃ tag, ∀ a b, HasType d [y] (.var 0) (.arr a b) → Endpoints tag a b := by
  obtain ⟨tag,s⟩ := identityShape h rfl
  exact ⟨tag,fun _ _ use => (variableShape use rfl rfl s).endpoints⟩

abbrev P := Q010.domain
abbrev bottom := Q025UniversalDomains.bottom

private theorem rigid : ¬HasUniversal (.var i) := by
  rintro ⟨k,t,e⟩
  obtain ⟨_,bad,_⟩ := Q020Spine.normalAllView Q020Spine.BetaNormal.var e
  cases bad

/-- A structural endpoint restriction applies after every variable specialization. -/
theorem Shape.instanceArrow (s : Shape tag y)
    (arrow : HasType d [y] (.var 0) (.arr a b)) : Endpoints tag a b :=
  (variableShape arrow rfl rfl s).endpoints

theorem Shape.excludesGeneric (s : Shape .universalInput y) :
    ¬ HasType d [y] (.var 0) P :=
  fun h => rigid (variableShape h rfl rfl s).body.endpoints

theorem diagonalOfGeneric (owner : HasType d g Term.identity y)
    (generic : HasType d [y] (.var 0) P)
    (arrow : HasType d [y] (.var 0) (.arr a b)) : Conv a b := by
  obtain ⟨tag,s⟩ := identityShape owner rfl
  have test := (variableShape generic rfl rfl s).body.endpoints
  have edge := (variableShape arrow rfl rfl s).endpoints
  cases tag with
  | diagonal => exact edge
  | universalInput | universalOutput => exact False.elim (rigid test)

theorem separateTypings : HasType d g Term.identity P ∧
    HasType d g Term.identity (.arr bottom P) := by
  have p : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
  exact ⟨.gen (.lam (.var rfl) (.var rfl (.var rfl))),
    .lam Q025UniversalDomains.bottomKind (.inst (.var rfl Q025UniversalDomains.bottomKind) p)⟩

theorem noShared (owner : HasType d g Term.identity y)
    (generic : HasType d [y] (.var 0) P) : ¬HasType d [y] (.var 0) (.arr bottom P) := by
  intro other
  have cv := allInjective (diagonalOfGeneric owner generic other)
  obtain ⟨_,_,bad,_,_⟩ := Q020Spine.normalArrView Q020Spine.BetaNormal.var cv
  cases bad

/-- Once the generic identity instance is requested, P itself serves every feasible
    set of arrow demands. The set need not be finite or decidable. -/
theorem commonArrowsIff (demands : Ty → Ty → Prop)
    (proper : ∀ a b, demands a b → HasKind d a .star ∧ HasKind d b .star) :
    (∃ y, HasType d g Term.identity y ∧ HasType d [y] (.var 0) P ∧
      ∀ a b, demands a b → HasType d [y] (.var 0) (.arr a b)) ↔
    ∀ a b, demands a b → Conv a b := by
  constructor
  · rintro ⟨_,owner,generic,allArrows⟩ a b wanted
    exact diagonalOfGeneric owner generic (allArrows a b wanted)
  · intro diagonal
    have kp : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
    have varP : HasType d [P] (.var 0) P := .var rfl kp
    refine ⟨P,separateTypings.1,varP,?_⟩
    intro a b wanted
    obtain ⟨ka,kb⟩ := proper a b wanted
    exact .conv (varP.inst ka) (.arr .refl (diagonal a b wanted)) (.arr ka kb)

namespace Collector
open Q017IdentityTypes (arrowNoUniversal rigidVariable)
private abbrev mismatch := Ty.arr bottom P
private abbrev rest := Ty.arr mismatch P
def signature := Ty.arr P rest
def repeated : Term := .app (.app (.var 1) (.var 0)) (.var 0)
def expanded : Term := .lam (.app (.lam repeated) Term.identity)
def contracted : Term := .lam (.app (.app (.var 0) Term.identity) Term.identity)

private theorem kp : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
private theorem km : HasKind d mismatch .star := .arr Q025UniversalDomains.bottomKind kp
private theorem kr : HasKind d rest .star := .arr km kp
private theorem ks : HasKind d signature .star := .arr kp kr

private theorem fixedArrow (hf : HasType d g (.var i) (.arr c e))
    (hit : g[i]? = some (.arr a b)) (kind : HasKind d (.arr a b) .star) :
    Conv c a ∧ Conv e b := by
  obtain ⟨lst,eq⟩ := (rigidVariable hit kind (Q012.resultKind hf) (arrowNoUniversal a b)).mp hf
  cases lst with
  | nil => exact arrInjective eq
  | cons => exact False.elim (arrNotAll eq)

private theorem firstCall (h : HasType d g m t) (subj : m = .app (.var 1) (.var 0))
    (ctx : g = [y,signature]) (s : Shape tag y) :
    tag = .diagonal ∧ HasType d [rest] (.var 0) t := by
  induction h generalizing y with
  | var | lam => cases subj
  | app hf hu =>
    cases subj; cases ctx
    obtain ⟨domain,cod⟩ := fixedArrow hf rfl ks
    have arg := HasType.conv hu domain kp
    have test := (variableShape arg rfl rfl s).body.endpoints
    constructor
    · cases tag with
      | diagonal => rfl
      | universalInput | universalOutput => exact False.elim (rigid test)
    · exact .conv (.var rfl kr) cod.sym (Q012.resultKind (.app hf hu))
  | gen _ ih =>
    obtain ⟨eq,w⟩ := ih subj (by rw [ctx]; rfl) s.shift
    exact ⟨eq,.gen w⟩
  | inst _ k ih =>
    obtain ⟨eq,w⟩ := ih subj ctx s
    exact ⟨eq,.inst w k⟩
  | conv _ cv k ih =>
    obtain ⟨eq,w⟩ := ih subj ctx s
    exact ⟨eq,.conv w cv k⟩

private theorem rejectCalls (h : HasType d g m t) (subj : m = repeated)
    (ctx : g = [y,signature]) (s : Shape tag y) : False := by
  induction h generalizing y with
  | var | lam => cases subj
  | app hf hu =>
    cases subj; cases ctx
    obtain ⟨rfl,w⟩ := firstCall hf rfl rfl s
    obtain ⟨domain,_⟩ := fixedArrow w rfl kr
    have arg := HasType.conv hu domain km
    have cv := allInjective (variableShape arg rfl rfl s).endpoints
    obtain ⟨_,_,bad,_,_⟩ := Q020Spine.normalArrView Q020Spine.BetaNormal.var cv
    cases bad
  | gen _ ih => exact ih subj (by rw [ctx]; rfl) s.shift
  | inst _ _ ih | conv _ _ _ ih => exact ih subj ctx s

private theorem rejectRedex (h : HasType d g m t)
    (subj : m = .app (.lam repeated) Term.identity) (ctx : g = [signature]) : False := by
  induction h with
  | var | lam => cases subj
  | app hf hu =>
    cases subj; cases ctx
    obtain ⟨_,s⟩ := identityShape hu rfl
    have good (ds : List Kind) : Q015Reduction.Good ds [signature] := by
      intro i a hit
      cases i with
      | zero => cases hit; exact ks
      | succ => simp at hit
    exact rejectCalls (Q027NormalTest.lambdaBody hf (good _)) rfl rfl s
  | gen _ ih => exact ih subj (by rw [ctx]; rfl)
  | inst _ _ ih | conv _ _ _ ih => exact ih subj ctx

/-- The reduction duplicates a closed I. The reduct has this precise type. -/
theorem step : Q013.Beta expanded contracted := .lam .root

theorem afterTyping : HasType d [] contracted (.arr signature P) := by
  exact .lam ks (.app (.app (.var rfl ks) separateTypings.1) separateTypings.2)

/-- At this collector input the original abstraction has no output type. -/
theorem beforeFailure : ¬ HasType d [] expanded (.arr signature t) := by
  intro h
  exact rejectRedex (Q027NormalTest.lambdaBody h (by simp [Q015Reduction.Good])) rfl rfl

/-- Changing the collector signature recovers an ordinary homogeneous use of I. -/
theorem beforeControl : HasType d [] expanded (.arr (.arr P (.arr P P)) P) := by
  have k : HasKind d (.arr P (.arr P P)) .star := .arr kp (.arr kp kp)
  exact .lam k (.app (.lam kp (.app (.app (.var rfl k) (.var rfl kp)) (.var rfl kp))) separateTypings.1)

end Collector
end Problem5.Work.Q017CommonArrows
