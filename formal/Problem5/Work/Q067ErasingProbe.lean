import Problem5.Work.Q065VacuousPadding
import Problem5.Work.Q055PushPeel

namespace Problem5.Work.Q067ErasingProbe
open Omega Q065VacuousPadding Q025UniversalDomains
open Q001Basis (InScope)
abbrev P := Q017CommonArrows.P

/-- Open in b: the literal λz.b. -/
def erase : Term := .lam (.var 1)
def probe (h : Term) : Term := .lam (.app h erase)

/-- A single variable of this type supplies every arrow, including under fresh kind binders. -/
def arrows := Ty.all .star (.all .star (.arr (.var 1) (.var 0)))
theorem arrowsKind : HasKind d arrows .star := .all (.all (.arr (.var rfl) (.var rfl)))

private theorem atArrow (loc : g[i]? = some arrows) (ka : HasKind d a .star) (kb : HasKind d b .star) :
    HasType d g (.var i) (.arr a b) := by
  have op := ((HasType.var loc arrowsKind).inst ka).inst kb
  simpa only [arrows,instantiate,Ty.subst,liftSub,Ty.rename,Q006Confluence.tySR,Q006Confluence.tyIdentity] using op

private theorem arrowSpectrum {m : Term} (ar : ∀ {ds a b}, HasKind ds a .star → HasKind ds b .star →
    HasType ds [decl] m (.arr a b)) (closedDecl : decl.rename Nat.succ = decl)
    (kt : HasKind d t .star) (yes : endsInArrow t = true) : HasType d [decl] m t := by
  induction t generalizing d with
  | arr a b => cases kt with | arr ka kb => exact ar ka kb
  | all k b ih =>
    cases kt with
    | all kb =>
      apply HasType.gen
      simpa only [List.map_cons,List.map_nil,closedDecl] using ih kb yes
  | var | app | abs => cases yes

private theorem eraserAt (ka : HasKind [] y .star) (hn : Q020Spine.BetaNormal n)
    (cv : Conv y n) (yes : endsInArrow n = true) : HasType [] [bottom] erase y := by
  apply HasType.conv _ cv.sym ka
  exact arrowSpectrum (fun ka kb => .lam ka (.inst (.var rfl bottomKind) kb)) rfl (normalKind ka hn cv) yes

private theorem varAt (ka : HasKind [] y .star) (hn : Q020Spine.BetaNormal n)
    (cv : Conv y n) (yes : endsInArrow n = true) : HasType [] [arrows] (.var 0) y :=
  .conv (arrowSpectrum (fun a b => atArrow rfl a b) rfl (normalKind ka hn cv) yes) cv.sym ka

private theorem endOfFailure (ky : HasKind [] y .star) (hn : Q020Spine.BetaNormal n)
    (cv : Conv y n) (no : ¬HasType [] [y] (.var 0) P) : endsInArrow n = true := by
  cases eq : endsInArrow n with
  | true => rfl
  | false =>
    have reach := (universalDomains ky hn cv).mpr eq P (HasKind.all (.arr (.var rfl) (.var rfl)))
    exact False.elim (no ((Q021Matching.literalArrow ky).mp reach))

private theorem appSite (h : HasType d g m t) (shape : m = .app f u) :
    ∃ ds gs a b, HasType ds gs f (.arr a b) ∧ HasType ds gs u a := by
  induction h with
  | var | lam => cases shape
  | app hf hu => cases shape; exact ⟨_,_,_,_,hf,hu⟩
  | gen _ ih | inst _ _ ih | conv _ _ _ ih => exact ih shape

private def seed : Kind → Ty
  | .star => bottom
  | .arr k j => .abs k (seed j)

private theorem seedKind (k : Kind) : HasKind d (seed k) k := by
  induction k generalizing d with | star => exact bottomKind | arr k j _ ih => exact .abs ih

private theorem zeroSpine (no : endsInArrow n = false) : Q020Spine.arrowSpine n = 0 := by
  induction n with | all _ _ ih => exact ih no | arr => cases no | _ => rfl

/-- No restriction on the β-redexes of H; the probe binds one fresh term variable. -/
theorem forcesIffProbe (sc : InScope 0 h) : Forces h P ↔ ¬Omega.Typable (probe h) := by
  constructor
  · intro forces hp
    obtain ⟨_,_,_,_,typed⟩ := Q001Basis.openOfClosed (n := 1) (m := .app h erase) hp
    obtain ⟨ds,_,_,_,hop,arg⟩ := appSite typed rfl
    let s := fun i : Nat => seed ((ds[i]?).getD .star)
    have ks (i : Nat) (k : Kind) (loc : ds[i]? = some k) : HasKind [] (s i) k := by
      simpa [s,loc] using seedKind (d:=[]) k
    have f := Q001Basis.typeSub (Q001Basis.restrictTerm (g' := []) hop sc (by omega)) ks
    have erased := Q001Basis.typeSub arg ks
    have ky := Q012.resultKind erased
    obtain ⟨n,hn,cv⟩ := Q023Normalization.normalizeKind ky
    have yb := forcesGenericIffBottom.mp forces _ _ f
    have all := (bottomTest ky).mp ((Q021Matching.literalArrow ky).mpr yb)
    have no := (universalDomains ky hn cv).mp all
    have bound := Q020Spine.leadingLambdaBound erased hn cv
    rw [zeroSpine no] at bound
    exact Nat.not_succ_le_zero _ bound
  · intro impossible y z hf
    apply Classical.byContradiction
    intro no
    cases Q012.resultKind hf with
    | arr ky _ =>
      obtain ⟨n,hn,cv⟩ := Q023Normalization.normalizeKind ky
      have arg := eraserAt ky hn cv (endOfFailure ky hn cv no)
      have op := Q001Basis.restrictTerm (g' := [bottom]) hf sc (by omega)
      exact impossible ⟨[],[],_,by simp,HasType.lam bottomKind (.app op arg)⟩

private theorem changeVars (h : HasType d g m t)
    (env : ∀ i a, g[i]? = some a → HasType d g' (.var i) a) :
    HasType d g' m t := by
  induction h generalizing g' with
  | var loc k => exact env _ _ loc
  | lam ka _ ih =>
    apply HasType.lam ka
    apply ih
    intro i b loc
    cases i with
    | zero => cases loc; exact .var rfl ka
    | succ i => exact Q039LinearExpansion.weakenRen (env i b loc) Nat.succ (fun _ => rfl)
  | app _ _ f u => exact .app (f env) (u env)
  | gen _ ih =>
    apply HasType.gen
    apply ih
    intro i a loc
    simp only [List.getElem?_map] at loc
    obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp loc
    exact Q015Reduction.typeLiftFull (env i v old) _
  | inst _ k ih => exact .inst (ih env) k
  | conv _ cv k ih => exact .conv (ih env) cv k

private theorem arrowsNotBottom : ¬HasType [] [arrows] (.var 0) bottom := by
  intro hit
  have all := (bottomTest arrowsKind).mp ((Q021Matching.literalArrow arrowsKind).mpr hit)
  have no := (universalDomains arrowsKind (.all (.all (.arr .var .var))) .refl).mp all
  cases no

/-- E itself supplies P. Padding an H:E→z typing gives a common explicit domain that does not. -/
theorem paddedEscape (op : HasType [] [] h (.arr arrows z)) :
    HasType [] [] h (.arr (box (pad arrows)) (box (pad z))) ∧
    ¬HasType [] [box (pad arrows)] (.var 0) P := by
  have s : Q017CommonArrows.Shape .universalInput (pad arrows) :=
    .all (.all (.arrow ⟨_,_,.refl⟩ .refl) .refl) .refl
  have boxed : Q017CommonArrows.Shape .universalInput (box (pad arrows)) := .all s.shift .refl
  exact ⟨padTyping op,boxed.excludesGeneric⟩

private theorem atOne (h : HasType d [y] m z) (v : HasType d [u] (.var 0) y) :
    HasType d [u] m z := by
  apply changeVars h
  intro i t loc
  cases i with
  | zero => cases loc; exact v
  | succ i => simp at loc

/-- A single fixed declaration tests every raw lambda body. No closure hypothesis is needed. -/
theorem forcesLambdaIff (b : Term) :
    Forces (.lam b) P ↔ ¬ ∃ z, HasType [] [arrows] b z := by
  constructor
  · rintro forces ⟨_,typed⟩
    exact arrowsNotBottom (forcesGenericIffBottom.mp forces _ _ (.lam arrowsKind typed))
  · intro no y z f
    apply Classical.byContradiction
    intro miss
    cases Q012.resultKind f with
    | arr ky _ =>
      obtain ⟨n,hn,cv⟩ := Q023Normalization.normalizeKind ky
      have yAt := varAt ky hn cv (endOfFailure ky hn cv miss)
      exact no ⟨z,atOne (Q027NormalTest.lambdaBody f (by simp [Q015Reduction.Good])) yAt⟩

/-- Detect nonvacuous forcing by comparing two fixed contexts, even for unreduced bodies. -/
theorem nonvacuousIff (b : Term) :
    ((∃ y z, HasType [] [] (.lam b) (.arr y z)) ∧ Forces (.lam b) P) ↔
      ((∃ z, HasType [] [bottom] b z) ∧ ¬ ∃ z, HasType [] [arrows] b z) := by
  rw [forcesLambdaIff]
  constructor
  · rintro ⟨⟨y,z,f⟩,no⟩
    cases Q012.resultKind f with
    | arr ky _ =>
      have arg : HasType [] [bottom] (.var 0) y := .inst (.var rfl bottomKind) ky
      exact ⟨⟨z,atOne (Q027NormalTest.lambdaBody f (by simp [Q015Reduction.Good])) arg⟩,no⟩
  · rintro ⟨⟨z,h⟩,no⟩
    exact ⟨⟨bottom,z,.lam bottomKind h⟩,no⟩

section Source
open Positive

private theorem sourceCtx (h : Positive.HasType g m t) (sc : InScope n m)
    (env : ∀ i, i < n → g'[i]? = g[i]?) : Positive.HasType g' m t := by
  induction h generalizing n g' with
  | var loc k => exact .var ((env _ sc).trans loc) k
  | lam k _ ih =>
    apply Positive.HasType.lam k
    apply ih sc
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact env _ (Nat.lt_of_succ_lt_succ hi)
  | app _ _ f u => exact .app (f sc.1 env) (u sc.2 env)
  | fold k _ ih => exact .fold k (ih sc env)
  | unfold _ ih => exact .unfold (ih sc env)

private theorem sourceVar (h : Positive.HasType g m t) (eq : m = .var i)
    (env : g[i]? = g'[j]?) : Positive.HasType g' (.var j) t := by
  induction h with
  | var loc k => cases eq; exact .var (env.symm.trans loc) k
  | lam | app => cases eq
  | fold k _ ih => exact .fold k (ih eq env)
  | unfold _ ih => exact .unfold (ih eq env)

private theorem sourceErase (h : Positive.HasType g m t) (eq : m = Term.identity) :
    ∃ c, Positive.valid c = true ∧ Positive.HasType [c] erase t := by
  induction h with
  | var | app => cases eq
  | lam k body => cases eq; exact ⟨_,k,.lam k (sourceVar body rfl rfl)⟩
  | fold k _ ih => obtain ⟨c,kc,op⟩ := ih eq; exact ⟨c,kc,.fold k op⟩
  | unfold _ ih => obtain ⟨c,kc,op⟩ := ih eq; exact ⟨c,kc,.unfold op⟩

private theorem sourceBody (h : Positive.HasType g m t) (eq : m = .app f Term.identity)
    (sc : InScope 0 f) : ∃ c, Positive.valid c = true ∧ Positive.HasType [c] (.app f erase) t := by
  induction h with
  | var | lam => cases eq
  | app hf hu => cases eq; obtain ⟨c,kc,arg⟩ := sourceErase hu rfl
                 exact ⟨c,kc,.app (sourceCtx hf sc (by omega)) arg⟩
  | fold k _ ih => obtain ⟨c,kc,op⟩ := ih eq; exact ⟨c,kc,.fold k op⟩
  | unfold _ ih => obtain ⟨c,kc,op⟩ := ih eq; exact ⟨c,kc,.unfold op⟩

/-- The probe keeps the exact source result under its new binder, including all folds/unfolds. -/
theorem sourceProbe (sc : InScope 0 h) (typed : Positive.HasType g (.app h Term.identity) t) :
    ∃ c, Positive.HasType [] (probe h) (.arr c t) := by
  obtain ⟨c,kc,body⟩ := sourceBody typed rfl sc
  exact ⟨c,.lam kc body⟩

end Source
/-- Every occurrence of i is the immediate function of an application. Other variables,
    operand terms, nonlinear redexes and terms below nested lambdas are unrestricted. -/
inductive Called : Nat → Term → Prop where
  | other : j ≠ i → Called i (.var j)
  | call : Called i u → Called i (.app (.var i) u)
  | app : Called i f → Called i u → Called i (.app f u)
  | lam : Called (i+1) b → Called i (.lam b)

private theorem replaceCalled (typed : HasType d g m t) (sites : Called i m)
    (atI : g'[i]? = some arrows) (others : ∀ j, j ≠ i → g'[j]? = g[j]?) :
    HasType d g' m t := by
  induction typed generalizing i g' with
  | var loc k => cases sites with | other distinct => exact .var ((others _ distinct).trans loc) k
  | lam k _ ih =>
    cases sites with
    | lam body =>
      apply HasType.lam k
      apply ih body atI
      intro j ne
      cases j with
      | zero => rfl
      | succ j => exact others j (by omega)
  | app hf _ f u =>
    cases sites with
    | app sf su => exact .app (f sf atI others) (u su atI others)
    | call su =>
      cases Q012.resultKind hf with
      | arr ka kb => exact .app (atArrow atI ka kb) (u su atI others)
  | gen _ ih =>
    apply HasType.gen
    apply ih sites (by simp [atI]; rfl)
    intro j ne
    simp [others j ne]
  | inst _ k ih => exact .inst (ih sites atI others) k
  | conv _ cv k ih => exact .conv (ih sites atI others) cv k

/-- Change the input of a lambda at the same result type even when its body reduces. -/
theorem calledInput (f : HasType d [] (.lam b) (.arr y z)) (sites : Called 0 b) :
    HasType d [] (.lam b) (.arr arrows z) := by
  have body := Q027NormalTest.lambdaBody f (by simp [Q015Reduction.Good])
  apply HasType.lam arrowsKind
  apply replaceCalled body sites rfl
  intro j ne
  cases j with | zero => contradiction | succ => rfl

theorem calledPrecludesForcing (f : HasType [] [] (.lam b) (.arr y z)) (sites : Called 0 b) :
    ¬ Forces (.lam b) P :=
  fun forces => arrowsNotBottom (forcesGenericIffBottom.mp forces _ _ (calledInput f sites))

namespace Mixed
/-- H = λd z c.(λf.c d (d (f (f z)))) ((m̄ n̄) K).
    d is handed to c as a value and separately used as a function; f is duplicated. -/
def body (m n : Nat) : Term :=
  let twice := Term.app (.var 0) (.app (.var 0) (.var 2))
  let use := Term.app (.app (.var 1) (.var 3)) (.app (.var 3) twice)
  .lam (.lam (.app (.lam use) (.app (.app (Q010.numeral m) (Q010.numeral n)) Term.kestrel)))

def client (m n : Nat) := Term.lam (body m n)

private theorem pk : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))

private theorem usesBoth {i : Nat} (h : Called i (.var i)) : False := by
  cases h with | other ne => exact ne rfl

theorem outsideCalled (m n : Nat) : ¬ Called 0 (body m n) := by
  intro h
  cases h with
  | lam q => cases q with
    | lam q => cases q with
      | app q _ => cases q with
        | lam q => cases q with
          | app q _ => cases q with | app _ bad => exact usesBoth bad

private theorem sameClient (m n : Nat) (ky : HasKind [] y .star)
    (useY : ∀ {g : List Ty} (i : Nat) {t : Ty},
      g[i]? = some y → HasKind [] t .star → HasType [] g (.var i) (.arr t t)) :
    HasType [] [] (client m n) (.arr y (.arr P (.arr arrows P))) := by
  let val := Term.app (.app (Q010.numeral m) (Q010.numeral n)) Term.kestrel
  let vTy := Ty.all .star (.arr (.var 0) (Q010.arrows (.var 0) (n^m)))
  let args := [arrows,P,y]
  have sc : InScope 0 val := Q001Basis.scopeOfPositive (Q010.positivePairKTyping m n)
  have op := Q001Basis.restrictTerm (g' := args) (Q010.numeralPairKTyping m n) sc (by omega)
  let ctx := vTy :: args
  have f : HasType [] ctx (.var 0) vTy := .var rfl (Q012.resultKind op)
  have one := HasType.app (f.inst pk) (HasType.var (g:=ctx) (i:=2) rfl pk)
  have both := HasType.app (f.inst (Q012.resultKind one)) one
  have returned := HasType.app (useY (g:=ctx) 3 rfl (Q012.resultKind both)) both
  have collect := atArrow (g:=ctx) (i:=1) rfl ky (HasKind.arr (Q012.resultKind returned) pk)
  exact .lam ky (.lam pk (.lam arrowsKind (.app (.lam (Q012.resultKind op)
    (.app (.app collect (.var rfl ky)) returned)) op)))

theorem atArrows (m n : Nat) : HasType [] [] (client m n) (.arr arrows (.arr P (.arr arrows P))) :=
  sameClient m n arrowsKind (fun {_} _ {_} hit kt => atArrow hit kt kt)

theorem acceptsIdentity (m n : Nat) : HasType [] [] (.app (client m n) Term.identity) (.arr P (.arr arrows P)) := by
  have f := sameClient m n pk (fun {_} _ {_} hit kt => HasType.inst (.var hit pk) kt)
  exact .app f (.gen (.lam (.var rfl) (.var rfl (.var rfl))))

theorem notForcing (m n : Nat) : ¬ Forces (client m n) P :=
  fun forces => arrowsNotBottom (forcesGenericIffBottom.mp forces _ _ (atArrows m n))

theorem acceptsPositive (m n : Nat) :
    Positive.HasType [] (.app (client m n) Term.identity)
      (.arr Q012.stream (.arr (.arr (.arr Q012.stream Q012.stream) (.arr Q012.stream Q012.stream)) Q012.stream)) := by
  let r := Q012.stream
  let f := Positive.Ty.arr r r
  let c := Positive.Ty.arr f f
  let args := [c,r,f]
  have sc : InScope 0 _ := Q001Basis.scopeOfPositive (Q010.positivePairKTyping m n)
  have op := sourceCtx (g' := args) (Q010.positivePairKTyping m n) sc (by omega)
  have use : Positive.HasType (f::args) _ r := .app (.app (.var (i:=1) rfl rfl) (.var (i:=3) rfl rfl))
    (.app (.var (i:=3) rfl rfl) (.app (.var (i:=0) rfl rfl) (.app (.var (i:=0) rfl rfl) (.var (i:=2) rfl rfl))))
  exact .app (.lam rfl (.lam rfl (.lam rfl (.app (.lam rfl use) op)))) (.lam rfl (.var rfl rfl))

end Mixed
namespace FixedOutput

/-- (λu.(λk.u)(λg.F(g u))) M. Insert a closed F literally under the two binders. -/
def wrap (f m : Term) : Term :=
  .app (.lam (.app (.lam (.var 1)) (.lam (.app f (.app (.var 0) (.var 1)))))) m

/-- Erase the inner callback first. No reduction of F or M is required. -/
theorem wrapSteps : Q001Basis.Steps (wrap f m) m := by
  apply Q001Basis.Steps.next (Q013.Beta.left (Q013.Beta.lam Q013.Beta.root))
  exact .next (Q013.Beta.root (b:=.var 0)) .refl

theorem wrapTyping (sc : InScope 0 f) (op : HasType d [] f (.arr a b)) (input : HasType d g m t) :
    HasType d g (wrap f m) t := by
  cases Q012.resultKind op with
  | arr ka kb =>
    have kt := Q012.resultKind input
    have inner := Q001Basis.restrictTerm (g':=Ty.arr t a :: t :: g) op sc (by omega)
    have callback := HasType.lam (.arr kt ka)
      (HasType.app inner (.app (.var (i:=0) rfl (.arr kt ka)) (.var (i:=1) rfl kt)))
    exact .app (.lam kt (.app (.lam (Q012.resultKind callback) (.var rfl kt)) callback)) input

def consumer (f : Term) : Term := .lam (wrap f (.var 0))

/-- For any closed callable F in the current kind context the unreduced consumer
    has exactly the identity's arrow typings in the empty term context. -/
theorem arrowIff (sc : InScope 0 f) (op : HasType d [] f (.arr a b)) :
    HasType d [] (consumer f) (.arr y z) ↔ HasType d [] Term.identity (.arr y z) := by
  constructor
  · intro typed
    have red : Q001Basis.Steps (consumer f) Term.identity := Q001Basis.lamSteps wrapSteps
    have keep {m n : Term} (st : Q001Basis.Steps m n) (ht : HasType d [] m (.arr y z)) :
        HasType d [] n (.arr y z) := by
      induction st with
      | refl => exact ht
      | next step _ ih => exact ih (Q015Reduction.subjectReduction ht (by simp [Q015Reduction.Good]) step)
    exact keep red typed
  · intro typed
    cases Q012.resultKind typed with
    | arr ky _ => exact .lam ky (wrapTyping sc op (Q027NormalTest.lambdaBody typed (by simp [Q015Reduction.Good])))

def supplier (m n : Nat) := Term.app (.app (Q010.numeral m) (Q010.numeral n)) Term.kestrel
private theorem supplierScope (m n : Nat) : InScope 0 (supplier m n) :=
  Q001Basis.scopeOfPositive (Q010.positivePairKTyping m n)

private theorem supplierArrow (m n : Nat) : ∃ a b, HasType [] [] (supplier m n) (.arr a b) :=
  ⟨_,_,(Q010.numeralPairKTyping m n).inst bottomKind⟩

/-- Every input at the prescribed result P supplies P; there really is such an input. -/
theorem fixedForces (op : HasType [] [] (consumer (supplier m n)) (.arr y P)) :
    HasType [] [y] (.var 0) P := by
  obtain ⟨_,_,hf⟩ := supplierArrow m n
  cases Q012.resultKind op with
  | arr ky _ => exact (Q021Matching.literalArrow ky).mp ((arrowIff (supplierScope m n) hf).mp op)

theorem hasFixedInput (m n : Nat) : HasType [] [] (consumer (supplier m n)) (.arr P P) := by
  obtain ⟨_,_,hf⟩ := supplierArrow m n
  have k : HasKind [] P .star := .all (.arr (.var rfl) (.var rfl))
  exact (arrowIff (supplierScope m n) hf).mpr (.lam k (.var rfl k))

theorem noGlobalForcing (m n : Nat) : ¬Forces (consumer (supplier m n)) P := by
  obtain ⟨_,_,hf⟩ := supplierArrow m n
  have escaped := (arrowIff (supplierScope m n) hf).mpr
    (HasType.lam arrowsKind (HasType.var (i:=0) rfl arrowsKind))
  exact fun forces => arrowsNotBottom (forcesGenericIffBottom.mp forces _ _ escaped)

theorem sourceAtI (fsc : InScope 0 f) (typed : Positive.HasType [] f (.arr a b)) :
    Positive.HasType [] (.app (consumer f) Term.identity) (.arr (.var 0) (.var 0)) := by
  let t := Positive.Ty.arr (.var 0) (.var 0)
  let callback := Positive.Ty.arr t a
  have kv := Q001Basis.resultValid typed
  have ka := (Bool.and_eq_true_iff.mp kv).1
  have kc : Positive.valid callback = true := by simpa [callback,t,Positive.valid] using ka
  have op := sourceCtx (g':=[callback,t,t]) typed fsc (by omega)
  have funBody := Positive.HasType.lam (a:=callback) kc (Positive.HasType.app op
    (.app (.var (i:=0) rfl kc) (.var (i:=1) rfl rfl)))
  exact .app (.lam (a:=t) rfl (.app (.lam (a:=t) rfl (.app (.lam (Q001Basis.resultValid funBody) (.var rfl rfl)) funBody))
    (.var rfl rfl))) Positive.identityTyping

theorem positiveAtI (m n : Nat) :
    Positive.HasType [] (.app (consumer (supplier m n)) Term.identity) (.arr (.var 0) (.var 0)) :=
  sourceAtI (supplierScope m n) (Q010.positivePairKTyping m n)

/-- The Q055 mixed-cycle subject replaces the supplier without disturbing either result. -/
def twoDirections := Q055PushPeel.supplied (Q055PushPeel.pairedClient 2 2 1 1)

theorem twoDirectionsControl :
    Positive.HasType [] (.app (consumer twoDirections) Term.identity) (.arr (.var 0) (.var 0)) ∧
    (∀ y z, HasType [] [] (consumer twoDirections) (.arr y z) ↔
      HasType [] [] Term.identity (.arr y z)) := by
  have pos := Q055PushPeel.positive (Q055PushPeel.pairedSimple 2 2 1 1)
  have sc : InScope 0 twoDirections := Q001Basis.scopeOfPositive pos
  exact ⟨sourceAtI sc pos,fun _ _ => arrowIff sc (Q055PushPeel.pairedTarget 2 2 1 1 0)⟩

end FixedOutput
/-- If an empty target input set is allowed, restricting the consumer to a nonnormal term
    already gives the full separation problem. K applied to any closed separator suffices. -/
theorem vacuousBoundary : Target.Separation ↔
    ∃ h, InScope 0 h ∧ (∃ reduct, Q013.Beta h reduct) ∧
      Positive.Typable (.app h Term.identity) ∧ Forces h P := by
  constructor
  · intro sep
    obtain ⟨s,sc,⟨_,t,_,pos⟩,bad⟩ := Q001Basis.closedSeparation.mp sep
    let h := Term.app Term.kestrel s
    have ks : InScope 0 Term.kestrel := by change 1 < 2; decide
    have kt := Q001Basis.resultValid pos
    have fixed : Positive.HasType [] s t := sourceCtx pos sc (by omega)
    let domain := Positive.Ty.arr (.var 0) (.var 0)
    have k : Positive.HasType [] Term.kestrel (.arr t (.arr domain t)) :=
      .lam kt (.lam rfl (.var rfl kt))
    refine ⟨h,⟨ks,sc⟩,⟨_,Q013.Beta.root⟩,⟨[],t,by simp,.app (.app k fixed) Positive.identityTyping⟩,?_⟩
    intro y z op
    obtain ⟨_,_,_,_,_,arg⟩ := appSite op (show h = .app Term.kestrel s from rfl)
    exact False.elim (bad ⟨_,[],_,by simp,Q001Basis.restrictTerm arg sc (by omega)⟩)
  · rintro ⟨_,sc,_,pos,forces⟩
    exact separatorOfGeneric pos sc forces

end Problem5.Work.Q067ErasingProbe
