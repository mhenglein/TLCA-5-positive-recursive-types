import Problem5.Work.IdentitySpectrum

namespace Problem5.Work.Q022Callbacks
open Omega Q020Spine Q023Normalization Q017IdentityTypes

/-- Constructor nodes, ignoring binder kinds and variable index magnitudes. -/
def nodes : Ty → Nat
  | .var _ => 1
  | .arr a b | .app a b => nodes a + nodes b + 1
  | .all _ b | .abs _ b => nodes b + 1

private theorem nodesRename (t : Ty) (r : Nat → Nat) : nodes (t.rename r) = nodes t := by
  induction t generalizing r <;> simp_all [Ty.rename, nodes]

private theorem vacuousNormal (ks : List Kind) (hn : BetaNormal t) :
    BetaNormal (vacuous ks t) := by
  induction ks generalizing t with
  | nil => exact hn
  | cons k ks ih => exact .all (ih (normalRename hn _))

private theorem vacuousNodes (ks : List Kind) (t : Ty) :
    nodes (vacuous ks t) = nodes t + ks.length := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => simp [vacuous,nodes,ih,nodesRename]; omega

/-- A rigid normal input of I can only gain nodes on reaching a normal output. -/
theorem rigidNormalSize (hu : BetaNormal u) (hv : BetaNormal v) (rigid : NoUniversal u)
    (typed : HasType d [] Term.identity (.arr u v)) : nodes u ≤ nodes v := by
  have hk := Q012.resultKind typed
  cases hk with | arr ku kv =>
    obtain ⟨ks,e⟩ := (SeparationCriteria.identityAtRigidDomain ku kv rigid).mp typed
    obtain ⟨_,l,r⟩ := Q006Confluence.convJoin e
    have eq := (normalStarEq hv l).symm.trans (normalStarEq (vacuousNormal ks hu) r)
    rw [eq,vacuousNodes]
    omega

/-- A shared answer in these two positions excludes the literal identity for all A,Q. -/
theorem noAnswerContraction : ¬HasType d [] Term.identity (.arr (.arr a q) q) := by
  intro h
  have hk := Q012.resultKind h
  cases hk with
  | arr kdom kq =>
    cases kdom with
    | arr ka _ =>
      obtain ⟨a',ha,ea⟩ := normalizeKind ka
      obtain ⟨q',hq,eq⟩ := normalizeKind kq
      have ka' := Q025UniversalDomains.normalKind ka ha ea
      have kq' := Q025UniversalDomains.normalKind kq hq eq
      have normalized := HasType.conv h (.arr (.arr ea eq) eq) (.arr (.arr ka' kq') kq')
      have bound := rigidNormalSize (.arr ha hq) hq (arrowNoUniversal _ _) normalized
      simp only [nodes] at bound
      omega



/-- A different forbidden instance may be extracted from each proposed domain.
    The variable can use all the Curry structural rules to reach that instance. -/
def ForcesContraction (f : Term) : Prop :=
  ∀ {u v}, HasType [] [] f (.arr u v) →
    ∃ a q, HasType [] [u] (.var 0) (.arr (.arr a q) q)

theorem excludesApplication (closed : Q001Basis.InScope 0 f) (forced : ForcesContraction f) :
    ¬Omega.Typable (.app f Term.identity) := by
  intro typed
  obtain ⟨_,_,hf,hi⟩ := (Q001Basis.closedInterface closed (by change 0 < 1; decide)).mp typed
  obtain ⟨a,q,hx⟩ := forced hf
  have both := HasType.app (HasType.lam (Q012.resultKind hi) hx) hi
  exact noAnswerContraction (Q015Reduction.subjectReduction both (by intro i t e; simp at e)
    (Q013.Beta.root (b := .var 0) (a := Term.identity)))

/-- Each observation uses the fresh y on one side of a cut with an earlier value.
    The join is literal function composition of the two answers. -/
inductive Observation (n : Nat) where
  | call (i : Fin n)
  | supply (i : Fin n)
  | join (left right : Observation n)

def compose : Term := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))

def Observation.term : Observation n → Term
  | .call i => .app (.var 0) (.var (i.val+1))
  | .supply i => .app (.var (i.val+1)) (.var 0)
  | .join l r => .app (.app compose l.term) r.term

/-- let b = supplier, c = λt.left(t,b) in λy.c (λz.right(z,y)). -/
def captureTerm (supplier : Term) (left right : Observation 1) : Term :=
  .app (.lam (.app (.lam (.lam (.app (.var 1) (.lam right.term)))) (.lam left.term))) supplier

inductive Callback : Nat → Type where
  | seed : Callback n
  | capture (left right : Observation 1) : Callback n
  | ref (i : Fin n) : Callback n
  | observe (b : Observation n) : Callback n
  | share (v : Callback n) (body : Callback (n+1)) : Callback n

def Callback.term : Callback n → Term
  | .seed => .lam Term.identity
  | .capture l r => captureTerm (.lam Term.identity) l r
  | .ref i => .var i.val
  | .observe b => .lam b.term
  | .share v b => .app (.lam b.term) v.term

def Observation.bound (ranks : Fin n → Nat) : Observation n → Nat
  | .call i | .supply i => ranks i
  | .join l r => max (l.bound ranks) (r.bound ranks)

def Callback.rank (v : Callback n) (ranks : Fin n → Nat) : Nat :=
  match v with
  | .seed => 1
  | .capture _ _ => 3
  | .ref i => ranks i
  | .observe b => b.bound ranks + 2
  | .share a b => b.rank (Fin.cases (a.rank ranks) ranks)

abbrev p := Q019FixedType.P
abbrev answer := Ty.arr p p

private theorem pk : HasKind d p .star := .all (.arr (.var rfl) (.var rfl))
private theorem answerKind : HasKind d answer .star := .arr pk pk

def tower : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => .arr (tower n t) answer

def scheme (n : Nat) := Ty.all .star (tower n (.var 0))

private theorem towerKind (n : Nat) (ht : HasKind d t .star) : HasKind d (tower n t) .star := by
  induction n with
  | zero => exact ht
  | succ _ ih => exact .arr ih answerKind

private theorem schemeKind (n : Nat) : HasKind d (scheme n) .star :=
  .all (towerKind n (.var rfl))

private theorem towerRen (n : Nat) (t : Ty) (r : Nat → Nat) :
    (tower n t).rename r = tower n (t.rename r) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [tower,Ty.rename,ih]; rfl

private theorem schemeRen (n : Nat) (r : Nat → Nat) : (scheme n).rename r = scheme n := by
  simp only [scheme,Ty.rename,towerRen]; rfl

private theorem towerSub (n : Nat) (t : Ty) (s : Nat → Ty) :
    (tower n t).subst s = tower n (t.subst s) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [tower,Ty.subst,ih]; rfl

private theorem towerAdd (n m : Nat) (t : Ty) : tower n (tower m t) = tower (n+m) t := by
  induction n with
  | zero => simp [tower]
  | succ n ih => simp [Nat.succ_add,tower,ih]

private theorem useTower (h : HasType d g v (scheme n)) (enough : n ≤ k)
    (kt : HasKind d t .star) : HasType d g v (tower k t) := by
  have used := HasType.inst h (towerKind (k-n) kt)
  simpa only [scheme,instantiate,towerSub,Ty.subst,towerAdd,Nat.add_sub_of_le enough] using used

private theorem composeAt (kt : HasKind d t .star) : HasType d g compose
    (.arr (.arr t t) (.arr (.arr t t) (.arr t t))) :=
  .lam (.arr kt kt) (.lam (.arr kt kt) (.lam kt
    (.app (.var rfl (.arr kt kt)) (.app (.var rfl (.arr kt kt)) (.var rfl kt)))))

private theorem observationTyping (b : Observation n) (ranks : Fin n → Nat)
    (enough : b.bound ranks ≤ k) (kt : HasKind d t .star)
    (old : ∀ i : Fin n, g[i.val]? = some (scheme (ranks i))) :
    HasType d (tower (k+1) t :: g) b.term answer := by
  have previous (i : Fin n) : HasType d (tower (k+1) t :: g) (.var (i.val+1)) (scheme (ranks i)) :=
    .var (old i) (schemeKind _)
  have fresh : HasType d (tower (k+1) t :: g) (.var 0) (tower (k+1) t) :=
    .var rfl (towerKind _ kt)
  induction b with
  | call i => exact .app fresh (useTower (previous i) enough kt)
  | supply i =>
    change ranks i ≤ k at enough
    exact .app (useTower (k := k+2) (previous i) (by omega) kt) fresh
  | join l r il ir =>
    exact .app (.app (composeAt pk) (il (Nat.le_trans (Nat.le_max_left ..) enough)))
      (ir (Nat.le_trans (Nat.le_max_right ..) enough))

private theorem singleObservation (b : Observation 1)
    (forward : HasType d g (.app (.var 0) (.var 1)) answer)
    (backward : HasType d g (.app (.var 1) (.var 0)) answer) : HasType d g b.term answer := by
  induction b with
  | call i => simpa [Observation.term, show i.val = 0 by omega] using forward
  | supply i => simpa [Observation.term, show i.val = 0 by omega] using backward
  | join _ _ il ir => exact .app (.app (composeAt pk) il) ir

/-- The inner observation may capture the outer y in either role any number
    of times. Give the intermediate c an input that itself accepts a scheme. -/
theorem captureTyping (l r : Observation 1) (seed : HasType d g b (scheme 1)) :
    HasType d g (captureTerm b l r) (scheme 3) := by
  let base := scheme 1
  let test := Ty.arr base answer
  let intermediate := Ty.arr test answer
  have kb : HasKind d base .star := schemeKind 1
  have kt : HasKind d test .star := .arr kb answerKind
  have kc : HasKind d intermediate .star := .arr kt answerKind
  apply HasType.app _ seed
  apply HasType.lam kb
  have t : HasType d (test :: base :: g) (.var 0) test := .var rfl kt
  have old : HasType d (test :: base :: g) (.var 1) base := .var rfl kb
  have first := HasType.lam kt (singleObservation l (.app t old) (.app (.inst old kt) t))
  apply HasType.app _ first
  apply HasType.lam kc
  apply HasType.gen
  let x := Ty.var 0
  have kx : HasKind (.star :: d) x .star := .var rfl
  have ky := towerKind 2 kx
  apply HasType.lam ky
  apply HasType.app (a := test) (.var rfl (.arr (.arr (schemeKind 1) answerKind) answerKind))
  apply HasType.lam (schemeKind 1)
  apply singleObservation r
  · exact .app (.inst (.var rfl (schemeKind 1)) ky) (.var rfl ky)
  · exact .app (.var rfl ky) (.inst (.var rfl (schemeKind 1)) kx)

/-- Every finite acyclic collection of these observers, including literal let
    sharing, has a scheme computed from the referenced values. -/
theorem callbackTyping (v : Callback n) (ranks : Fin n → Nat)
    (old : ∀ i : Fin n, g[i.val]? = some (scheme (ranks i))) :
    HasType d g v.term (scheme (v.rank ranks)) := by
  induction v generalizing d g with
  | seed => exact .gen (.lam (.var rfl) (.lam pk (.var rfl pk)))
  | capture l r => exact captureTyping l r (.gen (.lam (.var rfl) (.lam pk (.var rfl pk))))
  | ref i => exact .var (old i) (schemeKind _)
  | observe b =>
    apply HasType.gen
    apply HasType.lam (towerKind _ (.var rfl))
    apply observationTyping b ranks (Nat.le_refl _) (.var rfl)
    intro i
    simp [List.getElem?_map,old i,schemeRen]
  | share a b ia ib =>
    apply HasType.app (a := scheme (a.rank ranks))
    · apply HasType.lam (schemeKind _)
      apply ib (Fin.cases (a.rank ranks) ranks)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact old j
    · exact ia ranks old


/-- The supplied argument also calls its own binder. -/
def witness : Term := .lam (.app (.var 0) (.lam Term.identity))
def peel : Term := .lam (.app (.var 0) witness)

/-- In context v,h,u, bind s once and use it twice. -/
def finish : Term :=
  let cb := Term.lam (.app (.app (.var 3) (.app (.var 0) (.var 2))) (.app (.var 2) (.var 0)))
  .app (.lam (.app (.var 0) (.app (.var 0) (.app (.var 3) cb)))) peel

def operator (v : Callback 0) : Term := .lam (.lam (.app (.lam finish) v.term))

def width (n : Nat) := tower (n+3) p
def handler (n : Nat) := Ty.arr answer (.arr answer (.arr (width n) answer))
private def step (n : Nat) := Ty.all .star (.arr (.arr (width n) (.var 0)) (.var 0))

private theorem widthKind (n : Nat) : HasKind d (width n) .star := towerKind _ pk
private theorem handlerKind (n : Nat) : HasKind d (handler n) .star :=
  .arr answerKind (.arr answerKind (.arr (widthKind n) answerKind))

private theorem witnessTyping (n : Nat) : HasType d g witness (width n) :=
  .lam (towerKind (n+2) pk) (.app (.var rfl (towerKind (n+2) pk))
    (.lam (towerKind n pk) (.lam pk (.var rfl pk))))

private theorem stepTyping (n : Nat) : HasType d g peel (step n) := by
  apply HasType.gen
  apply HasType.lam (.arr (widthKind n) (.var rfl))
  exact .app (.var rfl (.arr (widthKind n) (.var rfl))) (witnessTyping n)

private theorem useStep (h : HasType d g s (step n)) (kt : HasKind d t .star) :
    HasType d g s (.arr (.arr (width n) t) t) := by
  have used := HasType.inst h kt
  have closed (s : Nat → Ty) : p.subst s = p := rfl
  simpa only [step,instantiate,width,towerSub,closed,Ty.subst,liftSub] using used

private theorem finishTyping (n : Nat) :
    HasType d [scheme n,handler n,p] finish answer := by
  apply HasType.app (a := step n) _ (stepTyping n)
  have sk : HasKind d (step n) .star := .all (.arr (.arr (widthKind n) (.var rfl)) (.var rfl))
  apply HasType.lam sk
  let g := [step n,scheme n,handler n,p]
  have s : HasType d g (.var 0) (step n) := .var rfl sk
  have y : HasType d (width n :: g) (.var 0) (width n) := .var rfl (widthKind n)
  have v : HasType d (width n :: g) (.var 2) (scheme n) := .var rfl (schemeKind n)
  have h : HasType d (width n :: g) (.var 3) (handler n) := .var rfl (handlerKind n)
  have first := HasType.app y (useTower (k := n+2) v (by omega) pk)
  have second := HasType.app (useTower (k := n+4) v (by omega) pk) y
  have cb := HasType.lam (widthKind n) (.app (.app h first) second)
  have u : HasType d g (.var 3) p := .var rfl pk
  exact .app (useStep s answerKind) (.app (useStep s (.arr (widthKind n) answerKind))
    (.app (.inst u (Q012.resultKind cb)) cb))

/-- One common P input for every circuit, including circuits passed by value
    and shared in both directions by the same monomorphic fresh argument. -/
theorem operatorAtP (v : Callback 0) :
    HasType [] [] (operator v) (.arr p (.arr (handler (v.rank Fin.elim0)) answer)) :=
  .lam pk (.lam (handlerKind _) (.app (.lam (schemeKind _) (finishTyping _))
    (callbackTyping v Fin.elim0 (fun i => i.elim0))))

theorem everyApplication (v : Callback 0) :
    HasType [] [] (.app (operator v) Term.identity) (.arr (handler (v.rank Fin.elim0)) answer) :=
  .app (operatorAtP v) Omega.polymorphicIdentity


namespace Source
private abbrev atom := Positive.Ty.var 0
abbrev result := Positive.Ty.arr atom atom
private abbrev liftedResult := Positive.Ty.arr (.var 1) (.var 1)
private abbrev valueBody := Positive.Ty.arr (.arr (.var 0) liftedResult) liftedResult
abbrev value := Positive.Ty.mu valueBody
abbrev continuation := Positive.Ty.arr value result
private abbrev streamBody := Positive.Ty.arr (continuation.rename Nat.succ) (.var 0)
abbrev stream := Positive.Ty.mu streamBody
abbrev receive := Positive.Ty.arr result (.arr result stream)
abbrev foldInput := Positive.Ty.arr (.arr continuation stream) stream

private theorem composeSource : Positive.HasType g compose (.arr result (.arr result result)) :=
  .lam rfl (.lam rfl (.lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))))

private theorem observationSource (b : Observation n)
    (old : ∀ i : Fin n, g[i.val]? = some value) :
    Positive.HasType (continuation :: g) b.term result := by
  have previous (i : Fin n) :
      Positive.HasType (continuation :: g) (.var (i.val+1)) value := .var (old i) rfl
  have y : Positive.HasType (continuation :: g) (.var 0) continuation := .var rfl rfl
  induction b with
  | call i => exact .app y (previous i)
  | supply i => exact .app (.unfold (previous i)) y
  | join _ _ il ir => exact .app (.app composeSource il) ir

private theorem singleSource (b : Observation 1)
    (forward : Positive.HasType g (.app (.var 0) (.var 1)) result)
    (backward : Positive.HasType g (.app (.var 1) (.var 0)) result) :
    Positive.HasType g b.term result := by
  induction b with
  | call i => simpa [Observation.term, show i.val = 0 by omega] using forward
  | supply i => simpa [Observation.term, show i.val = 0 by omega] using backward
  | join _ _ il ir => exact .app (.app composeSource il) ir

theorem captureSource (l r : Observation 1) (seed : Positive.HasType g b value) :
    Positive.HasType g (captureTerm b l r) value := by
  apply Positive.HasType.app _ seed
  apply Positive.HasType.lam rfl
  have t : Positive.HasType (continuation :: value :: g) (.var 0) continuation := .var rfl rfl
  have old : Positive.HasType (continuation :: value :: g) (.var 1) value := .var rfl rfl
  have first := Positive.HasType.fold (b := valueBody) rfl
    (.lam rfl (singleSource l (.app t old) (.app (.unfold old) t)))
  apply Positive.HasType.app _ first
  apply Positive.HasType.lam rfl
  apply Positive.HasType.fold rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := continuation) (.unfold (b := valueBody) (.var rfl rfl))
  apply Positive.HasType.lam rfl
  exact singleSource r (.app (.unfold (b := valueBody) (.var rfl rfl)) (.var rfl rfl))
    (.app (.var rfl rfl) (.var rfl rfl))

theorem callbackSource (v : Callback n) (old : ∀ i : Fin n, g[i.val]? = some value) :
    Positive.HasType g v.term value := by
  induction v generalizing g with
  | seed => exact .fold rfl (.lam rfl (.lam rfl (.var rfl rfl)))
  | capture l r => exact captureSource l r (.fold rfl (.lam rfl (.lam rfl (.var rfl rfl))))
  | ref i => exact .var (old i) rfl
  | observe b => exact .fold rfl (.lam rfl (observationSource b old))
  | share a b ia ib =>
    apply Positive.HasType.app (a := value)
    · apply Positive.HasType.lam rfl
      apply ib
      intro i
      exact Fin.cases rfl (fun j => old j) i
    · exact ia old

private theorem finishSource : Positive.HasType [value,receive,foldInput] finish stream := by
  let outer := [value,receive,foldInput]
  have w : Positive.HasType (stream :: outer) witness continuation := by
    apply Positive.HasType.lam rfl
    have z : Positive.HasType (value :: stream :: outer) (.var 0) value := .var rfl rfl
    exact .app (.unfold z) (.lam rfl (.lam rfl (.var rfl rfl)))
  let sTy := Positive.Ty.arr stream stream
  have s : Positive.HasType [value,receive,foldInput] peel sTy :=
    .lam rfl (.app (.unfold (b := streamBody) (.var rfl rfl)) w)
  apply Positive.HasType.app _ s
  apply Positive.HasType.lam rfl
  let g := [sTy,value,receive,foldInput]
  have useS : Positive.HasType g (.var 0) sTy := .var rfl rfl
  have u : Positive.HasType g (.var 3) foldInput := .var rfl rfl
  have h : Positive.HasType (continuation :: g) (.var 3) receive := .var rfl rfl
  have y : Positive.HasType (continuation :: g) (.var 0) continuation := .var rfl rfl
  have v : Positive.HasType (continuation :: g) (.var 2) value := .var rfl rfl
  exact .app useS (.app useS (.app u (.lam rfl (.app (.app h (.app y v)) (.app (.unfold v) y)))))

/-- The source supplies the literal identity at the shared-answer fold interface. -/
theorem everyPositiveApplication (v : Callback 0) :
    Positive.HasType [] (.app (operator v) Term.identity) (.arr receive stream) := by
  have f : Positive.HasType [] (operator v) (.arr foldInput (.arr receive stream)) :=
    .lam rfl (.lam rfl (.app (.lam rfl finishSource) (callbackSource v (fun i => i.elim0))))
  exact .app f (.lam rfl (.fold rfl (.var rfl rfl)))

end Source
end Problem5.Work.Q022Callbacks
