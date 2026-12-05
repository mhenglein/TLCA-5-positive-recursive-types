import Problem5.Work.Q022Callbacks
import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q032JoinedCallback
open Q022Callbacks (compose finish p answer)

private abbrev bind (rhs body : Term) := Term.app (.lam body) rhs
private abbrev merge (l r : Term) := Term.app (.app compose l) r
private abbrev both (y v : Term) := merge (.app y v) (.app v y)

def seed := Term.lam Term.identity
def cTerm := Term.lam (both (.var 0) (.var 1))
def tTerm := Term.lam (.app (.var 1) (.lam (both (.var 0) (.var 1))))
def wTerm := Term.lam (both (.var 0) (.var 2))
def vTerm := Term.lam (merge (.app (.var 0) (.var 2)) (.app (.var 1) (.var 0)))
/-- Four literal applications bind b, c, t and w, in that order. -/
def joined := bind seed (bind cTerm (bind tTerm (bind wTerm vTerm)))
def operator := Term.lam (.lam (bind joined finish))
def subject := Term.app operator Term.identity

section PositiveProof
open Positive Q022Callbacks.Source

private theorem mergeSource (hl : Positive.HasType g l result) (hr : Positive.HasType g r result) :
    Positive.HasType g (merge l r) result := by
  have comp : Positive.HasType g compose (.arr result (.arr result result)) :=
    .lam rfl (.lam rfl (.lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))))
  exact .app (.app comp hl) hr

private theorem joinSource : Positive.HasType g joined value := by
  have b : Positive.HasType g seed value := .fold rfl (.lam rfl (.lam rfl (.var rfl rfl)))
  apply Positive.HasType.app _ b
  apply Positive.HasType.lam rfl
  have c : Positive.HasType (value :: g) cTerm value := by
    apply Positive.HasType.fold rfl
    apply Positive.HasType.lam rfl
    exact mergeSource (.app (.var rfl rfl) (.var rfl rfl)) (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))
  apply Positive.HasType.app _ c
  apply Positive.HasType.lam rfl
  have t : Positive.HasType (value :: value :: g) tTerm value := by
    apply Positive.HasType.fold rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := continuation) (.unfold (.var (a := value) rfl rfl))
    apply Positive.HasType.lam rfl
    exact mergeSource (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))
      (.app (.var rfl rfl) (.var rfl rfl))
  apply Positive.HasType.app _ t
  apply Positive.HasType.lam rfl
  have w : Positive.HasType (value :: value :: value :: g) wTerm value := by
    apply Positive.HasType.fold rfl
    apply Positive.HasType.lam rfl
    exact mergeSource (.app (.var rfl rfl) (.var rfl rfl)) (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))
  apply Positive.HasType.app _ w
  apply Positive.HasType.lam rfl
  apply Positive.HasType.fold rfl
  apply Positive.HasType.lam rfl
  exact mergeSource (.app (.var rfl rfl) (.var rfl rfl)) (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))

theorem positiveOperator : Positive.HasType [] operator (.arr foldInput (.arr receive stream)) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app _ joinSource
  apply Positive.HasType.lam rfl
  have wz : Positive.HasType (stream :: value :: receive :: foldInput :: []) Q022Callbacks.witness continuation := by
    apply Positive.HasType.lam rfl
    exact .app (.unfold (.var (a := value) rfl rfl)) (.lam rfl (.lam rfl (.var rfl rfl)))
  have s : Positive.HasType [value, receive, foldInput] Q022Callbacks.peel (.arr stream stream) :=
    .lam rfl (.app (.unfold (.var (a := stream) rfl rfl)) wz)
  apply Positive.HasType.app _ s
  apply Positive.HasType.lam rfl
  exact .app (.var rfl rfl) (.app (.var rfl rfl) (.app (.var rfl rfl) (.lam rfl
    (.app (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))
      (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))))))

theorem positiveSubject : Positive.HasType [] subject (.arr receive stream) :=
  .app positiveOperator (.lam rfl (.fold rfl (.var rfl rfl)))

end PositiveProof

open Omega
abbrev unary := Kind.arr .star .star
abbrev neg (t : Ty) := Ty.arr t answer
abbrev base := Q022Callbacks.scheme 1

/-- A(f) = ∀X. f X → Q. The new X does not capture variables of f. -/
def arg (f : Ty) := Ty.all .star (neg (.app (f.rename Nat.succ) (.var 0)))
/-- L(f) = ∀Z. N²(A(f)), with Z unused. -/
def layer (f : Ty) := Ty.all .star (neg (neg (arg (f.rename Nat.succ))))
/-- Shared by c and t. -/
def common := Ty.all unary (neg (neg (arg (.var 0))))
/-- Shared by w and V. -/
def lifted := Ty.all unary (neg (neg (layer (.var 0))))
def identityCtor := Ty.abs .star (.var 0)
def constantCtor (f : Ty) := Ty.abs .star (neg (arg (f.rename Nat.succ)))

private theorem kp : HasKind d p .star := .all (.arr (.var rfl) (.var rfl))
private theorem kq : HasKind d answer .star := .arr kp kp
private theorem kn (h : HasKind d t .star) : HasKind d (neg t) .star := .arr h kq
private theorem kb : HasKind d base .star := .all (kn (.var rfl))
private theorem shiftK (h : HasKind d t j) : HasKind (k :: d) (t.rename Nat.succ) j :=
  Q001Basis.kindRen h (fun _ _ e => e)
private theorem ka (h : HasKind d f unary) : HasKind d (arg f) .star :=
  .all (kn (.app (shiftK h) (.var rfl)))
private theorem kl (h : HasKind d f unary) : HasKind d (layer f) .star :=
  .all (kn (kn (ka (shiftK h))))
private theorem kc : HasKind d common .star := .all (kn (kn (ka (.var rfl))))
private theorem kv : HasKind d lifted .star := .all (kn (kn (kl (.var rfl))))
private theorem kid : HasKind d identityCtor unary := .abs (.var rfl)
private theorem kconst (h : HasKind d f unary) : HasKind d (constantCtor f) unary :=
  .abs (kn (ka (shiftK h)))

private theorem useCommon (h : HasType d g v common) (kf : HasKind d f unary) :
    HasType d g v (neg (neg (arg f))) := .inst h kf
private theorem useLifted (h : HasType d g v lifted) (kf : HasKind d f unary) :
    HasType d g v (neg (neg (layer f))) := .inst h kf
private theorem negConv (h : Conv t u) : Conv (neg t) (neg u) := .arr h .refl

private theorem idArg : Conv (arg identityCtor) base := .all (negConv (.beta ..))
private theorem constantVar (i : Nat) : Conv (arg (constantCtor (.var i))) (layer (.var i)) :=
  .all (negConv (.beta ..))
private theorem constantId : Conv (arg (constantCtor identityCtor)) (layer identityCtor) :=
  .all (negConv (.beta ..))

private theorem targetMerge (hl : HasType d g l answer) (hr : HasType d g r answer) :
    HasType d g (merge l r) answer := by
  have comp : HasType d g compose (.arr answer (.arr answer answer)) :=
    .lam kq (.lam kq (.lam kp (.app (.var rfl kq) (.app (.var rfl kq) (.var rfl kp)))))
  exact .app (.app comp hl) hr

private theorem seedArgument (hb : g[i]? = some base) (kf : HasKind d f unary) :
    HasType d g (.var i) (arg f) := by
  apply HasType.gen
  have entry : (g.map (Ty.rename Nat.succ))[i]? = some base := by simp [hb]; rfl
  exact .inst (.var entry kb) (.app (shiftK kf) (.var rfl))

private theorem seedAtBase : HasType d g seed base := .gen (.lam (.var rfl) (.lam kp (.var rfl kp)))

private theorem cAtCommon : HasType d (base :: g) cTerm common := by
  apply HasType.gen
  have kf : HasKind (unary :: d) (.var 0) unary := .var rfl
  apply HasType.lam (kn (ka kf))
  let ctx := neg (arg (.var 0)) :: (base :: g).map (Ty.rename Nat.succ)
  have y : HasType (unary :: d) ctx (.var 0) (neg (arg (.var 0))) := .var rfl (kn (ka kf))
  exact targetMerge (.app y (seedArgument (i := 1) rfl kf))
    (.app (.inst (.var (i := 1) rfl kb) (kn (ka kf))) y)

private theorem tAtCommon : HasType d (common :: g) tTerm common := by
  apply HasType.gen
  have kf : HasKind (unary :: d) (.var 0) unary := .var rfl
  apply HasType.lam (kn (ka kf))
  let ctx := neg (arg (.var 0)) :: (common :: g).map (Ty.rename Nat.succ)
  have c := useCommon (HasType.var (i := 1) (g := ctx) rfl kc) (d := unary :: d) kid
  apply HasType.app (.conv c (negConv (negConv idArg)) (kn (kn kb)))
  apply HasType.lam kb
  have y : HasType (unary :: d) (base :: ctx) (.var 1) (neg (arg (.var 0))) := .var rfl (kn (ka kf))
  exact targetMerge (.app (.inst (.var (i := 0) rfl kb) (kn (ka kf))) y)
    (.app y (seedArgument (i := 0) rfl kf))

private theorem storeCommon (entry : g[i]? = some common) (kf : HasKind d (.var j) unary) :
    HasType d g (.var i) (layer (.var j)) := by
  apply HasType.gen
  have atI : (g.map (Ty.rename Nat.succ))[i]? = some common := by simp [entry]; rfl
  exact useCommon (.var atI kc) (shiftK kf)

private theorem wAtLifted : HasType d (common :: common :: g) wTerm lifted := by
  apply HasType.gen
  have kf : HasKind (unary :: d) (.var 0) unary := .var rfl
  apply HasType.lam (kn (kl kf))
  let ctx := neg (layer (.var 0)) :: (common :: common :: g).map (Ty.rename Nat.succ)
  have y : HasType _ ctx (.var 0) (neg (layer (.var 0))) := .var rfl (kn (kl kf))
  have c : HasType (unary :: d) ctx (.var 2) common := .var rfl kc
  have call := useCommon c (kconst kf)
  exact targetMerge (.app y (storeCommon (i := 2) rfl kf))
    (.app (.conv call (negConv (negConv (constantVar 0))) (kn (kn (kl kf)))) y)

private theorem vAtLifted : HasType d (lifted :: common :: common :: g) vTerm lifted := by
  apply HasType.gen
  have kf : HasKind (unary :: d) (.var 0) unary := .var rfl
  apply HasType.lam (kn (kl kf))
  let ctx := neg (layer (.var 0)) :: (lifted :: common :: common :: g).map (Ty.rename Nat.succ)
  have k : HasType _ ctx (.var 0) (neg (layer (.var 0))) := .var rfl (kn (kl kf))
  exact targetMerge (.app k (storeCommon (i := 2) rfl kf))
    (.app (useLifted (.var (i := 1) rfl kv) kf) k)

theorem joinedTarget : HasType d g joined lifted :=
  .app (.lam kb (.app (.lam kc (.app (.lam kc (.app (.lam kv vAtLifted) wAtLifted))
    tAtCommon)) cAtCommon)) seedAtBase


private abbrev index := constantCtor identityCtor
def payload := layer index
def width := neg payload
def handler := Ty.arr answer (.arr answer (.arr width answer))
def output := Ty.arr handler answer
private def step := Ty.all .star (.arr (.arr width (.var 0)) (.var 0))

private theorem ki : HasKind d index unary := kconst kid
private theorem kw : HasKind d width .star := kn (kl ki)
private theorem kh : HasKind d handler .star := .arr kq (.arr kq (.arr kw kq))
private theorem ks : HasKind d step .star := .all (.arr (.arr kw (.var rfl)) (.var rfl))

private theorem storeJoined (entry : g[i]? = some lifted) : HasType d g (.var i) payload := by
  apply HasType.gen
  have atI : (g.map (Ty.rename Nat.succ))[i]? = some lifted := by simp [entry]; rfl
  have stored := useLifted (HasType.var (d := .star :: d) atI kv) kid
  exact .conv stored (negConv (negConv constantId.sym)) (kn (kn (ka ki)))

private theorem witnessAtWidth : HasType d g Q022Callbacks.witness width := by
  apply HasType.lam (kl ki)
  have z : HasType d (payload :: g) (.var 0) payload := .var rfl (kl ki)
  exact .app (.inst z kp) (.lam (ka ki) (.lam kp (.var rfl kp)))

private theorem peelAtStep : HasType d g Q022Callbacks.peel step :=
  .gen (.lam (.arr kw (.var rfl)) (.app (.var rfl (.arr kw (.var rfl))) witnessAtWidth))

private theorem useStep (h : HasType d g s step) (kt : HasKind d t .star) :
    HasType d g s (.arr (.arr width t) t) := .inst h kt

private theorem finishTarget : HasType d [lifted,handler,p] finish answer := by
  apply HasType.app _ peelAtStep
  apply HasType.lam ks
  let g := [step,lifted,handler,p]
  have s : HasType d g (.var 0) step := .var rfl ks
  have y : HasType d (width :: g) (.var 0) width := .var rfl kw
  have v : HasType d (width :: g) (.var 2) lifted := .var rfl kv
  have h : HasType d (width :: g) (.var 3) handler := .var rfl kh
  have first := HasType.app y (storeJoined (i := 2) rfl)
  have second := HasType.app (useLifted v ki) y
  have cb := HasType.lam kw (.app (.app h first) second)
  have u : HasType d g (.var 3) p := .var rfl kp
  exact .app (useStep s kq) (.app (useStep s (.arr kw kq)) (.app (.inst u (Q012.resultKind cb)) cb))

theorem operatorAtP : HasType [] [] operator (.arr p output) :=
  .lam kp (.lam kh (.app (.lam kv finishTarget) joinedTarget))

theorem targetSubject : HasType [] [] subject output := .app operatorAtP Omega.polymorphicIdentity

/-- Direct judgments for the fixed observer applied to the same literal operator. -/
theorem observerControl :
    Positive.HasType [] (.app Q031FixedObserver.observer operator)
      (.arr Q022Callbacks.Source.receive Q022Callbacks.Source.stream) ∧
    HasType [] [] (.app Q031FixedObserver.observer operator) output := by
  constructor
  · apply Positive.HasType.app _ positiveOperator
    exact .lam rfl (.app (.var rfl rfl) (.lam rfl (.fold rfl (.var rfl rfl))))
  · have kf := Q012.resultKind operatorAtP
    exact .app (.lam kf (.app (.var rfl kf) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))) operatorAtP

end Problem5.Work.Q032JoinedCallback
