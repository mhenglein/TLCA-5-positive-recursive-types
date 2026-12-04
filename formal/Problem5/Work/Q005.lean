import Problem5.Omega

namespace Problem5.Work.Q005

open Omega

/-- The literal argument D, and the two operands of r in KW-FSD §4.2. -/
def triple : Term := .lam (.app (.app (.var 0) (.var 0)) (.var 0))
def forward : Term := .lam (.lam (.app (.var 1) (.var 0)))
def reverseApply : Term := .lam (.lam (.app (.var 0) (.var 1)))

/-- V = λx y. (y x) x. Its triple self-application cycles. -/
def probe : Term := .lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))

/-- The argument stays outside the r binder. h is free at index 0. -/
def outer (arg : Term) : Term :=
  .app (.lam (.app (.app (.var 1) (.app (.var 0) forward))
    (.app (.var 0) reverseApply))) arg

def polyId : Ty := .all .star (.arr (.var 0) (.var 0))
def shared : Ty := .arr polyId (.arr polyId polyId)
def handler : Ty := .arr shared (.arr shared shared)

private theorem polyKind : HasKind d polyId .star := .all (.arr (.var rfl) (.var rfl))
private theorem sharedKind : HasKind d shared .star := .arr polyKind (.arr polyKind polyKind)
private theorem handlerKind : HasKind d handler .star := .arr sharedKind (.arr sharedKind sharedKind)

private theorem atType (fn : HasType d g t polyId) (ha : HasKind d a .star) :
    HasType d g t (.arr a a) := .inst fn ha

theorem forwardType : HasType d g forward shared := by
  apply HasType.lam polyKind
  apply HasType.lam polyKind
  exact .app (atType (.var rfl polyKind) (a := polyId) polyKind) (.var rfl polyKind)

theorem reverseType : HasType d g reverseApply shared := by
  apply HasType.lam polyKind
  apply HasType.lam polyKind
  exact .app (atType (.var rfl polyKind) (a := polyId) polyKind) (.var rfl polyKind)

theorem probeType : HasType d g probe shared := by
  apply HasType.lam polyKind
  apply HasType.lam polyKind
  have x : HasType d (polyId :: polyId :: g) (.var 1) polyId := .var rfl polyKind
  have y : HasType d (polyId :: polyId :: g) (.var 0) polyId := .var rfl polyKind
  exact .app (atType (.app (atType y polyKind) x) polyKind) x

theorem tripleType : HasType d g triple (.arr polyId polyId) := by
  apply HasType.lam polyKind
  have o : HasType d (polyId :: g) (.var 0) polyId := .var rfl polyKind
  exact .app (atType (.app (atType o polyKind) o) polyKind) o

/-- The application rule isolates the premise supplied by ordinary Fω normalization. -/
theorem excludeProbeDomain {d g a b} (hv : HasType d g probe a)
    (noLoop : ¬ HasType d g (.app triple probe) b) :
    ¬ HasType d g triple (.arr a b) :=
  fun hd => noLoop (.app hd hv)

/-- A literal derivation of C[M] at the fixed interface S → S. -/
theorem sharedInterface {arg : Term} (hr : HasType [] [handler] arg (.arr shared shared)) :
    HasType [] [handler] (outer arg) shared := by
  apply HasType.app _ hr
  apply HasType.lam (.arr sharedKind sharedKind)
  have r : HasType [] [.arr shared shared, handler] (.var 0) (.arr shared shared) :=
    .var rfl (.arr sharedKind sharedKind)
  exact .app (.app (.var rfl handlerKind) (.app r forwardType)) (.app r reverseType)

/-- C[D I] keeps D, both operands of r, and the free h. -/
theorem sameContextControl :
    HasType [] [handler] (outer (.app triple Term.identity)) shared := by
  have ident : HasType [] [handler] Term.identity polyId :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact sharedInterface (atType (.app tripleType ident) sharedKind)

/-- Both operands of r have another closed common type. Probe has no such
type in ordinary Fω, as witnessed by the two constant functions below. -/
def bottom : Ty := .all .star (.var 0)
def payload : Ty := .arr bottom bottom
def constantTy : Ty := .all .star (.arr (.var 0) payload)
def otherShared : Ty := .arr constantTy (.arr constantTy payload)

private theorem bottomKind : HasKind d bottom .star := .all (.var rfl)
private theorem payloadKind : HasKind d payload .star := .arr bottomKind bottomKind
private theorem constantKind : HasKind d constantTy .star := .all (.arr (.var rfl) payloadKind)

private theorem applyConstant (fn : HasType d g f constantTy) (arg : HasType d g u a)
    (ha : HasKind d a .star) : HasType d g (.app f u) payload := by
  have h : HasType d g f (.arr a payload) := .inst fn ha
  exact .app h arg

theorem otherOperands :
    HasType d g forward otherShared ∧ HasType d g reverseApply otherShared := by
  constructor <;> apply HasType.lam constantKind <;> apply HasType.lam constantKind
  · exact applyConstant (.var rfl constantKind) (.var rfl constantKind) constantKind
  · exact applyConstant (.var rfl constantKind) (.var rfl constantKind) constantKind

/-- W = λa. (a a) (a a). -/
def repeatPair : Term := .lam (.app (.app (.var 0) (.var 0)) (.app (.var 0) (.var 0)))

private theorem bottomAt (v : HasType d g t bottom) (k : HasKind d a .star) :
    HasType d g t a := .inst v k

theorem constantWitnesses :
    HasType d g (.lam Term.selfApp) constantTy ∧ HasType d g (.lam repeatPair) constantTy := by
  have pair {d' : List Kind} {g' : List Ty} :
      HasType d' (bottom :: g') (.app (.var 0) (.var 0)) bottom :=
    .app (bottomAt (.var rfl bottomKind) payloadKind) (.var rfl bottomKind)
  constructor <;> apply HasType.gen <;> apply HasType.lam (.var rfl) <;> apply HasType.lam bottomKind
  · exact pair
  · exact .app (bottomAt pair payloadKind) pair

/-- With the two typed constants, V at the second common type would type a loop. -/
theorem otherProbeRequiresLoop (hv : HasType d g probe otherShared) :
    HasType d g (.app (.app probe (.lam Term.selfApp)) (.lam repeatPair)) payload :=
  .app (.app hv constantWitnesses.1) constantWitnesses.2

end Problem5.Work.Q005
