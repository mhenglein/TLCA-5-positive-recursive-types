import Problem5.Work.Q012

namespace Problem5.Work.Q115Four

open Omega

private def ground : Ty := .all .star (.var 0)
private theorem groundKind : HasKind d ground .star := .all (.var rfl)
private def family (b : Ty) := Ty.all .star (.arr (.var 0) b)

private theorem twiceUse (hf : HasType d g f (family b)) (hx : HasType d g x a) :
    HasType d g (.app f (.app f x)) (instantiate b (instantiate b a)) := by
  have inner : HasType d g (.app f x) (instantiate b a) :=
    .app (.inst hf (Q012.resultKind hx)) hx
  exact .app (.inst hf (Q012.resultKind inner)) inner

theorem twoApplied (hc : ∀ g, HasType [] g c (family b)) :
    Omega.Typable (.app Term.two c) := by
  have ks := Q012.resultKind (hc [])
  let result := Ty.arr ground (instantiate b (instantiate b ground))
  refine ⟨[], [], result, by simp, .app (.lam ks (.lam (a := ground) groundKind ?_)) (hc [])⟩
  exact twiceUse (.var rfl ks) (.var rfl groundKind)

def c69 : Term :=
  .lam (.lam (.lam (.app (.var 0) (.var 2))))

private def b69 : Ty :=
  .arr ground (.arr (.arr (.var 0) ground) ground)

theorem c69Family : ∀ g, HasType [] g c69 (family b69) := by
  intro g
  apply HasType.gen
  apply HasType.lam (a := .var 0) (.var rfl)
  apply HasType.lam (a := ground) groundKind
  apply HasType.lam (a := .arr (.var 0) ground)
  · exact .arr (.var rfl) groundKind
  · exact .app (.var rfl (.arr (.var rfl) groundKind))
      (.var (by rfl) (.var rfl))

theorem c69Two : Omega.Typable (.app Term.two c69) :=
  twoApplied c69Family

private def polyIdTy : Ty := .all .star (.arr (.var 0) (.var 0))

private theorem polyIdKind : HasKind d polyIdTy .star :=
  .all (.arr (.var rfl) (.var rfl))

private def polyKTy : Ty :=
  .all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))

private theorem polyKKind : HasKind d polyKTy .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem polyK : HasType [] [] Term.kestrel polyKTy := by
  exact .gen (.gen (HasType.lam (a := .var 1) (.var rfl)
    (HasType.lam (a := .var 0) (.var rfl)
      (.var (i := 1) rfl (.var rfl)))))

private def rank2 : Term :=
  .lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.var 1)))))

private def rank2Result : Ty := .arr ground ground
private def rank2Body : Ty := .arr ground rank2Result
private def rank2Ty : Ty := .arr polyIdTy rank2Body

private theorem rank2Typing : HasType [] [] rank2 rank2Ty := by
  apply HasType.lam (a := polyIdTy) polyIdKind
  apply HasType.lam (a := ground) groundKind
  apply HasType.app (a := rank2Result)
  · exact .inst (.var (i := 1) rfl polyIdKind)
      (.arr groundKind groundKind)
  · apply HasType.lam (a := ground) groundKind
    exact .app
      (.inst (.var (i := 2) rfl polyIdKind) groundKind)
      (.var (i := 1) rfl groundKind)

private def twoBody : Ty := .arr ground (.arr ground ground)
private def twoResult : Ty := .arr ground twoBody
private def twoTy : Ty := .arr polyKTy twoResult

private theorem twoResultKind : HasKind d twoResult .star :=
  .arr groundKind (.arr groundKind (.arr groundKind groundKind))

private theorem twoTyKind : HasKind d twoTy .star :=
  .arr polyKKind twoResultKind

private theorem twoKTyping : HasType [] [] Term.two twoTy := by
  apply HasType.lam (a := polyKTy) polyKKind
  apply HasType.lam (a := ground) groundKind
  have innerFn : HasType [] [ground, polyKTy] (.var 1)
      (.arr ground (.arr ground ground)) := by
    exact .inst (.inst (.var (i := 1) rfl polyKKind) groundKind)
      groundKind
  have inner : HasType [] [ground, polyKTy] (.app (.var 1) (.var 0))
      (.arr ground ground) := .app innerFn (.var rfl groundKind)
  have outerFn : HasType [] [ground, polyKTy] (.var 1)
      (.arr (.arr ground ground) twoBody) := by
    exact .inst (.inst (.var (i := 1) rfl polyKKind)
      (.arr groundKind groundKind)) groundKind
  exact .app outerFn inner

private theorem rank2Kind : HasKind d rank2Ty .star :=
  .arr polyIdKind (.arr groundKind (.arr groundKind groundKind))

def candidate66 : Term :=
  .app (.lam (.app (.var 0) (.lam (.var 0)))) rank2

def candidate67 : Term :=
  .app (.lam (.app (.var 0) (.lam (.lam (.var 1))))) Term.two

def candidate96 : Term :=
  .app (.app Term.identity Term.two) Term.kestrel

def candidate97 : Term :=
  .app (.app Term.identity rank2) Term.identity

theorem candidate66Typing : Omega.Typable candidate66 := by
  have idAt : HasType [] [rank2Ty] Term.identity polyIdTy := by
    apply HasType.gen
    apply HasType.lam (a := .var 0) (.var rfl)
    exact .var rfl (.var rfl)
  refine ⟨[], [], rank2Body, by simp, ?_⟩
  apply HasType.app (a := rank2Ty)
  · apply HasType.lam (a := rank2Ty) rank2Kind
    exact .app (.var rfl rank2Kind)
      idAt
  · exact rank2Typing

theorem candidate67Typing : Omega.Typable candidate67 := by
  have kAt : HasType [] [twoTy] Term.kestrel polyKTy := by
    apply HasType.gen
    apply HasType.gen
    apply HasType.lam (a := .var 1) (.var rfl)
    apply HasType.lam (a := .var 0) (.var rfl)
    exact .var (i := 1) rfl (.var rfl)
  refine ⟨[], [], twoResult, by simp, ?_⟩
  apply HasType.app (a := twoTy)
  · apply HasType.lam (a := twoTy) twoTyKind
    exact .app (.var rfl twoTyKind) kAt
  · exact twoKTyping

theorem candidate96Typing : Omega.Typable candidate96 := by
  refine ⟨[], [], twoResult, by simp, ?_⟩
  apply HasType.app (a := polyKTy)
  · apply HasType.app (a := twoTy)
    · apply HasType.lam (a := twoTy) twoTyKind
      exact .var rfl twoTyKind
    · exact twoKTyping
  · exact polyK

theorem candidate97Typing : Omega.Typable candidate97 := by
  refine ⟨[], [], rank2Body, by simp, ?_⟩
  apply HasType.app (a := polyIdTy)
  · apply HasType.app (a := rank2Ty)
    · apply HasType.lam (a := rank2Ty) rank2Kind
      exact .var rfl rank2Kind
    · exact rank2Typing
  · exact Omega.polymorphicIdentity

def hardCandidates : List Term := [candidate66, candidate67, candidate96, candidate97]

theorem hardCandidatesLength : hardCandidates.length = 4 := by
  rfl

/- The emitter positions reviewed in this file and in the companion note. -/
def fourHeadIndices : List Nat :=
  [33, 66, 67, 69, 70, 73, 75, 77, 78, 79, 80, 84, 86, 90, 91, 93, 95, 96, 97]

theorem fourHeadIndicesLength : fourHeadIndices.length = 19 := by
  rfl

theorem hardCandidatesTypable : ∀ m ∈ hardCandidates, Omega.Typable m := by
  intro m hm
  simp [hardCandidates] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact candidate66Typing
  · exact candidate67Typing
  · exact candidate96Typing
  · exact candidate97Typing

end Problem5.Work.Q115Four
