import Problem5.Work.Q005
import Problem5.Positive

namespace Problem5.Work.Q005Stream

/-- C = λw a x h.h (w K L x) (w L K x), where L = λr.r a. -/
def client : Term :=
  let peel := Term.lam (.app (.var 0) (.var 3))
  let run := fun p l => Term.app (.app (.app (.var 3) p) l) (.var 1)
  .lam (.lam (.lam (.lam (.app (.app (.var 0) (run Term.kestrel peel))
    (run peel Term.kestrel)))))

/-- Under n, λp l x.p (n p (n l (l x))). -/
def suppliedWord : Term :=
  let run := fun f x => Term.app (.app (.var 3) f) x
  let p := Term.var 2
  let l := Term.var 1
  .lam (.lam (.lam (.app p (run p (run l (.app l (.var 0)))))))

def candidate : Term := .lam (.app client suppliedWord)

section Source
open Positive

private abbrev q := Ty.var 0
private abbrev muBody := Ty.arr (.var 1) (.var 0)
private abbrev r := Ty.mu muBody
private abbrev step := Ty.arr r r
private abbrev word := Ty.arr step (.arr step step)
def numeralInput := Ty.arr step step
private abbrev handler := Ty.arr r (.arr r q)
private abbrev out := Ty.arr q (.arr r (.arr handler q))

private theorem clientSource : HasType g client (.arr word out) := by
  let ctx := handler :: r :: q :: word :: g
  have push : HasType ctx Term.kestrel step :=
    .lam rfl (.fold (b := muBody) rfl (.lam rfl (.var rfl rfl)))
  have peel : HasType ctx (.lam (.app (.var 0) (.var 3))) step :=
    .lam rfl (.app (.unfold (b := muBody) (.var rfl rfl)) (.var rfl rfl))
  have w : HasType ctx (.var 3) word := .var rfl rfl
  have x : HasType ctx (.var 1) r := .var rfl rfl
  exact .lam rfl (.lam rfl (.lam rfl (.lam rfl (.app
    (.app (.var rfl rfl) (.app (.app (.app w push) peel) x)) (.app (.app (.app w peel) push) x)))))

private theorem suppliedSource : HasType [numeralInput] suppliedWord word := by
  let ctx := [r,step,step,numeralInput]
  have p : HasType ctx (.var 2) step := .var rfl rfl
  have l : HasType ctx (.var 1) step := .var rfl rfl
  have n : HasType ctx (.var 3) numeralInput := .var rfl rfl
  exact .lam rfl (.lam rfl (.lam rfl (.app p
    (.app (.app n p) (.app (.app n l) (.app l (.var rfl rfl)))))))

theorem candidateSource : HasType [] candidate (.arr numeralInput out) :=
  .lam rfl (.app clientSource suppliedSource)

end Source

section Target
open Omega

/-- Church zero uses its second argument at an arbitrary type. -/
def zeroScheme : Ty := .all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 0))))

theorem zeroSupplier : HasType d g (.lam (.lam (.var 0))) zeroScheme :=
  .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))

private theorem zeroKind : HasKind d zeroScheme .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private abbrev composition : Ty := .all .star (.all .star (.all .star
  (.arr (.arr (.var 1) (.var 0)) (.arr (.arr (.var 2) (.var 1)) (.arr (.var 2) (.var 0))))))

private theorem compositionKind : HasKind d composition .star :=
  .all (.all (.all (.arr (.arr (.var rfl) (.var rfl))
    (.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl))))))

private abbrev proper := Q005.polyId
private abbrev seed := Ty.arr proper proper
private abbrev receive := Ty.arr seed (.arr seed proper)
private abbrev targetOut := Ty.arr proper (.arr seed (.arr receive proper))

private theorem clientTarget : HasType d g client (.arr composition targetOut) := by
  have kq : HasKind d proper .star := .all (.arr (.var rfl) (.var rfl))
  have kr := kq.arr kq
  have kh := kr.arr (kr.arr kq)
  let ctx := receive :: seed :: proper :: composition :: g
  have w : HasType d ctx (.var 3) composition := .var rfl compositionKind
  have x : HasType d ctx (.var 1) seed := .var rfl kr
  have forward : HasType d ctx (.var 3)
      (.arr (.arr proper seed) (.arr (.arr seed proper) (.arr seed seed))) :=
    .inst (.inst (.inst w kr) kq) kr
  have backward : HasType d ctx (.var 3)
      (.arr (.arr (.arr proper seed) seed) (.arr (.arr seed (.arr proper seed)) (.arr seed seed))) :=
    .inst (.inst (.inst w kr) (kq.arr kr)) kr
  have push {t} (kt : HasKind d t .star) :
      HasType d ctx Term.kestrel (.arr t (.arr proper t)) := .lam kt (.lam kq (.var rfl kt))
  have peel {t} (kt : HasKind d t .star) :
      HasType d ctx (.lam (.app (.var 0) (.var 3))) (.arr (.arr proper t) t) :=
    .lam (kq.arr kt) (.app (.var rfl (kq.arr kt)) (.var rfl kq))
  exact .lam compositionKind (.lam kq (.lam kr (.lam kh (.app
    (.app (.var rfl kh) (.app (.app (.app forward (push kq)) (peel kq)) x))
    (.app (.app (.app backward (peel kr)) (push kr)) x)))))

private theorem suppliedTarget : HasType [] [zeroScheme] suppliedWord composition := by
  apply HasType.gen
  apply HasType.gen
  apply HasType.gen
  let d := [Kind.star, .star, .star]
  let a := Ty.var 2
  let b := Ty.var 1
  let c := Ty.var 0
  have ka : HasKind d a .star := .var rfl
  have kb : HasKind d b .star := .var rfl
  have kc : HasKind d c .star := .var rfl
  let ctx := [a,Ty.arr a b,Ty.arr b c,zeroScheme]
  have n : HasType d ctx (.var 3) zeroScheme := .var rfl zeroKind
  have p : HasType d ctx (.var 2) (.arr b c) := .var rfl (kb.arr kc)
  have l : HasType d ctx (.var 1) (.arr a b) := .var rfl (ka.arr kb)
  have np : HasType d ctx (.var 3) (.arr (.arr b c) (.arr b b)) :=
    .inst (.inst n (kb.arr kc)) kb
  have nl : HasType d ctx (.var 3) (.arr (.arr a b) (.arr b b)) :=
    .inst (.inst n (ka.arr kb)) kb
  exact .lam (kb.arr kc) (.lam (ka.arr kb) (.lam ka (.app p
    (.app (.app np p) (.app (.app nl l) (.app l (.var rfl ka)))))))

theorem candidateTarget : HasType [] [] candidate (.arr zeroScheme targetOut) :=
  .lam zeroKind (.app clientTarget suppliedTarget)

theorem appliedToZero : HasType [] [] (.app candidate (.lam (.lam (.var 0)))) targetOut :=
  .app candidateTarget zeroSupplier

/-- A finite two-sided window; each step moves one marker between the axes. -/
private abbrev familyKind := Kind.arr .star (.arr .star .star)
private abbrev pair (c u v : Ty) := Ty.app (.app c u) v
private abbrev next (u : Ty) := Ty.arr proper u
private abbrev one := next proper
private abbrev two := next one
private abbrev three := next two
private abbrev four := next three
private abbrev cell (u v : Ty) := pair (.var 0) u v
private abbrev before := pair (.var 2) (next (.var 1)) (.var 0)
private abbrev after := pair (.var 2) (.var 1) (next (.var 0))
private abbrev plus := Ty.all .star (.all .star (.arr before after))
private abbrev minus := Ty.all .star (.all .star (.arr after before))
private abbrev window := Ty.all familyKind
  (.arr plus (.arr minus (.arr (cell two two) (cell two two))))

private abbrev atFirst := Ty.abs .star (.abs .star (.var 1))
private abbrev atSecond := Ty.abs .star (.abs .star (.var 0))
private abbrev prepend (i : Nat) := Ty.all .star (.all .star (.arr (.var i) (next (.var i))))
private abbrev removeOne (i : Nat) := Ty.all .star (.all .star (.arr (next (.var i)) (.var i)))
private abbrev oriented (p l : Ty) := Ty.arr p (.arr l (.arr two two))

-- All constructor expressions in these conversion and kinding goals are explicit.
local macro "kinding" : tactic => `(tactic|
  repeat' first | exact HasKind.var rfl | apply HasKind.arr | apply HasKind.all |
    apply HasKind.abs | apply HasKind.app)
local macro "projections" : tactic => `(tactic|
  repeat' first | exact Conv.refl | exact Conv.trans (Conv.app Conv.beta Conv.refl) Conv.beta |
    apply Conv.arr | apply Conv.all)

private theorem forwardWindow (w : HasType d g t window) :
    HasType d g t (oriented (prepend 0) (removeOne 0)) := by
  refine .conv (.inst w (a := atSecond) (by kinding)) ?_ (by kinding)
  projections

private theorem reverseWindow (w : HasType d g t window) :
    HasType d g t (oriented (removeOne 1) (prepend 1)) := by
  refine .conv (.inst w (a := atFirst) (by kinding)) ?_ (by kinding)
  projections

private abbrev observeTwo := Ty.arr two (.arr two proper)
private abbrev outTwo := Ty.arr proper (.arr two (.arr observeTwo proper))

private theorem clientWindow : HasType [] g client (.arr window outTwo) := by
  have kw : HasKind [] window .star := by kinding
  have kq : HasKind [] proper .star := by kinding
  have kt : HasKind [] two .star := by kinding
  have kh : HasKind [] observeTwo .star := by kinding
  let ctx := observeTwo :: two :: proper :: window :: g
  have w : HasType [] ctx (.var 3) window := .var rfl kw
  have x : HasType [] ctx (.var 1) two := .var rfl kt
  have push (i : Nat) (ki : HasKind [.star,.star] (.var i) .star) :
      HasType [] ctx Term.kestrel (prepend i) :=
    .gen (.gen (.lam ki (.lam (by kinding) (.var rfl ki))))
  have peel (i : Nat) (ki : HasKind [.star,.star] (.var i) .star) :
      HasType [] ctx (.lam (.app (.var 0) (.var 3))) (removeOne i) :=
    .gen (.gen (.lam (.arr (by kinding) ki)
      (.app (.var rfl (.arr (by kinding) ki)) (.var rfl (by kinding)))))
  exact .lam kw (.lam kq (.lam kt (.lam kh (.app
    (.app (.var rfl kh) (.app (.app (.app (forwardWindow w) (push 0 (.var rfl))) (peel 0 (.var rfl))) x))
    (.app (.app (.app (reverseWindow w) (peel 1 (.var rfl))) (push 1 (.var rfl))) x)))))

private theorem identityWord : HasType [] [proper] suppliedWord window := by
  apply HasType.gen
  let d := [familyKind]
  have kp : HasKind d plus .star := by kinding
  have kl : HasKind d minus .star := by kinding
  have ks : HasKind d (cell two two) .star := by kinding
  let ctx := [cell two two, minus, plus, proper]
  have p : HasType d ctx (.var 2) plus := .var rfl kp
  have l : HasType d ctx (.var 1) minus := .var rfl kl
  have n : HasType d ctx (.var 3) proper := .var rfl (by kinding)
  have np : HasType d ctx (.app (.var 3) (.var 2)) plus := .app (.inst n kp) p
  have nl : HasType d ctx (.app (.var 3) (.var 1)) minus := .app (.inst n kl) l
  have l1 : HasType d ctx (.var 1) (.arr (cell two two) (cell three one)) :=
    .inst (.inst l (a := two) (by kinding)) (a := one) (by kinding)
  have l2 : HasType d ctx (.app (.var 3) (.var 1)) (.arr (cell three one) (cell four proper)) :=
    .inst (.inst nl (a := three) (by kinding)) (a := proper) (by kinding)
  have p1 : HasType d ctx (.app (.var 3) (.var 2)) (.arr (cell four proper) (cell three one)) :=
    .inst (.inst np (a := three) (by kinding)) (a := proper) (by kinding)
  have p2 : HasType d ctx (.var 2) (.arr (cell three one) (cell two two)) :=
    .inst (.inst p (a := two) (by kinding)) (a := one) (by kinding)
  exact .lam kp (.lam kl (.lam ks (.app p2 (.app p1 (.app l2 (.app l1 (.var rfl ks)))))))

theorem candidateAtIdentity : HasType [] [] candidate (.arr proper outTwo) :=
  .lam (by kinding) (.app clientWindow identityWord)

theorem appliedToIdentity : HasType [] [] (.app candidate Term.identity) outTwo :=
  .app candidateAtIdentity Omega.polymorphicIdentity

end Target
end Problem5.Work.Q005Stream
