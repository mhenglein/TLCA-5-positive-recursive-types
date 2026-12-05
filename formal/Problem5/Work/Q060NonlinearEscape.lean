import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q060NonlinearEscape

open Problem5
open Problem5.Positive
open Problem5.Omega

/-! A distinct boundary candidate for #52.

    H = λk p a h.
      (λx. h (x a) (x a))
        ((λy. h (k y) (k y)) p)

    Both redex binders are nonlinear.  The argument of the outer redex is
    itself a nonlinear redex using the higher-order supplied h.  The source
    uses the stream endomorphism k : R → R, while the target can give k the
    ordinary K scheme and h the binary duplicator scheme. -/

def candidate : Term :=
  .lam (.lam (.lam (.lam
    (.app
      (.lam (.app (.app (.var 1) (.app (.var 0) (.var 2)))
        (.app (.var 0) (.var 2))))
      (.app (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0)))
        (.app (.var 4) (.var 0)))) (.var 2))))))

abbrev atom : Positive.Ty := .var 0
abbrev stream : Positive.Ty := .mu (.arr (.var 1) (.var 0))
abbrev endo : Positive.Ty := .arr stream stream
abbrev binary : Positive.Ty := .arr stream (.arr stream stream)

theorem sourcePositive : Positive.HasType [] candidate
    (.arr endo (.arr stream (.arr atom (.arr binary stream)))) := by
  let g := [binary, atom, stream, endo]
  have k : Positive.HasType g (.var 3) endo := .var rfl rfl
  have p : Positive.HasType g (.var 2) stream := .var rfl rfl
  have a : Positive.HasType g (.var 1) atom := .var rfl rfl
  have h : Positive.HasType g (.var 0) binary := .var rfl rfl
  have hInner : Positive.HasType [stream,binary,atom,stream,endo]
      (.app (.app (.var 1) (.app (.var 4) (.var 0)))
        (.app (.var 4) (.var 0))) stream := by
    exact .app (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))
      (.app (.var rfl rfl) (.var rfl rfl))
  have inner : Positive.HasType [binary,atom,stream,endo]
      (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0)))
        (.app (.var 4) (.var 0)))) (.arr stream stream) := by
    exact .lam rfl hInner
  have u : Positive.HasType [binary,atom,stream,endo]
      (.app (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0)))
        (.app (.var 4) (.var 0)))) (.var 2)) stream := by
    exact .app inner p
  have x : Positive.HasType [stream,binary,atom,stream,endo]
      (.var 0) stream := .var rfl rfl
  have xAt : Positive.HasType [stream,binary,atom,stream,endo]
      (.app (.var 0) (.var 2)) stream := by
    exact .app (.unfold x) (.var (i := 2) rfl rfl)
  have b : Positive.HasType [stream,binary,atom,stream,endo]
      (.app (.app (.var 1) (.app (.var 0) (.var 2)))
        (.app (.var 0) (.var 2))) stream := by
    have hAt : Positive.HasType [stream,binary,atom,stream,endo]
        (.var 1) binary := .var rfl rfl
    exact .app (.app hAt xAt) xAt
  have outer : Positive.HasType [binary,atom,stream,endo]
      (.lam (.app (.app (.var 1) (.app (.var 0) (.var 2)))
        (.app (.var 0) (.var 2)))) (.arr stream stream) := by
    exact .lam rfl b
  have body : Positive.HasType [binary,atom,stream,endo]
      (.app (.lam (.app (.app (.var 1) (.app (.var 0) (.var 2)))
        (.app (.var 0) (.var 2))))
        (.app (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0)))
          (.app (.var 4) (.var 0)))) (.var 2))) stream :=
    .app outer u
  exact .lam rfl (.lam rfl (.lam rfl (.lam rfl body)))

abbrev pTy : Omega.Ty := .all .star (.arr (.var 0) (.var 0))
abbrev kTy : Omega.Ty := .all .star (.all .star
  (.arr (.var 1) (.arr (.var 0) (.var 1))))
abbrev hTy : Omega.Ty := .all .star (.arr (.var 0) (.arr (.var 0) (.var 0)))

private theorem kp : Q043ConsumerSets.Proper [] pTy := .all (.arr (.var rfl) (.var rfl))
private theorem kk : Q043ConsumerSets.Proper [] kTy :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))
private theorem kh : Q043ConsumerSets.Proper [] hTy :=
  .all (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))

theorem systemFEscape : Q043ConsumerSets.SystemF [] [] (.app candidate Term.kestrel)
    (.arr pTy (.arr pTy (.arr hTy pTy))) := by
  have k : Q043ConsumerSets.SystemF [] [] Term.kestrel kTy :=
    .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))
  have body : Q043ConsumerSets.SystemF [] [hTy,pTy,pTy,kTy]
      (.app
        (.lam (.app (.app (.var 1) (.app (.var 0) (.var 2)))
          (.app (.var 0) (.var 2))))
        (.app (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0)))
          (.app (.var 4) (.var 0)))) (.var 2))) pTy := by
    have kInner : Q043ConsumerSets.SystemF [] [pTy,hTy,pTy,pTy,kTy] (.var 4)
        (.arr pTy (.arr pTy pTy)) := by
      exact .inst (.inst (.var (i := 4) rfl kk) kp) kp
    have hInnerAt : Q043ConsumerSets.SystemF [] [pTy,hTy,pTy,pTy,kTy] (.var 1)
        (.arr (.arr pTy pTy) (.arr (.arr pTy pTy) (.arr pTy pTy))) := by
      exact .inst (.var (i := 1) rfl kh) (.arr kp kp)
    have innerBody : Q043ConsumerSets.SystemF [] [pTy,hTy,pTy,pTy,kTy]
        (.app (.app (.var 1) (.app (.var 4) (.var 0)))
          (.app (.var 4) (.var 0))) (.arr pTy pTy) := by
      exact .app (.app hInnerAt
          (.app kInner (.var rfl kp)))
        (.app kInner (.var rfl kp))
    have inner : Q043ConsumerSets.SystemF [] [hTy,pTy,pTy,kTy]
        (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0)))
          (.app (.var 4) (.var 0)))) (.arr pTy (.arr pTy pTy)) := by
      exact .lam kp innerBody
    have u : Q043ConsumerSets.SystemF [] [hTy,pTy,pTy,kTy]
        (.app (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0)))
          (.app (.var 4) (.var 0)))) (.var 2)) (.arr pTy pTy) := by
      exact .app inner (.var rfl kp)
    have xBody : Q043ConsumerSets.SystemF [] [.arr pTy pTy,hTy,pTy,pTy,kTy]
        (.app (.app (.var 1) (.app (.var 0) (.var 2)))
          (.app (.var 0) (.var 2))) pTy := by
      have xVar : Q043ConsumerSets.SystemF [] [.arr pTy pTy,hTy,pTy,pTy,kTy]
          (.var 0) (.arr pTy pTy) := .var rfl (.arr kp kp)
      have xAt : Q043ConsumerSets.SystemF [] [.arr pTy pTy,hTy,pTy,pTy,kTy]
          (.app (.var 0) (.var 2)) pTy :=
        .app xVar (.var (i := 2) rfl kp)
      have hAt : Q043ConsumerSets.SystemF [] [.arr pTy pTy,hTy,pTy,pTy,kTy] (.var 1)
          (.arr pTy (.arr pTy pTy)) :=
        .inst (.var (i := 1) rfl kh) kp
      exact .app (.app hAt xAt) xAt
    have outer : Q043ConsumerSets.SystemF [] [hTy,pTy,pTy,kTy]
        (.lam (.app (.app (.var 1) (.app (.var 0) (.var 2)))
          (.app (.var 0) (.var 2)))) (.arr (.arr pTy pTy) pTy) :=
      .lam (.arr kp kp) xBody
    exact .app outer u
  have h : Q043ConsumerSets.SystemF [] [] candidate
      (.arr kTy (.arr pTy (.arr pTy (.arr hTy pTy))) ) := by
    exact .lam kk (.lam kp (.lam kp (.lam kh body)))
  exact .app h k

theorem targetEscape : Omega.HasType [] [] (.app candidate Term.kestrel)
    (.arr pTy (.arr pTy (.arr hTy pTy))) := Q043ConsumerSets.embed systemFEscape

end Problem5.Work.Q060NonlinearEscape
