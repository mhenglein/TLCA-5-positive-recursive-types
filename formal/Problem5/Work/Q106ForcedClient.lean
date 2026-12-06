import Problem5.Work.Q104WordNormal

namespace Problem5.Work.Q106ForcedClient

open Problem5
open Omega
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)
open Q055PushPeel

/-! A small ordinary client whose two supplied endomorphisms are used in one
    connected application spine.  The first theorem below is deliberately
    source-side: it records the unification forced by every ordinary typing,
    independently of any chosen result type. -/

abbrev o := SimpleTy.atom 0
abbrev endo := SimpleTy.arr o o
abbrev wordTy := SimpleTy.arr endo (.arr endo endo)

def forcedClient : Term :=
  .lam (.lam (.lam
    (.app (.var 1) (.app (.var 1)
      (.app (.var 2) (.app (.var 2) (.var 0)))))))

def suppliedClient : Term := Q055PushPeel.supplied forcedClient

private theorem lamInv {g : List SimpleTy} {m : Term} {a : SimpleTy}
    (h : SimplyTyped g (.lam m) a) :
    ∃ b c, a = .arr b c ∧ SimplyTyped (b :: g) m c := by
  cases h with
  | lam body => exact ⟨_, _, rfl, body⟩

private theorem appInv {g : List SimpleTy} {f u : Term} {a : SimpleTy}
    (h : SimplyTyped g (.app f u) a) :
    ∃ b, SimplyTyped g f (.arr b a) ∧ SimplyTyped g u b := by
  cases h with
  | app fn arg => exact ⟨_, fn, arg⟩

private theorem varInv {g : List SimpleTy} {i : Nat} {a : SimpleTy}
    (h : SimplyTyped g (.var i) a) : g[i]? = some a := by
  cases h with
  | var loc => exact loc

theorem forcedRoles {i j m n : Nat} {τ : SimpleTy}
    (typed : SimplyTyped [] forcedClient
      (.arr (.arr (.atom i) (.atom j))
        (.arr (.arr (.atom m) (.atom n)) τ))) :
    i = j ∧ i = m ∧ i = n := by
  simp only [forcedClient] at typed
  obtain ⟨p, pRest, eq1, h1⟩ := lamInv typed
  obtain ⟨l, lRest, eq2, h2⟩ := lamInv h1
  obtain ⟨x, bodyTy, eq3, h3⟩ := lamInv h2
  obtain ⟨lIn, hL, hXX⟩ := appInv h3
  obtain ⟨lIn2, hL2, hPXX⟩ := appInv hXX
  obtain ⟨pIn, hP, hPX⟩ := appInv hPXX
  obtain ⟨pIn2, hP2, hX⟩ := appInv hPX
  have hl : l = .arr lIn bodyTy := by
    simpa using (varInv hL)
  have hl' : l = .arr lIn2 lIn := by
    simpa using (varInv hL2)
  have hp : p = .arr pIn lIn2 := by
    simpa using (varInv hP)
  have hp' : p = .arr pIn2 pIn := by
    simpa using (varInv hP2)
  have hx : x = pIn2 := by
    simpa using (varInv hX)
  have pEq : p = .arr (.atom i) (.atom j) := by
    cases eq1
    rfl
  have lEq : l = .arr (.atom m) (.atom n) := by
    cases eq1
    cases eq2
    rfl
  have pSource : SimpleTy.arr (SimpleTy.atom i) (SimpleTy.atom j) =
      SimpleTy.arr bodyTy bodyTy := by simp_all
  have lSource : SimpleTy.arr (SimpleTy.atom m) (SimpleTy.atom n) =
      SimpleTy.arr bodyTy bodyTy := by simp_all
  have pi : SimpleTy.atom i = bodyTy := by injection pSource
  have pj : SimpleTy.atom j = bodyTy := by injection pSource
  have pm : SimpleTy.atom m = bodyTy := by injection lSource
  have pn : SimpleTy.atom n = bodyTy := by injection lSource
  have hij : SimpleTy.atom i = SimpleTy.atom j := pi.trans pj.symm
  have him : SimpleTy.atom i = SimpleTy.atom m := pi.trans pm.symm
  have hin : SimpleTy.atom i = SimpleTy.atom n := pi.trans pn.symm
  exact ⟨by simpa using hij, by simpa using him, by simpa using hin⟩

theorem forcedOrdinary : SimplyTyped [] forcedClient wordTy := by
  apply SimplyTyped.lam
  apply SimplyTyped.lam
  apply SimplyTyped.lam
  exact .app (.var rfl) (.app (.var rfl)
    (.app (.var rfl) (.app (.var rfl) (.var rfl))))

private theorem forcedAsWord : forcedClient =
    .lam (.lam (.lam (wordBody [true, true, false, false]))) := by
  rfl

theorem forcedOmega : Omega.Typable suppliedClient := by
  rw [suppliedClient, forcedAsWord]
  refine ⟨[], [], .arr D (scheme ⟨0, 0⟩), by simp, ?_⟩
  have eff : wordEffect [true, true, false, false] = ⟨0, 0⟩ := by
    rfl
  simpa [eff] using Q043ConsumerSets.embed
    (Q055PushPeel.literalWordAt [true, true, false, false] 0)

theorem forcedPositive : Positive.Typable suppliedClient := by
  exact ⟨[], _, by simp, Q055PushPeel.positive forcedOrdinary⟩

end Problem5.Work.Q106ForcedClient
