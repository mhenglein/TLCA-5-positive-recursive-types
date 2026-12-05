import Problem5.Work.Q068NormalSupplierUse

namespace Problem5.Work.Q068NormalSupplierCalls

open Omega Q068NormalSupplier Q068NormalSupplierUse
open Q048OpenTails (packageTy)

/-- The side and seed are fixed raw terms. The same supplier is called at each step. -/
def repeatCalls (f side seed : Term) : Nat → Term
  | 0 => seed
  | n+1 => .app (.app f (repeatCalls f side seed n)) side

/-- A two-argument supplier retaining its first head can be called any number
    of times from one declaration, consuming m ranks at each nested call. -/
theorem repeated (fTyped : HasType d g f (scheme D m 1 2 [])) (fits : m ≤ D)
    (sideTyped : HasType d g side (packageTy q)) (n p : Nat)
    (seedTyped : HasType d g seed (packageTy (D+n*m+p))) :
    HasType d g (repeatCalls f side seed n) (packageTy (D+p)) := by
  induction n generalizing p with
  | zero => simpa [repeatCalls] using seedTyped
  | succ n ih =>
    have inner := ih (p+m) (by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seedTyped)
    let qs := [(q,side),(D+(p+m),repeatCalls f side seed n)]
    have support : ∀ arg ∈ qs, HasType d g arg.2 (packageTy arg.1) := by
      intro arg hit
      rcases List.mem_cons.mp hit with rfl | hit
      · exact sideTyped
      · obtain rfl := List.mem_singleton.mp hit
        exact inner
    have step := applyPackages qs (j := 1) (by change 1 < 2; decide) fTyped support
    change HasType d g (repeatCalls f side seed (n+1)) (packageTy (D-m + (D+(p+m)-D))) at step
    rwa [show D-m + (D+(p+m)-D) = D+p by omega] at step

/-- λx y. x (λz.z y) (y x), with both an internal binder and a nonempty
    neutral argument referencing the two supplied values. -/
def sampleBody : Term := .app (.app (.var 1) (.lam (.app (.var 0) (.var 1))))
  (.app (.var 0) (.var 1))
def sample := Q001Basis.closeTerm 2 sampleBody

theorem sampleTyped : HasType d [] sample (scheme 2 2 1 2 []) := by
  apply supplierScheme (b := sampleBody)
  · simp [sampleBody,Q029NormalSpine.Normal]
  · intro b eq; cases eq
  · simp [Q001Basis.InScope,sampleBody]
  · decide

/-- The unreduced closed client binds the supplier only once. Input types of
    the side and seed may be uninhabited in the empty term context. -/
theorem closedClient (n p q : Nat) :
    HasType [] [] (.lam (.lam (.app (.lam (repeatCalls (.var 0) (.var 1) (.var 2) n)) sample)))
      (.arr (packageTy (2+n*2+p)) (.arr (packageTy q) (packageTy (2+p)))) := by
  have pk (r : Nat) : HasKind [] (packageTy r) .star :=
    Q043ConsumerSets.kindOf (Q048OpenTails.properPackage r)
  apply HasType.lam (pk _)
  apply HasType.lam (pk _)
  have typed := sampleTyped (d := [])
  have kf := Q012.resultKind typed
  apply HasType.app (a := scheme 2 2 1 2 [])
  · apply HasType.lam kf
    exact repeated (.var rfl kf) (by decide) (.var rfl (pk q)) n p (.var rfl (pk _))
  · exact Q001Basis.restrictTerm typed (n := 0) (by simp [sample,Q001Basis.closeTerm,Q001Basis.InScope,sampleBody]) (fun _ h => by omega)

/-- In the valid open context α:*, y:α, no choice of unary suffix
    lets y supply even one input slot. This tests the open-context premise. -/
theorem rigidCapture (r : Nat) (F : Ty) :
    ¬ HasType [.star] [.var 0] (.var 0) (pack (r+1) F) := by
  intro packed
  have first := IdentitySpectrum.freshUniversal packed
  have second := IdentitySpectrum.freshUniversal first
  have entry : ((([Ty.var 0].map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ))[0]?) = some (.var 2) := rfl
  have rigid := Q017IdentityTypes.neutralNoUniversal (Q017IdentityTypes.Neutral.var 2)
  obtain ⟨ks,cv⟩ := (Q017IdentityTypes.rigidVariable entry (.var rfl) (Q012.resultKind second) rigid).1 second
  cases ks with
  | cons => exact Q006Confluence.arrNotAll cv
  | nil =>
    obtain ⟨_,_,bad,_,_⟩ := Q020Spine.normalArrView Q020Spine.BetaNormal.var cv.sym
    cases bad

end Problem5.Work.Q068NormalSupplierCalls
