import Problem5.Work.Q104SeedSubterms
import Problem5.Work.Q104WordNormal

namespace Problem5.Work.Q104WordSpectrum

open Omega
open Q013 (renameTerm Beta)
open Q103JointFamily (Calls)
open Q104SeedSubterms (Contains)
open Q104RigidReserve (SeedShape probe)
open Q104WordNormal (applyMany nest action Wzero Werase)
open Q055PushPeel (wordTy scheme supplied D)
open Q001Basis (Steps)

private theorem seedMany (i : Nat) (a : Term) (u : Nat) : Calls i u (applyMany (.var i) a u) := by
  induction u with
  | zero => exact .start
  | succ _ ih => exact .arg ih

private theorem shapeRename (h : SeedShape i u v m) (r : Nat → Nat) :
    SeedShape (r i) u v (renameTerm r m) := by
  induction h generalizing r with
  | seed c => exact .seed (Q104SeedSubterms.callsRen c r)
  | binder _ ih => exact .binder (ih (upRen r))

private theorem actionShape (i u v : Nat) (a : Term) : SeedShape i u v (action a (.var i) u v) := by
  induction v with
  | zero => exact .seed (seedMany i a u)
  | succ _ ih => exact .binder (shapeRename ih Nat.succ)

/-- Every closed ordinary word has uniform operational counts and either
    no rigid-tail typing or exactly one upwards-closed diagonal of them. -/
theorem wordSpectrum (typed : Q031FixedObserver.SimplyTyped [] w wordTy) :
    ∃ u v, (∀ a x, Steps (.app (.app (supplied w) a) x) (action a x u v)) ∧
      ((∀ s t, ¬ HasType [] [] (supplied w) (.arr D (scheme ⟨s,t⟩))) ∨
       ∃ c, ∀ s t, HasType [] [] (supplied w) (.arr D (scheme ⟨s,t⟩)) ↔
          ∃ b, c ≤ b ∧ s = u+b ∧ t = v+b) := by
  obtain ⟨u,v,path⟩ := Q104WordNormal.uniformAction typed
  exact ⟨u,v,path,Q104RigidReserve.spectrum (path (.var 1) (.var 0)) (actionShape 0 u v _)⟩

private theorem erasedReturn : Steps (probe (supplied Werase)) (.var 0) :=
  .next (.left Beta.root) (.next (.left (.left Beta.root)) (.next (.left Beta.root)
    (.next Beta.root (.next Beta.root .refl))))

/-- Before erasure, reduce only the inner peel. The resulting subterm is x a. -/
private theorem erasedDemand : ∃ n, Steps (probe (supplied Werase)) n ∧ Contains 0 1 n := by
  refine ⟨_,.next (.left Beta.root) (.next (.left (.left Beta.root)) (.next (.left Beta.root)
    (.next Beta.root (.next (.right (.right Beta.root)) .refl)))),?_⟩
  exact .arg (.arg (.here (.arg .start)))

/-- The erased program returns its seed and needs exactly one spare layer.
    Every larger diagonal typing is already available in strict System F. -/
theorem erasedSpectrum (s t : Nat) :
    HasType [] [] (supplied Werase) (.arr D (scheme ⟨s,t⟩)) ↔ s = t ∧ 1 ≤ s := by
  constructor
  · intro hit
    obtain ⟨b,hs,ht⟩ := Q104RigidReserve.necessaryReserve hit erasedReturn (.seed (.start (i := 0)))
    obtain ⟨_,path,contains⟩ := erasedDemand
    exact ⟨by omega,Q104SeedSubterms.probeBound hit path contains⟩
  · rintro ⟨rfl,lo⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    have ht := Q043ConsumerSets.embed (Q055PushPeel.discardTarget [false,true] s)
    change HasType [] [] (supplied Werase) (.arr D (scheme ⟨1+s,1+s⟩)) at ht
    simpa only [Nat.add_comm 1 s] using ht

end Problem5.Work.Q104WordSpectrum
