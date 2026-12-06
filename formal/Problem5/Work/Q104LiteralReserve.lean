import Problem5.Work.Q104WordSpectrum

namespace Problem5.Work.Q104LiteralReserve

open Omega
open Q013 (Beta renameTerm substTerm)
open Q001Basis (Steps)
open Q055PushPeel (D wordBody wordEffect discardClient supplied scheme)
open Q104WordNormal (action peelAt)
open Q104RigidReserve (probe)

private abbrev a : Term := .var 1
private abbrev x : Term := .var 0

private def instanceOf (v : Term) : Nat → Term
  | 0 => v
  | i+1 => .var i

private def under (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => renameTerm Nat.succ (σ i)

private def fill (b : Term) : Term :=
  substTerm (instanceOf x) (substTerm (under (instanceOf (peelAt a)))
    (substTerm (under (under (instanceOf Term.kestrel))) b))

private theorem openThree (b : Term) :
    Steps (.app (.app (.app (.lam (.lam (.lam b))) Term.kestrel) (peelAt a)) x) (fill b) :=
  .next (.left (.left Beta.root)) (.next (.left Beta.root) (.next Beta.root .refl))

private def run : List Bool → Term
  | [] => x
  | b :: w => .app (if b then peelAt a else Term.kestrel) (run w)

private theorem fillWord (w : List Bool) : fill (wordBody w) = run w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact congrArg (Term.app _) ih

private theorem runAction (w : List Bool) :
    Steps (run w) (action a x (wordEffect w).take (wordEffect w).give) := by
  induction w with
  | nil => exact .refl
  | cons op w ih =>
    let u := (wordEffect w).take
    let v := (wordEffect w).give
    have inner : Steps (run w) (action a x u v) := ih
    cases op with
    | false =>
      have raw := Q001Basis.appSteps (Q001Basis.Steps.refl (m := Term.kestrel)) inner
      have eq : wordEffect (false::w) = ⟨u,v+1⟩ := by
        simp [wordEffect,Q055PushPeel.Effect.after,u,v,Nat.add_comm]
      rw [eq]
      exact Q001Basis.appendSteps raw (Q104WordNormal.kestrelStep _)
    | true =>
      have raw := Q001Basis.appSteps (Q001Basis.Steps.refl (m := peelAt a)) inner
      have applied := Q001Basis.appendSteps raw (.next (Q104WordNormal.peelStep _ _) .refl)
      cases hv : v with
      | zero =>
        have eq : wordEffect (true::w) = ⟨u+1,0⟩ := by
          change Q055PushPeel.Effect.after ⟨1,0⟩ ⟨u,v⟩ = _
          rw [hv]
          rfl
        rw [eq]
        rw [hv] at applied
        exact Q001Basis.appendSteps applied (Q104WordNormal.actionZeroApp _ _ _)
      | succ v' =>
        have eq : wordEffect (true::w) = ⟨u,v'⟩ := by
          change Q055PushPeel.Effect.after ⟨1,0⟩ ⟨u,v⟩ = _
          rw [hv]
          simp [Q055PushPeel.Effect.after]
        rw [eq]
        rw [hv] at applied
        exact Q001Basis.appendSteps applied (.next (Q104WordNormal.actionSuccApp _ _ _ _) .refl)

def literal (w : List Bool) : Term := .lam (.lam (.lam (wordBody w)))

private theorem literalSimple (w : List Bool) : Q031FixedObserver.SimplyTyped [] (literal w) Q055PushPeel.wordTy := by
  apply Q031FixedObserver.SimplyTyped.lam
  apply Q031FixedObserver.SimplyTyped.lam
  apply Q031FixedObserver.SimplyTyped.lam
  induction w with
  | nil => exact .var rfl
  | cons b w ih => cases b <;> exact .app (.var rfl) ih

private theorem literalAction (w : List Bool) :
    Steps (probe (supplied (literal w))) (action a x (wordEffect w).take (wordEffect w).give) := by
  have enter := Q104WordNormal.suppliedExpand (literalSimple w) a x
  have path := Q001Basis.appendSteps enter (openThree (wordBody w))
  rw [fillWord] at path
  exact Q001Basis.appendSteps path (runAction w)

private theorem beforeErase (w : List Bool) :
    Steps (probe (supplied (discardClient w))) (.app (.lam (.var 1)) (run w)) := by
  have enter := Q104WordNormal.suppliedExpand (Q055PushPeel.discardSimple w) a x
  have path := Q001Basis.appendSteps enter (openThree (.app (.lam (.var 1)) (wordBody w)))
  change Steps _ (.app (.lam (.var 1)) (fill (wordBody w))) at path
  simpa only [fillWord,probe,a,x] using path

/-- This exact converse covers every literal word at every finite Fω kind. -/
theorem literalSpectrum (w : List Bool) (s t : Nat) :
    HasType [] [] (supplied (literal w)) (.arr D (scheme ⟨s,t⟩)) ↔
      ∃ b, s = (wordEffect w).take+b ∧ t = (wordEffect w).give+b := by
  constructor
  · intro hit
    exact Q104RigidReserve.necessaryReserve hit (literalAction w) (Q104WordSpectrum.actionShape 0 _ _ _)
  · rintro ⟨b,rfl,rfl⟩
    exact Q043ConsumerSets.embed (Q055PushPeel.literalWordAt w b)

/-- The raw computation of a discarded word sets the exact least input
    reserve, although every one of these programs returns its unchanged seed. -/
theorem discardedSpectrum (w : List Bool) (s t : Nat) :
    HasType [] [] (supplied (discardClient w)) (.arr D (scheme ⟨s,t⟩)) ↔
      s = t ∧ (wordEffect w).take ≤ s := by
  constructor
  · intro hit
    have before := beforeErase w
    have done : Steps (probe (supplied (discardClient w))) x :=
      Q001Basis.appendSteps before (.next Beta.root .refl)
    obtain ⟨_,hs,ht⟩ := Q104RigidReserve.necessaryReserve hit done (.seed (.start (i := 0)))
    have hidden := Q001Basis.appendSteps before (Q001Basis.appSteps .refl (runAction w))
    have body := Q104SeedSubterms.ofSeedShape (Q104WordSpectrum.actionShape 0 (wordEffect w).take (wordEffect w).give a)
    exact ⟨by omega, Q104SeedSubterms.probeBound hit hidden (.arg body)⟩
  · rintro ⟨rfl,le⟩
    have raw := Q043ConsumerSets.embed (Q055PushPeel.discardTarget w (s-(wordEffect w).take))
    have eq : (wordEffect w).take+(s-(wordEffect w).take) = s := by omega
    simpa only [eq] using raw

theorem everyLeastReserve (n s t : Nat) :
    HasType [] [] (supplied (discardClient (Q055PushPeel.deepWord n))) (.arr D (scheme ⟨s,t⟩))
      ↔ s = t ∧ n ≤ s := by
  simpa only [Q055PushPeel.deepEffect] using discardedSpectrum (Q055PushPeel.deepWord n) s t

end Problem5.Work.Q104LiteralReserve
