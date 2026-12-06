import Problem5.Work.Q055PushPeel
import Problem5.Work.Q039LinearExpansion
import Problem5.Work.Q015Reduction

namespace Problem5.Work.Q103JointOperations

open Omega
open Q013 (Beta renameTerm substTerm)
open Q001Basis (kindRen)
open Q055PushPeel (D peel)
open Q015Reduction (Good goodConsFull genGoodFull subjectReduction typeLiftFull)
open Q039LinearExpansion (weakenRen)
open Q020Spine (leadingLambdas)

/-- Type-level iteration used for the operational spine below. -/
def iterTy (f x : Ty) : Nat → Ty
  | 0 => x
  | n + 1 => .app f (iterTy f x n)

/-- The body of a polymorphic one-step operation. -/
private def stepBody (_k : Kind) (p f : Ty) : Ty :=
  .arr
    (.app (p.rename Nat.succ) (.var 0))
    (.app (p.rename Nat.succ) (.app (f.rename Nat.succ) (.var 0)))

/-- A polymorphic one-step operation on the family `p`. -/
def step (k : Kind) (p f : Ty) : Ty := .all k (stepBody k p f)

/-- The instance of `step` at an index in the surrounding kind context. -/
def stepAt (p f x : Ty) : Ty :=
  .arr (.app p x) (.app p (.app f x))

/-- The left-associated raw term `r a ... a`. -/
def peelSpine : Nat → Term
  | 0 => .var 0
  | n + 1 => .app (peelSpine n) (.var 1)

private def shiftedPeel : Term := renameTerm Nat.succ peel

/-- The beta-normal tower produced by repeatedly applying K. -/
def pushTower : Nat → Term
  | 0 => .var 0
  | n + 1 => .lam (renameTerm Nat.succ (pushTower n))

private def shiftedK : Term := renameTerm Nat.succ Term.kestrel

private theorem leadingRename (m : Term) (r : Nat → Nat) :
    leadingLambdas (renameTerm r m) = leadingLambdas m := by
  induction m generalizing r with
  | var | app => rfl
  | lam _ ih => simp only [renameTerm, leadingLambdas, ih]

theorem pushTowerLeading (n : Nat) : leadingLambdas (pushTower n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pushTower, leadingLambdas, leadingRename, ih]

private theorem dKind : HasKind d D .star := by
  apply HasKind.all
  exact .arr (.var rfl) (.var rfl)

private theorem iterKind (hf : HasKind d f (.arr k k))
    (hx : HasKind d x k) : HasKind d (iterTy f x n) k := by
  induction n with
  | zero => exact hx
  | succ n ih => exact .app hf ih

private theorem stepAtKind (hp : HasKind d p (.arr k .star))
    (hf : HasKind d f (.arr k k)) (hx : HasKind d x k) :
    HasKind d (stepAt p f x) .star := by
  apply HasKind.arr
  · exact .app hp hx
  · exact .app hp (.app hf hx)

private theorem stepInstantiate (x : Ty) :
    instantiate (stepBody k p f |>.rename (upRen Nat.succ)) x =
      stepAt (p.rename Nat.succ) (f.rename Nat.succ) x := by
  simp [stepBody, stepAt, instantiate, Ty.subst, Ty.rename, upRen,
    Q006Confluence.tySR, Q006Confluence.tyRR,
    Q023Normalization.substVarRename, Nat.succ_eq_add_one]

private theorem shiftedPeelShape :
    shiftedPeel = .lam (.app (.var 0) (.var 2)) := by
  rfl

private theorem shiftedPeelBeta (u : Term) :
    Beta (.app shiftedPeel u) (.app u (.var 1)) := by
  rw [shiftedPeelShape]
  exact .root

private theorem shiftedKShape :
    shiftedK = .lam (.lam (.var 1)) := by
  rfl

private theorem shiftedKBeta (u : Term) :
    Beta (.app shiftedK u) (.lam (renameTerm Nat.succ u)) := by
  rw [shiftedKShape]
  exact .root

private theorem freshPeelIn
    (hp : HasKind d p (.arr k .star))
    (hg : HasKind d g (.arr k k))
    (hpeel : HasType d (a :: g₀) peel (step k p g))
    (x : Ty) (hx : HasKind (k :: d) x k) :
    HasType (k :: d)
      (Ty.app (p.rename Nat.succ) (.var 0) ::
        (a :: g₀).map (Ty.rename Nat.succ))
      shiftedPeel (stepAt (p.rename Nat.succ) (g.rename Nat.succ) x) := by
  have lifted := typeLiftFull hpeel k
  have weakened := weakenRen
    (w := Ty.app (p.rename Nat.succ) (.var 0) ::
      (a :: g₀).map (Ty.rename Nat.succ))
    lifted Nat.succ (by
      intro i
      simp)
  have instantiated := weakened.inst hx
  have eq := stepInstantiate (k := k) (p := p) (f := g) x
  exact instantiated.conv (by rw [eq]; exact .refl) (stepAtKind
    (d := k :: d) (p := p.rename Nat.succ) (f := g.rename Nat.succ) (x := x)
    (kindRen hp (r := Nat.succ) (d' := k :: d)
      (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h))
    (kindRen hg (r := Nat.succ) (d' := k :: d)
      (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h)) hx)

private theorem freshPeel
    (hp : HasKind [] p (.arr k .star))
    (hg : HasKind [] g (.arr k k))
    (hpeel : HasType [] [D] peel (step k p g))
    (x : Ty) (hx : HasKind [k] x k) :
    HasType [k]
      [Ty.app (p.rename Nat.succ) (.var 0), D]
      shiftedPeel (stepAt (p.rename Nat.succ) (g.rename Nat.succ) x) := by
  simpa [Q055PushPeel.D, Ty.rename, upRen] using
    (freshPeelIn (d := []) (a := D) (g₀ := []) hp hg hpeel x hx)

theorem peelSpineIn
    (hp : HasKind d p (.arr k .star))
    (hg : HasKind d g (.arr k k))
    (hpeel : HasType d (a :: g₀) peel (step k p g))
    (good : Good d (a :: g₀)) :
    ∀ n, HasType (k :: d)
      (Ty.app (p.rename Nat.succ) (.var 0) ::
        (a :: g₀).map (Ty.rename Nat.succ))
      (peelSpine n)
      (Ty.app (p.rename Nat.succ)
        (iterTy (g.rename Nat.succ) (.var 0) n)) := by
  intro n
  induction n with
  | zero =>
    exact .var rfl (.app (kindRen hp (r := Nat.succ) (d' := k :: d)
      (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h)) (.var rfl))
  | succ n ih =>
    have xk : HasKind (k :: d) (iterTy (g.rename Nat.succ) (.var 0) n) k :=
      iterKind (kindRen hg (r := Nat.succ) (d' := k :: d)
        (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h)) (.var rfl)
    have op := freshPeelIn (d := d) (a := a) (g₀ := g₀)
      hp hg hpeel (iterTy (g.rename Nat.succ) (.var 0) n) xk
    have applied := HasType.app op ih
    have goodLift : Good (k :: d) ((a :: g₀).map (Ty.rename Nat.succ)) :=
      genGoodFull good k
    have goodAll : Good (k :: d)
        (Ty.app (p.rename Nat.succ) (.var 0) ::
          (a :: g₀).map (Ty.rename Nat.succ)) :=
      goodConsFull
        (.app (kindRen hp (r := Nat.succ) (d' := k :: d)
          (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h)) (.var rfl)) goodLift
    have reduced := subjectReduction applied goodAll
      (shiftedPeelBeta (peelSpine n))
    simpa [peelSpine, iterTy] using reduced

theorem peelSpineFresh
    (hp : HasKind [] p (.arr k .star))
    (hg : HasKind [] g (.arr k k))
    (hpeel : HasType [] [D] peel (step k p g)) :
    ∀ n, HasType [k]
      [Ty.app (p.rename Nat.succ) (.var 0), D]
      (peelSpine n)
      (Ty.app (p.rename Nat.succ) (iterTy (g.rename Nat.succ) (.var 0) n)) := by
  intro n
  induction n with
  | zero =>
    exact .var rfl (.app (kindRen hp (r := Nat.succ) (d' := [k])
      (fun _ _ h => by simp at h)) (.var rfl))
  | succ n ih =>
    have xk : HasKind [k] (iterTy (g.rename Nat.succ) (.var 0) n) k :=
      iterKind (kindRen hg (r := Nat.succ) (d' := [k])
        (fun _ _ h => by simp at h)) (.var rfl)
    have op := freshPeel hp hg hpeel
      (iterTy (g.rename Nat.succ) (.var 0) n) xk
    have applied := HasType.app op ih
    have goodD : Good [k] [D] := by
      intro i a h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        cases h
        exact dKind
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil] at h
        cases h
    have good : Good [k]
        [Ty.app (p.rename Nat.succ) (.var 0), D] :=
      goodConsFull
        (.app (kindRen hp (r := Nat.succ) (d' := [k])
          (fun _ _ h => by simp at h)) (.var rfl)) goodD
    have reduced := subjectReduction applied good (shiftedPeelBeta (peelSpine n))
    simpa [peelSpine, iterTy] using reduced

private theorem freshPush
    (hp : HasKind [] p (.arr k .star))
    (hf : HasKind [] f (.arr k k))
    (hpush : HasType [] [] Term.kestrel (step k p f))
    (x : Ty) (hx : HasKind [k] x k) :
    HasType [k]
      [Ty.app (p.rename Nat.succ) (.var 0)]
      shiftedK (stepAt (p.rename Nat.succ) (f.rename Nat.succ) x) := by
  have lifted := typeLiftFull hpush k
  have weakened := weakenRen (w := [Ty.app (p.rename Nat.succ) (.var 0)])
    lifted Nat.succ (by intro i; simp)
  have instantiated := weakened.inst hx
  have eq := stepInstantiate (k := k) (p := p) (f := f) x
  exact instantiated.conv (by rw [eq]; exact .refl) (stepAtKind
    (d := [k]) (p := p.rename Nat.succ) (f := f.rename Nat.succ) (x := x)
    (kindRen hp (r := Nat.succ) (d' := [k]) (fun _ _ h => by simp at h))
    (kindRen hf (r := Nat.succ) (d' := [k]) (fun _ _ h => by simp at h)) hx)

theorem pushTowerFresh
    (hp : HasKind [] p (.arr k .star))
    (hf : HasKind [] f (.arr k k))
    (hpush : HasType [] [] Term.kestrel (step k p f)) :
    ∀ n, HasType [k]
      [Ty.app (p.rename Nat.succ) (.var 0)]
      (pushTower n)
      (Ty.app (p.rename Nat.succ) (iterTy (f.rename Nat.succ) (.var 0) n)) := by
  intro n
  induction n with
  | zero =>
    exact .var rfl (.app (kindRen hp (r := Nat.succ) (d' := [k])
      (fun _ _ h => by simp at h)) (.var rfl))
  | succ n ih =>
    have xk : HasKind [k] (iterTy (f.rename Nat.succ) (.var 0) n) k :=
      iterKind (kindRen hf (r := Nat.succ) (d' := [k])
        (fun _ _ h => by simp at h)) (.var rfl)
    have op := freshPush hp hf hpush
      (iterTy (f.rename Nat.succ) (.var 0) n) xk
    have applied := HasType.app op ih
    have good : Good [k]
        [Ty.app (p.rename Nat.succ) (.var 0)] := by
      intro i a h
      cases i with
      | zero =>
        cases h
        exact .app (kindRen hp (r := Nat.succ) (d' := [k])
          (fun _ _ h => by simp at h)) (.var rfl)
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
    have reduced := subjectReduction applied good (shiftedKBeta (pushTower n))
    simpa [pushTower, iterTy] using reduced

private theorem freshPushIn
    (hp : HasKind d p (.arr k .star))
    (hf : HasKind d f (.arr k k))
    (hpush : HasType d g₀ Term.kestrel (step k p f))
    (x : Ty) (hx : HasKind (k :: d) x k) :
    HasType (k :: d)
      (Ty.app (p.rename Nat.succ) (.var 0) ::
        g₀.map (Ty.rename Nat.succ))
      shiftedK (stepAt (p.rename Nat.succ) (f.rename Nat.succ) x) := by
  have lifted := typeLiftFull hpush k
  have weakened := weakenRen
    (w := Ty.app (p.rename Nat.succ) (.var 0) ::
      g₀.map (Ty.rename Nat.succ))
    lifted Nat.succ (by
      intro i
      simp)
  have instantiated := weakened.inst hx
  have eq := stepInstantiate (k := k) (p := p) (f := f) x
  exact instantiated.conv (by rw [eq]; exact .refl) (stepAtKind
    (d := k :: d) (p := p.rename Nat.succ) (f := f.rename Nat.succ) (x := x)
    (kindRen hp (r := Nat.succ) (d' := k :: d)
      (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h))
    (kindRen hf (r := Nat.succ) (d' := k :: d)
      (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h)) hx)

theorem pushTowerIn
    (hp : HasKind d p (.arr k .star))
    (hf : HasKind d f (.arr k k))
    (hpush : HasType d g₀ Term.kestrel (step k p f))
    (good : Good d g₀) :
    ∀ n, HasType (k :: d)
      (Ty.app (p.rename Nat.succ) (.var 0) ::
        g₀.map (Ty.rename Nat.succ))
      (pushTower n)
      (Ty.app (p.rename Nat.succ)
        (iterTy (f.rename Nat.succ) (.var 0) n)) := by
  intro n
  induction n with
  | zero =>
    exact .var rfl (.app (kindRen hp (r := Nat.succ) (d' := k :: d)
      (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h)) (.var rfl))
  | succ n ih =>
    have xk : HasKind (k :: d) (iterTy (f.rename Nat.succ) (.var 0) n) k :=
      iterKind (kindRen hf (r := Nat.succ) (d' := k :: d)
        (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h)) (.var rfl)
    have op := freshPushIn (d := d) (g₀ := g₀) hp hf hpush
      (iterTy (f.rename Nat.succ) (.var 0) n) xk
    have applied := HasType.app op ih
    have goodLift : Good (k :: d) (g₀.map (Ty.rename Nat.succ)) :=
      genGoodFull good k
    have goodAll : Good (k :: d)
        (Ty.app (p.rename Nat.succ) (.var 0) ::
          g₀.map (Ty.rename Nat.succ)) :=
      goodConsFull
        (.app (kindRen hp (r := Nat.succ) (d' := k :: d)
          (fun _ _ h => by simpa only [List.getElem?_cons_succ] using h)) (.var rfl))
        goodLift
    have reduced := subjectReduction applied goodAll
      (shiftedKBeta (pushTower n))
    simpa [pushTower, iterTy] using reduced

end Problem5.Work.Q103JointOperations
