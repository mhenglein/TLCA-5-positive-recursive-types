import Problem5.Work.Q103JointFamily
import Problem5.Work.Q103JointOperations

namespace Problem5.Work.Q103JointFamilyObstruction

open Omega Q103JointFamily Q103JointOperations
open Q055PushPeel (D peel)
open Q025UniversalDomains (bottom bottomKind)

private theorem stem (n : Nat) : Calls 0 n (peelSpine n) := by
  induction n with
  | zero => exact .start
  | succ n ih => exact .arg ih

/-- An arbitrary finite kind environment and different ambient term contexts
    for the two actions still exclude a common total family. -/
theorem noJointIn (hp : HasKind d p (.arr k .star))
    (hf : HasKind d f (.arr k k)) (hg : HasKind d g (.arr k k))
    (goodPush : Q015Reduction.Good d gp) (goodPeel : Q015Reduction.Good d (a :: gl)) :
    ¬ (HasType d gp Term.kestrel (step k p f) ∧ HasType d (a :: gl) peel (step k p g)) := by
  rintro ⟨push,pop⟩
  let t := Ty.app (p.rename Nat.succ) (.var 0)
  have kt : HasKind (k :: d) t .star :=
    .app (Q001Basis.kindRen (r := Nat.succ) hp (fun _ _ h => by simpa using h)) (.var rfl)
  obtain ⟨n,limits⟩ := declarationDichotomy kt
  rcases limits with call | lambdas
  · have hit := peelSpineIn hp hg pop goodPeel (n+1)
    have impossible := call (g := t :: (a :: gl).map (Ty.rename Nat.succ))
      (i := 0) rfl (stem (n+1)) hit
    omega
  · let x := iterTy (f.rename Nat.succ) (.var 0) (n+1)
    let s : Nat → Ty
      | 0 => x
      | i+1 => .var (i+1)
    have eq : t.subst s = .app (p.rename Nat.succ) x := by
      simp only [t,Ty.subst,Q006Confluence.tySR,s,Q023Normalization.substVarRename]
    have hit := pushTowerIn hp hf push goodPush (n+1)
    have impossible := lambdas s (eq ▸ hit :
      HasType (k :: d) (t :: gp.map (Ty.rename Nat.succ)) (pushTower (n+1)) (t.subst s))
    rw [pushTowerLeading] at impossible
    omega

/-- The original observer uses the fixed, closed element type D. -/
theorem noJoint (hp : HasKind [] p (.arr k .star))
    (hf : HasKind [] f (.arr k k)) (hg : HasKind [] g (.arr k k)) :
    ¬ (HasType [] [] Term.kestrel (step k p f) ∧ HasType [] [D] peel (step k p g)) :=
  noJointIn hp hf hg (by simp [Q015Reduction.Good])
    (Q015Reduction.goodConsFull (.all (.arr (.var rfl) (.var rfl))) (by simp [Q015Reduction.Good]))

private abbrev idF := Ty.abs .star (.var 0)
private abbrev pushF := Q053IndexedClients.push D
private abbrev emptyF := Ty.abs .star bottom
private theorem dKind : HasKind d D .star := .all (.arr (.var rfl) (.var rfl))
private theorem idKind : HasKind d idF Q010.unary := .abs (.var rfl)
private theorem addKind : HasKind d pushF Q010.unary := .abs (.arr dKind (.var rfl))
private theorem emptyKind : HasKind d emptyF Q010.unary := .abs bottomKind

/-- Each operation alone has a total action at every proper index. -/
theorem separateControls :
    HasType [] [] Term.kestrel (step .star idF pushF) ∧
    HasType [] [D] peel (step .star emptyF idF) := by
  have k : HasType [] [] Term.kestrel (Q053IndexedClients.supplier D) :=
    Q053IndexedClients.kestrelSupplier dKind
  have left : Conv (step .star idF pushF) (Q053IndexedClients.supplier D) :=
    .all (.arr .beta (.trans .beta .beta))
  have kr : HasKind [] (step .star idF pushF) .star :=
    .all (.arr (.app idKind (.var rfl)) (.app idKind (.app addKind (.var rfl))))
  have zero : HasType [] [D] peel (.all .star (.arr bottom bottom)) := by
    apply HasType.gen
    apply HasType.lam bottomKind
    have r : HasType [.star] [bottom,D] (.var 0) bottom := .var rfl bottomKind
    have fn : HasType [.star] [bottom,D] (.var 0) (.arr D bottom) := r.inst (.arr dKind bottomKind)
    exact .app fn (.var rfl dKind)
  have right : Conv (step .star emptyF idF) (.all .star (.arr bottom bottom)) :=
    .all (.arr .beta .beta)
  have kz : HasKind [] (step .star emptyF idF) .star :=
    .all (.arr (.app emptyKind (.var rfl)) (.app emptyKind (.app idKind (.var rfl))))
  exact ⟨k.conv left.sym kr,zero.conv right.sym kz⟩

end Problem5.Work.Q103JointFamilyObstruction
