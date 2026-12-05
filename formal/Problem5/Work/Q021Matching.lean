import Problem5.Work.Q015Reduction
import Problem5.Work.Q019FixedType

namespace Problem5.Work.Q021Matching
open Omega
open Q006Confluence (tyRR tyRS tySR tyIdentity arrInjective allBinderKind allNotArr arrNotAll)
open Q001Basis (kindRen kindSub convSub)

/-- Quantify one constructor shared by the two endpoint patterns. -/
def scheme (k : Kind) (f g : Ty) : Ty :=
  .all k (.arr (.app (f.rename Nat.succ) (.var 0)) (.app (g.rename Nat.succ) (.var 0)))

private theorem shiftSub (t : Ty) (s : Nat → Ty) :
    (t.rename Nat.succ).subst (liftSub s) = (t.subst s).rename Nat.succ := by
  simp only [tyRS, tySR]
  rfl

private theorem shiftRen (t : Ty) (r : Nat → Nat) :
    (t.rename Nat.succ).rename (upRen r) = (t.rename r).rename Nat.succ := by
  simp only [tyRR]
  rfl

private theorem schemeRen (k : Kind) (f g : Ty) (r : Nat → Nat) :
    (scheme k f g).rename r = scheme k (f.rename r) (g.rename r) := by
  simp [scheme,Ty.rename,upRen,shiftRen]

private theorem openScheme (f g x : Ty) :
    instantiate (.arr (.app (f.rename Nat.succ) (.var 0)) (.app (g.rename Nat.succ) (.var 0))) x =
      .arr (.app f x) (.app g x) := by
  simp [instantiate,Ty.subst,tySR,tyIdentity]

private theorem unshift (f x : Ty) : instantiate (f.rename Nat.succ) x = f := by
  simp [instantiate,tySR,tyIdentity]

private theorem schemeKind (hf : HasKind d f (.arr k .star)) (hg : HasKind d g (.arr k .star)) :
    HasKind d (scheme k f g) .star := by
  have lift {t : Ty} (h : HasKind d t (.arr k .star)) :
      HasKind (k::d) (t.rename Nat.succ) (.arr k .star) := kindRen h (fun _ _ e => e)
  exact .all (.arr (.app (lift hf) (.var rfl)) (.app (lift hg) (.var rfl)))

private inductive Image (k : Kind) : List Kind → Ty → Ty → Ty → Prop where
  | orig : Image k d f g (scheme k f g)
  | matchAt (hx : HasKind d x k) : Image k d f g (.arr (.app f x) (.app g x))
  | gen : Image k (j::d) (f.rename Nat.succ) (g.rename Nat.succ) a → Image k d f g (.all j a)
  | conv : Image k d f g a → Conv a b → Image k d f g b

private theorem imageSub (h : Image k d f g a) (s : Nat → Ty)
    (hs : ∀ i j, d[i]? = some j → HasKind d' (s i) j) :
    Image k d' (f.subst s) (g.subst s) (a.subst s) := by
  induction h generalizing d' s with
  | orig =>
    simpa only [scheme,Ty.subst,shiftSub, liftSub] using
      (Image.orig (k := k) (d := d') (f := _) (g := _))
  | matchAt hx => exact .matchAt (kindSub hx hs)
  | conv _ eq ih => exact .conv (ih s hs) (convSub eq s)
  | @gen j d a f g _ ih =>
    apply Image.gen
    rw [← shiftSub f s, ← shiftSub g s]
    apply ih
    intro i z e
    cases i with
    | zero => exact .var e
    | succ i => exact kindRen (hs i z e) (fun _ _ found => found)

private theorem imageInst (h : Image k d f g t) (eq : Conv t (.all j b)) (hx : HasKind d x j) :
    Image k d f g (instantiate b x) := by
  induction h generalizing j b with
  | @orig d f g =>
    obtain ⟨rfl,body⟩ := allBinderKind eq
    have cb := convSub body (fun | 0 => x | n+1 => .var n)
    change Conv (instantiate _ x) (instantiate b x) at cb
    rw [openScheme] at cb
    exact .conv (.matchAt hx) cb
  | matchAt _ => exact False.elim (arrNotAll eq)
  | @gen l d a f g inner _ =>
    obtain ⟨rfl,body⟩ := allBinderKind eq
    let s : Nat → Ty := fun | 0 => x | n+1 => .var n
    have applied := imageSub inner s (d' := d) (by
      intro i z e
      cases i with
      | zero =>
        have hz : l = z := by simpa using e
        cases hz
        exact hx
      | succ i => exact .var e)
    change Image k d (instantiate (f.rename Nat.succ) x) (instantiate (g.rename Nat.succ) x)
      (instantiate a x) at applied
    rw [unshift,unshift] at applied
    exact .conv applied (convSub body s)
  | conv _ prev ih => exact ih (prev.trans eq) hx

private theorem imageOfVar (h : HasType d ctx m t) (subj : m = .var i)
    (atI : ctx[i]? = some (scheme k f g)) : Image k d f g t := by
  induction h generalizing f g with
  | var e _ =>
    cases subj
    rw [atI] at e
    cases e
    exact .orig
  | lam | app => cases subj
  | gen _ ih =>
    exact .gen (ih subj (by simp only [List.getElem?_map, atI, Option.map_some, schemeRen]))
  | inst _ hx ih => exact imageInst (ih subj atI) .refl hx
  | conv _ eq _ ih => exact .conv (ih subj atI) eq

private theorem imageArrow (h : Image k d f g t) (eq : Conv t (.arr a b)) :
    ∃ x, HasKind d x k ∧ Conv (.app f x) a ∧ Conv (.app g x) b := by
  induction h with
  | orig => exact False.elim (allNotArr eq)
  | matchAt hx => exact ⟨_,hx,arrInjective eq⟩
  | gen => exact False.elim (allNotArr eq)
  | conv _ prev ih => exact ih (prev.trans eq)

/-- A single constructor, of the full quantified kind, must solve both equations. -/
theorem sharedMatch (hf : HasKind d f (.arr k .star)) (hg : HasKind d g (.arr k .star))
    (ha : HasKind d a .star) (hb : HasKind d b .star) (entry : ctx[i]? = some (scheme k f g)) :
    HasType d ctx (.var i) (.arr a b) ↔
      ∃ x, HasKind d x k ∧ Conv (.app f x) a ∧ Conv (.app g x) b := by
  constructor
  · intro h
    exact imageArrow (imageOfVar h rfl entry) .refl
  · rintro ⟨x,hx,left,right⟩
    have inst := HasType.inst (HasType.var entry (schemeKind hf hg)) hx
    rw [openScheme] at inst
    exact .conv inst (.arr left right) (.arr ha hb)

private abbrev P := Q019FixedType.P
private abbrev q := Ty.arr P P
private abbrev idCtor := Ty.abs .star (.var 0)
private abbrev endoCtor := Ty.abs .star (.arr (.var 0) (.var 0))
private theorem pk : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
private theorem qk : HasKind d q .star := .arr pk pk
private theorem ik : HasKind d idCtor (.arr .star .star) := .abs (.var rfl)
private theorem ek : HasKind d endoCtor (.arr .star .star) := .abs (.arr (.var rfl) (.var rfl))

/-- Each endpoint can be matched in isolation. No shared constructor matches both. -/
theorem incompatibleMatches :
    (∃ x, HasKind [] x .star ∧ Conv (.app idCtor x) P) ∧
    (∃ x, HasKind [] x .star ∧ Conv (.app endoCtor x) (.arr q q)) ∧
    ¬∃ x, HasKind [] x .star ∧ Conv (.app idCtor x) P ∧ Conv (.app endoCtor x) (.arr q q) := by
  refine ⟨⟨P,pk,.beta⟩,⟨q,qk,.beta⟩,?_⟩
  rintro ⟨x,_,one,two⟩
  have idRed : Conv (.app idCtor x) x := .beta
  have endoRed : Conv (.app endoCtor x) (.arr x x) := .beta
  have xp := idRed.sym.trans one
  have xq := (arrInjective (endoRed.sym.trans two)).1
  exact allNotArr (xp.sym.trans xq)

/-- At a specified arrow, the literal identity can retype a variable from
    that arrow's domain to its codomain, and this is its exact ability. -/
theorem literalArrow (ha : HasKind d a .star) :
    HasType d [] Term.identity (.arr a b) ↔ HasType d [a] (.var 0) b := by
  constructor
  · intro h
    have scope : Q001Basis.InScope 0 Term.identity := by change 0 < 1; decide
    have h' := Q001Basis.restrictTerm (g' := [a]) h scope (by omega)
    have applied := HasType.app h' (HasType.var (i := 0) rfl ha)
    apply Q015Reduction.subjectReduction applied _ (Q013.Beta.root (b := .var 0) (a := .var 0))
    intro i c e
    cases i with
    | zero => simpa using (Option.some.inj e ▸ ha)
    | succ i => simp at e
  · exact HasType.lam ha

/-- Identity typing exactly expresses two simultaneous constructor β matches. -/
theorem identityMatching (hf : HasKind d f (.arr k .star)) (hg : HasKind d g (.arr k .star))
    (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasType d [] Term.identity (.arr (scheme k f g) (.arr a b)) ↔
      ∃ x, HasKind d x k ∧ Conv (.app f x) a ∧ Conv (.app g x) b :=
  (literalArrow (schemeKind hf hg)).trans (sharedMatch hf hg ha hb (i := 0) rfl)

theorem identityRejectsMismatchedEndpoints :
    ¬HasType [] [] Term.identity (.arr (scheme .star idCtor endoCtor) (.arr P (.arr q q))) :=
  fun h => incompatibleMatches.2.2 ((identityMatching ik ek pk (.arr qk qk)).mp h)

end Problem5.Work.Q021Matching
