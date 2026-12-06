import Problem5.Work.Q105GraphFamilies
import Problem5.Work.Q103JointFamilyObstruction

namespace Problem5.Work.Q106ColoredClient

open Omega Q105GraphFamilies
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)
open Q055PushPeel (D supplied)

/-- Each base symbol can have its own index kind. -/
def kindAt (fam : Families Nat) : SimpleTy → Kind
  | .atom i => fam.kind i
  | .arr a b => .arr (kindAt fam a) (kindAt fam b)

def image (fam : Families Nat) : SimpleTy → Ty → Ty
  | .atom i, x => .app (fam.family i) x
  | .arr a b, f => .all (kindAt fam a) (.arr (image fam a (.var 0))
      (image fam b (.app (f.rename Nat.succ) (.var 0))))

private theorem subScoped (ht : HasKind d t k)
    (ok : ∀ i j, d[i]? = some j → s i = .var i) : t.subst s = t := by
  induction ht generalizing s with
  | var loc => exact ok _ _ loc
  | arr _ _ ih jh => simp only [Ty.subst, ih ok, jh ok]
  | app _ _ ih jh => simp only [Ty.subst, ih ok, jh ok]
  | all _ ih | abs _ ih =>
    simp only [Ty.subst]
    congr 1
    apply ih
    intro i j loc
    cases i with
    | zero => rfl
    | succ i => simp [liftSub,ok i j (by simpa using loc),Ty.rename]

private theorem closedSub (fam : Families Nat) (i) (s : Nat → Ty) :
    (fam.family i).subst s = fam.family i := subScoped (fam.proper i) (by simp)

private theorem closedRen (fam : Families Nat) (i) (r : Nat → Nat) :
    (fam.family i).rename r = fam.family i := by
  simpa only [Q023Normalization.substVarRename] using closedSub fam i (fun j => .var (r j))

private theorem lifted (h : HasKind d t k) : HasKind (l :: d) (t.rename Nat.succ) k :=
  Q001Basis.kindRen (r := Nat.succ) h (fun _ _ loc => loc)

private theorem properHere (fam : Families Nat) (i) : HasKind d (fam.family i) (.arr (fam.kind i) .star) := by
  have h := Q001Basis.kindRen (d' := d) (r := id) (fam.proper i) (by simp)
  simpa only [closedRen] using h

private theorem liftCancel (p : Ty) (s : Nat → Ty) :
    (p.rename Nat.succ).subst (liftSub s) = (p.subst s).rename Nat.succ := by
  rw [Q006Confluence.tySR,Q006Confluence.tyRS]
  rfl

private theorem imageSub (fam : Families Nat) (a : SimpleTy) (x : Ty) (s : Nat → Ty) :
    (image fam a x).subst s = image fam a (x.subst s) := by
  induction a generalizing x s with
  | atom i => simp only [image,Ty.subst,closedSub]
  | arr a b ih jh => simp only [image,Ty.subst,ih,jh,liftCancel,liftSub]

private theorem imageRen (fam : Families Nat) (a : SimpleTy) (x : Ty) (r : Nat → Nat) :
    (image fam a x).rename r = image fam a (x.rename r) := by
  simpa only [Q023Normalization.substVarRename] using imageSub fam a x (fun i => .var (r i))

private theorem imageKind (fam : Families Nat) (a : SimpleTy) (k : HasKind d x (kindAt fam a)) :
    HasKind d (image fam a x) .star := by
  induction a generalizing d x with
  | atom i => exact .app (properHere fam i) k
  | arr a b ih jh => exact .all (.arr (ih (.var rfl)) (jh (.app (lifted k) (.var rfl))))

private theorem imageConv (fam : Families Nat) (a : SimpleTy) (c : Conv x y) :
    Conv (image fam a x) (image fam a y) := by
  induction a generalizing x y with
  | atom => exact .app .refl c
  | arr a b _ ih => exact .all (.arr .refl (ih (.app (Q023Normalization.convRename c _) .refl)))

private theorem indexAt (op : HasType d g m (image fam (.arr a b) f)) (k : HasKind d u (kindAt fam a)) :
    HasType d g m (.arr (image fam a u) (image fam b (.app f u))) := by
  have h := op.inst k
  change HasType _ _ _ (instantiate (.arr _ _) _) at h
  have cancel : instantiate (f.rename Nat.succ) u = f := by
    simp only [instantiate,Q006Confluence.tySR,Q006Confluence.tyIdentity]
  unfold instantiate at *
  simpa only [Ty.subst,imageSub,cancel] using h

private def Fits (fam : Families Nat) (d : List Kind) (g : List SimpleTy) (e : List Ty) : Prop :=
  ∀ (i : Nat) a, g[i]? = some a → ∃ j, HasKind d j (kindAt fam a) ∧ e[i]? = some (image fam a j)

private theorem extend (env : Fits fam d g e) (a : SimpleTy) :
    Fits fam (kindAt fam a :: d) (a :: g) (image fam a (.var 0) :: e.map (Ty.rename Nat.succ)) := by
  intro i b loc
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at loc
    subst b
    exact ⟨_,.var rfl,rfl⟩
  | succ i =>
    obtain ⟨x,k,found⟩ := env i b loc
    exact ⟨_,lifted k,by simp [found,imageRen]⟩

/-- The same ordinary binders work under an independent closed interpretation
    of every base symbol. Internal kinds and simple result types are unrestricted. -/
private theorem fundamental (typed : SimplyTyped g m a) (env : Fits fam d g e) :
    ∃ j, HasKind d j (kindAt fam a) ∧ HasType d e m (image fam a j) := by
  induction typed generalizing d e with
  | var loc =>
    obtain ⟨j,k,where_⟩ := env _ _ loc
    exact ⟨j,k,.var where_ (imageKind fam _ k)⟩
  | @lam a g m b _ ih =>
    obtain ⟨j,k,body⟩ := ih (extend env a)
    have eq := Q053IndexedClients.freshBeta (kindAt fam a) j
    have out := body.conv (imageConv fam b eq.sym) (imageKind fam b (.app (lifted (HasKind.abs k)) (.var rfl)))
    exact ⟨_,.abs k,.gen (.lam (imageKind fam a (.var rfl)) out)⟩
  | app _ _ ihf ihu =>
    obtain ⟨f,kf,fn⟩ := ihf env
    obtain ⟨u,ku,arg⟩ := ihu env
    exact ⟨_,.app kf ku,.app (indexAt fn ku) arg⟩

/-- A closed ordinary term admits every closed interpretation of its base symbols.
    Extra target declarations can be supplied by the surrounding program. -/
theorem indexedClosed (fam : Families Nat) (typed : SimplyTyped [] w t) (d : List Kind) (e : List Ty) :
    ∃ j, HasKind d j (kindAt fam t) ∧ HasType d e w (image fam t j) :=
  fundamental typed (by simp [Fits])

abbrev slot (i j : Nat) := SimpleTy.arr (.atom i) (.atom j)

def Edges (i j m n : Nat) (v : Nat) (op : Op) (w : Nat) : Prop :=
  match op with
  | .push => v=i ∧ w=j
  | .peel => v=m ∧ w=n

/-- An actual client of both operations types at once whenever its two
    ordinary arrows have a realizable graph. Each term variable keeps one declaration. -/
theorem targetOfGraph (typed : SimplyTyped [] w (.arr (slot i j) (.arr (slot m n) t)))
    (graph : Realizable (Edges i j m n)) : ∃ z, HasType [] [] (supplied w) (.arr D z) := by
  obtain ⟨fam,ok⟩ := graph
  obtain ⟨f,kf,push⟩ := ok i .push j ⟨rfl,rfl⟩
  obtain ⟨g,kg,peel⟩ := ok m .peel n ⟨rfl,rfl⟩
  obtain ⟨h,_,ht⟩ := indexedClosed fam typed [] [D]
  have k0 : HasType [] [D] Term.kestrel (image fam (slot i j) f) := by
    simpa only [Op.context,Op.term,List.nil_append,slot,image,transition,closedRen,kindAt] using
      Q090NumeralTrees.appendWeak push [D]
  have k1 : HasType [] [D] Q055PushPeel.peel (image fam (slot m n) g) := by
    simpa only [Op.context,Op.term,slot,image,transition,closedRen,kindAt] using peel
  have body := HasType.app (indexAt (HasType.app (indexAt ht kf) k0) kg) k1
  exact ⟨_,.lam (.all (.arr (.var rfl) (.var rfl))) body⟩

private theorem fromProfiles (p : Nat → Profile)
    (push : Admissible (p i) .push (p j)) (peel : Admissible (p m) .peel (p n)) :
    Realizable (Edges i j m n) := by
  apply realizableOfProfile p
  intro a op b h
  cases op with
  | push => obtain ⟨rfl,rfl⟩ := h; exact push
  | peel => obtain ⟨rfl,rfl⟩ := h; exact peel

/-- Two primitive edges have uniform profiles exactly when their four
    endpoint symbols do not all coincide. Necessity allows every finite kind. -/
theorem twoEdgeCriterion (i j m n : Nat) :
    Realizable (Edges i j m n) ↔ ¬ (i=j ∧ i=m ∧ i=n) := by
  constructor
  · rintro ⟨fam,ok⟩ ⟨rfl,rfl,rfl⟩
    obtain ⟨f,kf,p⟩ := ok i .push i ⟨rfl,rfl⟩
    obtain ⟨g,kg,l⟩ := ok i .peel i ⟨rfl,rfl⟩
    exact Q103JointFamilyObstruction.noJoint (fam.proper i) kf kg ⟨p,l⟩
  · intro diff
    by_cases pe : m=n
    · subst n
      by_cases pu : i=j
      · subst j
        have ne : i ≠ m := by intro e; exact diff ⟨rfl,e,e⟩
        let p (v : Nat) : Profile := if v=i then .tail 0 else .capped 0
        exact fromProfiles p (by simp [p,Admissible]) (by simp [p,Ne.symm ne,Admissible])
      · let p (v : Nat) : Profile := .capped (if v=j then 1 else 0)
        apply fromProfiles p
        · simp [p,pu,Admissible]
        · simp [p,Admissible]
    · let p (v : Nat) : Profile := .tail (if v=m then 1 else 0)
      apply fromProfiles p
      · simp only [p,Admissible]
        split <;> split <;> decide
      · simp [p,Ne.symm pe,Admissible]

private def forget : SimpleTy → SimpleTy
  | .atom _ => .atom 0
  | .arr a b => .arr (forget a) (forget b)

private theorem forgetTyping (h : SimplyTyped g w t) : SimplyTyped (g.map forget) w (forget t) := by
  induction h with
  | var loc => exact .var (by simp [loc])
  | lam _ ih => exact .lam ih
  | app _ _ ihf ihu => exact .app ihf ihu

/-- One ordinary derivation separating any two of the four base roles
    suffices for positive and Curry Fω typings of the identical supplied term. -/
theorem bothSystems (typed : SimplyTyped [] w (.arr (slot i j) (.arr (slot m n) t)))
    (distinct : ¬ (i=j ∧ i=m ∧ i=n)) :
    Positive.Typable (supplied w) ∧ Omega.Typable (supplied w) := by
  have ordinary := forgetTyping typed
  have source := Q055PushPeel.positive (t := forget t) ordinary
  obtain ⟨_,target⟩ := targetOfGraph typed ((twoEdgeCriterion i j m n).2 distinct)
  exact ⟨⟨[],_,by simp,source⟩,⟨[],[],_,by simp,target⟩⟩

/-- Every ordinary typing with atomic argument interfaces at a separating
    client would have to identify all four symbols. -/
theorem forcesCoincidence (typed : SimplyTyped [] w (.arr (slot i j) (.arr (slot m n) t)))
    (absent : ¬ Omega.Typable (supplied w)) : i=j ∧ i=m ∧ i=n :=
  Classical.byContradiction fun diff => absent (bothSystems typed diff).2

end Problem5.Work.Q106ColoredClient
