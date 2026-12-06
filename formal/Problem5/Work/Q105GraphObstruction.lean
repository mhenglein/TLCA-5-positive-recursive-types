import Problem5.Work.Q105GraphFamilies
import Problem5.Work.Q103JointFamily
import Problem5.Work.Q103JointOperations
import Problem5.Work.Q104RigidReserve
import Problem5.Work.Q104SeedSubterms

namespace Problem5.Work.Q105GraphObstruction

open Omega
open Q001Basis (Steps)
open Q013 (Beta renameTerm substTerm)
open Q015Reduction (Good subjectReduction goodConsFull genGoodFull typeLiftFull)
open Q020Spine (leadingLambdas)
open Q103JointFamily
open Q103JointOperations
open Q105GraphFamilies
open Q055PushPeel (D)

/-! The first part of this file is a small checked operational model for a
    finite graph walk.  A walk is executed on a fresh family index `x` and
    the fixed element variable `a : D`.  We keep the term in beta-normal
    form: pushes add a leading lambda, while a peel either adds an argument
    or cancels one leading lambda. -/

private def nest : Nat → Term → Term
  | 0, m => m
  | n+1, m => .lam (nest n m)

private def spine : Nat → Term
  | 0 => .var 0
  | n+1 => .app (spine n) (.var 1)

private def canonical : Nat → Nat → Term
  | 0, u => spine u
  | n+1, u => .lam (renameTerm Nat.succ (canonical n u))

private def spineAt : Nat → Nat → Term
  | i, 0 => .var i
  | i, n+1 => .app (spineAt i n) (.var (i+1))

private def canonicalAt : Nat → Nat → Nat → Term
  | i, 0, u => spineAt i u
  | i, v+1, u => .lam (canonicalAt (i+1) v u)

private theorem termRenRen (m : Term) (r s : Nat → Nat) :
    renameTerm s (renameTerm r m) = renameTerm (fun n => s (r n)) m := by
  induction m generalizing r s with
  | var => rfl
  | app _ _ hf hu => simp [renameTerm, hf, hu]
  | lam _ ih =>
    simp only [renameTerm, ih, Term.lam.injEq]
    congr 1
    funext n
    cases n <;> rfl

private theorem spineAtEq : ∀ i u,
    spineAt i u = renameTerm (fun n => n+i) (spine u) := by
  intro i u
  induction u generalizing i with
  | zero => simp [spineAt, spine, renameTerm]
  | succ u ih =>
    simp only [spineAt, spine, renameTerm]
    rw [ih]
    congr 1
    simp [Nat.add_comm]

private theorem termRenId (m : Term) : renameTerm id m = m := by
  induction m with
  | var => rfl
  | app _ _ hf hu => simp [renameTerm, hf, hu]
  | lam _ ih =>
    simp only [renameTerm]
    have eq : upRen id = id := by
      funext n
      cases n <;> rfl
    rw [eq, ih]

private theorem renameAddZero (m : Term) :
    renameTerm (fun n => n+0) m = m := by
  have eq : (fun n => n+0) = id := by
    funext n
    simp
  rw [eq]
  exact termRenId m

private theorem canonicalAtEq :
    ∀ i v u, canonicalAt i v u = renameTerm (fun n => n+i) (canonical v u) := by
  intro i v
  induction v generalizing i with
  | zero =>
    intro u
    simp only [canonicalAt, canonical]
    exact spineAtEq i u
  | succ v ih =>
    intro u
    simp only [canonicalAt, canonical, renameTerm]
    have inner := ih (i := i+1) (u := u)
    rw [inner]
    rw [termRenRen]
    congr 1

private theorem callsSpineAt (i u : Nat) : Calls i u (spineAt i u) := by
  induction u with
  | zero => exact show Calls i 0 (.var i) from .start
  | succ u ih =>
    exact show Calls i (u+1) (.app (spineAt i u) (.var (i+1))) from .arg ih

private theorem canonicalShapeAt (i v u : Nat) :
    Q104RigidReserve.SeedShape i u v (canonicalAt i v u) := by
  induction v generalizing i with
  | zero => exact .seed (callsSpineAt i u)
  | succ v ih =>
    exact .binder (ih (i := i+1))

private theorem canonicalShape (v u : Nat) :
    Q104RigidReserve.SeedShape 0 u v (canonical v u) := by
  have eq : canonicalAt 0 v u = canonical v u := by
    rw [canonicalAtEq]
    exact renameAddZero _
  rw [← eq]
  exact canonicalShapeAt 0 v u

private def betaSub (u : Term) : Nat → Term
  | 0 => u
  | i+1 => .var i

private theorem undoShift (m : Term) (r : Nat → Nat) (s : Nat → Term)
    (ok : ∀ i, s (r i) = .var i) :
    substTerm s (renameTerm r m) = m := by
  induction m generalizing r s with
  | var i => exact ok i
  | app _ _ hf hu => simp only [renameTerm, substTerm, hf _ _ ok, hu _ _ ok]
  | lam _ ih =>
    apply congrArg Term.lam (ih _ _ ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      change renameTerm Nat.succ (s (r i)) = _
      rw [ok]
      rfl

private theorem undoOne (m z : Term) :
    substTerm (betaSub z) (renameTerm Nat.succ m) = m :=
  undoShift _ _ _ (fun _ => rfl)

private def peelNormal : Term → Term
  | .lam body => substTerm (betaSub (.var 1)) body
  | m => .app m (.var 1)

private def opNormal : Q105GraphFamilies.Op → Term → Term
  | .push, m => .lam (renameTerm Nat.succ m)
  | .peel, m => peelNormal m

private theorem shiftedPushBeta (m : Term) :
    Beta (.app (renameTerm Nat.succ Term.kestrel) m)
      (.lam (renameTerm Nat.succ m)) := by
  change Beta (.app (.lam (.lam (.var 1))) m)
    (.lam (renameTerm Nat.succ m))
  exact .root

private theorem shiftedPeelBeta (m : Term) :
    Beta (.app (renameTerm Nat.succ Q055PushPeel.peel) m)
      (.app m (.var 1)) := by
  change Beta (.app (.lam (.app (.var 0) (.var 2))) m)
    (.app m (.var 1))
  exact .root

private theorem opSteps (op : Q105GraphFamilies.Op) (m : Term) :
    Steps (.app (renameTerm Nat.succ op.term) m) (opNormal op m) := by
  cases op with
  | push => exact .next (shiftedPushBeta m) .refl
  | peel =>
    cases m with
    | var i => exact .next (shiftedPeelBeta _) .refl
    | app f u => exact .next (shiftedPeelBeta _) .refl
    | lam body =>
      apply Steps.next (shiftedPeelBeta _)
      exact .next (Beta.root (b := body) (a := .var 1)) .refl

/-! `Walk` is a proposition, so we first expose its finite operation word in
    another proposition.  The word itself is an ordinary list, so all term
    normalization below is an allowed recursive definition. -/
inductive PathList {V : Type}
    (edge : V → Q105GraphFamilies.Op → V → Prop) :
    V → V → List Q105GraphFamilies.Op → Prop where
  | nil (i : V) : PathList edge i i []
  | cons {i j k : V} {op : Q105GraphFamilies.Op}
      (e : edge i op j) {ops : List Q105GraphFamilies.Op} :
      PathList edge j k ops → PathList edge i k (op :: ops)

private def weightList : List Q105GraphFamilies.Op → Int
  | [] => 0
  | op :: ops => op.weight + weightList ops

private def normalList : List Q105GraphFamilies.Op → Term → Term
  | [], m => m
  | op :: ops, m => normalList ops (opNormal op m)

private theorem walkList {V : Type}
    {edge : V → Q105GraphFamilies.Op → V → Prop}
    {i j : V} {n : Int} (w : Walk edge i j n) :
    ∃ ops, PathList edge i j ops ∧ weightList ops = n := by
  induction w with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons e w ih =>
    obtain ⟨ops,p,eq⟩ := ih
    exact ⟨_, .cons e p, by simp [weightList, eq]⟩

private theorem peelNormalCanonical :
    ∀ v u, peelNormal (canonical v u) =
      if v = 0 then canonical 0 (u+1) else canonical (v-1) u
  | 0, 0 => rfl
  | 0, u+1 => by
      change peelNormal (spine (u+1)) = spine (u+2)
      simp [peelNormal, spine]
  | v+1, u => by
      simp only [peelNormal, canonical, Nat.succ_ne_zero, ↓reduceIte]
      exact undoOne _ _

private theorem opNormalCanonical (op : Q105GraphFamilies.Op) (v u : Nat) :
    opNormal op (canonical v u) =
      match op with
      | .push => canonical (v+1) u
      | .peel => if v = 0 then canonical 0 (u+1) else canonical (v-1) u := by
  cases op with
  | push => rfl
  | peel => exact peelNormalCanonical v u

/-! The two counters in the normal form are not separately determined by the
    walk: a push can later cancel a peel.  Their difference is invariant. -/
private theorem normalListMeasure (ops : List Q105GraphFamilies.Op)
    (v u : Nat) :
    ∃ v' u', normalList ops (canonical v u) = canonical v' u' ∧
      (v' : Int) - (u' : Int) = (v : Int) - (u : Int) + weightList ops := by
  induction ops generalizing v u with
  | nil => exact ⟨v, u, rfl, by simp [weightList]⟩
  | cons op ops ih =>
    cases op with
    | push =>
      obtain ⟨v',u',eq,weight⟩ := ih (v := v+1) (u := u)
      have eq' : normalList (.push :: ops) (canonical v u) = canonical v' u' := by
        simpa [normalList, opNormalCanonical] using eq
      refine ⟨v',u',eq',?_⟩
      simp only [weightList, Op.weight]
      omega
    | peel =>
      by_cases hv : v = 0
      · subst v
        obtain ⟨v',u',eq,weight⟩ := ih (v := 0) (u := u+1)
        have eq' : normalList (.peel :: ops) (canonical 0 u) = canonical v' u' := by
          simpa [normalList, opNormalCanonical] using eq
        refine ⟨v',u',eq',?_⟩
        simp only [weightList, Op.weight]
        omega
      · obtain ⟨v',u',eq,weight⟩ := ih (v := v-1) (u := u)
        have eq' : normalList (.peel :: ops) (canonical v u) = canonical v' u' := by
          simpa [normalList, opNormalCanonical, hv] using eq
        refine ⟨v',u',eq',?_⟩
        simp only [weightList, Op.weight]
        omega

private theorem normalSeedList (ops : List Q105GraphFamilies.Op) :
    ∃ v u, normalList ops (.var 0) = canonical v u ∧
      (v : Int) - (u : Int) = weightList ops := by
  obtain ⟨v,u,eq,weight⟩ := normalListMeasure ops 0 0
  exact ⟨v,u,eq,by simpa using weight⟩

private theorem closedKind {d : List Kind} {t : Ty} {k : Kind}
    (h : HasKind [] t k) : HasKind d t k := by
  have sub := Q001Basis.kindSub (d' := d) (s := Ty.var) h
    (by intro i j loc; simp at loc)
  simpa only [Q006Confluence.tyIdentity] using sub

private theorem substFixed {d : List Kind} {t : Ty} {k : Kind}
    (h : HasKind d t k) (s : Nat → Ty)
    (keep : ∀ i j, d[i]? = some j → s i = .var i) :
    t.subst s = t := by
  induction h generalizing s with
  | var loc => exact keep _ _ loc
  | arr _ _ ih₁ ih₂ => simp only [Ty.subst, ih₁ s keep, ih₂ s keep]
  | app _ _ ih₁ ih₂ => simp only [Ty.subst, ih₁ s keep, ih₂ s keep]
  | all _ ih =>
    simp only [Ty.subst]
    congr 1
    apply ih
    intro i j entry
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftSub]
      rw [keep i j (by simpa using entry)]
      rfl
  | abs _ ih =>
    simp only [Ty.subst]
    congr 1
    apply ih
    intro i j entry
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftSub]
      rw [keep i j (by simpa using entry)]
      rfl

private theorem mapSubVar (g : List Ty) : g.map (Ty.subst Ty.var) = g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [List.map, Q006Confluence.tyIdentity, ih]

private theorem closedTypeContext {g : List Ty} {m : Term} {a : Ty}
    (h : HasType [] g m a) (d : List Kind) : HasType d g m a := by
  have sub := Q001Basis.typeSub (d' := d) (s := Ty.var) h
    (by intro i j loc; simp at loc)
  rw [mapSubVar] at sub
  simpa only [Q006Confluence.tyIdentity] using sub

private theorem pAtKind {V : Type} (fam : Families V) (d : List Kind) (i : V)
    (x : Ty) (hx : HasKind d x (fam.kind i)) :
    HasKind d (Ty.app (fam.family i) x) .star := by
  exact .app (closedKind (fam.proper i)) hx

private theorem dKind (d : List Kind) : HasKind d D .star := by
  exact .all (.arr (.var rfl) (.var rfl))

private theorem cancelRename (t x : Ty) :
    (t.rename Nat.succ).subst (fun | 0 => x | n+1 => .var n) = t := by
  rw [Q006Confluence.tySR, Q006Confluence.tyIdentity]

private theorem transitionBodyInstantiate (p q f x : Ty) :
    instantiate
      (.arr (.app (p.rename Nat.succ) (.var 0))
        (.app (q.rename Nat.succ)
          (.app (f.rename Nat.succ) (.var 0)))) x =
      Ty.arr (Ty.app p x) (Ty.app q (Ty.app f x)) := by
  simp only [instantiate, Ty.subst]
  have cp := cancelRename p x
  have cq := cancelRename q x
  have cf := cancelRename f x
  congr 1
  · exact congrArg (fun t => Ty.app t x) cp
  · congr 1
    · exact congrArg (fun t => Ty.app t x) cf

private theorem oneOpTyped {V : Type}
    {edge : V → Q105GraphFamilies.Op → V → Prop}
    (fam : Families V)
    (edgeTyping : ∀ i op j, edge i op j →
      ∃ f, HasKind [] f (.arr (fam.kind i) (fam.kind j)) ∧
        HasType [] op.context op.term
          (transition (fam.kind i) (fam.family i) (fam.family j) f))
    {i j : V} {op : Q105GraphFamilies.Op} (e : edge i op j)
    (d : List Kind) (p0 : Ty) (hp0 : HasKind d p0 .star)
    (x : Ty) (hx : HasKind d x (fam.kind i))
    (m : Term)
    (hm : HasType d
      [p0, D] m (Ty.app (fam.family i) x)) :
    ∃ f, HasKind d f (.arr (fam.kind i) (fam.kind j)) ∧
      HasType d
        [p0, D] (opNormal op m)
        (Ty.app (fam.family j) (Ty.app f x)) := by
  obtain ⟨f,kf,hterm⟩ := edgeTyping i op j e
  have lifted : HasType d
      [p0, D] (renameTerm Nat.succ op.term)
      (transition (fam.kind i) (fam.family i) (fam.family j) f) := by
    cases op with
    | push =>
      have shifted := Q039LinearExpansion.weakenRen
        (w := [p0, D])
        (closedTypeContext hterm d) (fun z => z+2) (by
          intro z
          simp [Q105GraphFamilies.Op.context])
      simpa [Q105GraphFamilies.Op.term, Term.kestrel, renameTerm, upRen] using shifted
    | peel =>
      exact Q039LinearExpansion.weakenRen
        (w := [p0, D])
        (closedTypeContext hterm d) Nat.succ (by
          intro z
          cases z with
          | zero => simp [Q105GraphFamilies.Op.context]
          | succ z => simp [Q105GraphFamilies.Op.context])
  have instantiated := lifted.inst hx
  have arrow : HasType d
      [p0, D] (renameTerm Nat.succ op.term)
      (.arr (Ty.app (fam.family i) x)
        (Ty.app (fam.family j) (Ty.app f x))) := by
    change HasType d
      [p0, D] (renameTerm Nat.succ op.term)
      (instantiate
        (.arr (.app ((fam.family i).rename Nat.succ) (.var 0))
          (.app ((fam.family j).rename Nat.succ)
            (.app (f.rename Nat.succ) (.var 0)))) x) at instantiated
    rw [transitionBodyInstantiate] at instantiated
    exact instantiated
  have kf' : HasKind d f
      (.arr (fam.kind i) (fam.kind j)) := closedKind kf
  have good : Good d [p0, D] :=
    goodConsFull hp0 (by
      intro z a found
      cases z with
      | zero =>
        have eq : D = a := by simpa using found
        subst a
        exact dKind _
      | succ z => simp at found)
  have raw := HasType.app arrow hm
  cases op with
  | push =>
    refine ⟨f,kf',?_⟩
    exact subjectReduction raw good (shiftedPushBeta m)
  | peel =>
    refine ⟨f,kf',?_⟩
    cases m with
    | var z => exact subjectReduction raw good (shiftedPeelBeta _)
    | app fn arg => exact subjectReduction raw good (shiftedPeelBeta _)
    | lam body =>
      have mid := subjectReduction raw good (shiftedPeelBeta _)
      exact subjectReduction mid good
        (Beta.root (b := body) (a := .var 1))

private theorem pathTyped {V : Type}
    {edge : V → Q105GraphFamilies.Op → V → Prop}
    (fam : Families V)
    (edgeTyping : ∀ i op j, edge i op j →
      ∃ f, HasKind [] f (.arr (fam.kind i) (fam.kind j)) ∧
        HasType [] op.context op.term
          (transition (fam.kind i) (fam.family i) (fam.family j) f))
    {i j : V} {ops : List Q105GraphFamilies.Op}
    (path : PathList edge i j ops) :
    ∀ (d : List Kind) (p0 : Ty) (x : Ty),
      HasKind d p0 .star →
      HasKind d x (fam.kind i) →
      ∀ (m : Term),
        HasType d [p0, D] m
          (Ty.app (fam.family i) x) →
        ∃ y, HasKind d y (fam.kind j) ∧
          HasType d [p0, D] (normalList ops m)
            (Ty.app (fam.family j) y) := by
  induction path with
  | nil i =>
    intro d p0 x hp0 hx m hm
    exact ⟨x, hx, hm⟩
  | @cons i j k op e ops path ih =>
    intro d p0 x hp0 hx m hm
    obtain ⟨f,kf,step⟩ := oneOpTyped fam edgeTyping e d p0 hp0 x hx m hm
    obtain ⟨y,ky,typed⟩ := ih d p0 (Ty.app f x) hp0
      (.app kf hx) (opNormal op m) step
    exact ⟨y,ky,typed⟩

private theorem walkTypedCanonical {V : Type}
    {edge : V → Q105GraphFamilies.Op → V → Prop}
    (fam : Families V)
    (edgeTyping : ∀ i op j, edge i op j →
      ∃ f, HasKind [] f (.arr (fam.kind i) (fam.kind j)) ∧
        HasType [] op.context op.term
          (transition (fam.kind i) (fam.family i) (fam.family j) f))
    {i j : V} {n : Int} (w : Walk edge i j n) :
    ∃ v u y, HasKind [fam.kind i] y (fam.kind j) ∧
      HasType [fam.kind i]
        [Ty.app (fam.family i) (.var 0), D] (canonical v u)
        (Ty.app (fam.family j) y) ∧
      (v : Int) - (u : Int) = n := by
  obtain ⟨ops,path,weightPath⟩ := walkList w
  obtain ⟨v,u,termShape,weightWord⟩ := normalSeedList ops
  let p0 := Ty.app (fam.family i) (.var 0)
  have xKind : HasKind [fam.kind i] (.var 0) (fam.kind i) := .var rfl
  have p0Kind : HasKind [fam.kind i] p0 .star := pAtKind fam _ i _ xKind
  have seed : HasType [fam.kind i] [p0,D] (.var 0) p0 := .var rfl p0Kind
  obtain ⟨y,ky,typed⟩ := pathTyped fam edgeTyping path
    [fam.kind i] p0 (.var 0) p0Kind xKind (.var 0) seed
  rw [termShape] at typed
  refine ⟨v,u,y,ky,typed,?_⟩
  omega

private theorem leadingRename (m : Term) (r : Nat → Nat) :
    leadingLambdas (renameTerm r m) = leadingLambdas m := by
  induction m generalizing r with
  | var | app => rfl
  | lam _ ih => simp only [renameTerm, leadingLambdas, ih]

private theorem canonicalLeading : ∀ v u, leadingLambdas (canonical v u) = v := by
  intro v
  induction v with
  | zero =>
    intro u
    induction u with
    | zero => rfl
    | succ u ih => simp [canonical, spine, leadingLambdas]
  | succ v ih =>
    intro u
    simp only [canonical, leadingLambdas, leadingRename, ih]

private theorem targetSpine {V : Type} (fam : Families V) (i : V)
    (count : Spine true (fun _ => False)
      (Ty.app (fam.family i) (.var 0)) s) (y : Ty) :
    Spine true (fun _ => False) (Ty.app (fam.family i) y) s := by
  let sub : Nat → Ty := fun | 0 => y | n+1 => .var n
  have inst := count.sub (s := sub) (fixed' := fun _ => False)
    (fun _ h => False.elim h)
  have closed := substFixed (fam.proper i) sub (by
    intro j k loc
    simp at loc)
  have eq : (Ty.app (fam.family i) (.var 0)).subst sub =
      Ty.app (fam.family i) y := by
    simp only [Ty.subst, closed, sub]
  rw [eq] at inst
  exact inst

/-- Every realizable weighted edge graph has the necessary local reserve
    bound.  The call-bound branch controls all walks leaving a vertex; the
    lambda-bound branch controls all walks entering it. -/
theorem realizableBounds {V : Type}
    (edge : V → Q105GraphFamilies.Op → V → Prop) :
    Realizable edge →
      ∀ i, (∃ h, Future edge i h) ∨ ∃ h, Past edge i h := by
  rintro ⟨fam,edgeTyping⟩ i
  let pAt : Ty := Ty.app (fam.family i) (.var 0)
  have pAtProper : HasKind [fam.kind i] pAt .star := by
    exact pAtKind fam [fam.kind i] i (.var 0) (.var rfl)
  obtain ⟨s,call | lambda⟩ := freshDichotomy pAtProper
  · left
    refine ⟨s,?_⟩
    intro j n w
    obtain ⟨v,u,y,ky,typed,weight⟩ := walkTypedCanonical fam edgeTyping w
    have shape : Q104RigidReserve.SeedShape 0 u v (canonical v u) :=
      canonicalShape v u
    have part : Q104SeedSubterms.Contains 0 u (canonical v u) :=
      Q104SeedSubterms.ofSeedShape shape
    have arity := Q104SeedSubterms.bound typed part (a := pAt)
      (fixed := fun i => i = 0) (s := s) (by rfl) call
    omega
  · right
    refine ⟨s,?_⟩
    intro j n w
    obtain ⟨v,u,y,ky,typed,weight⟩ := walkTypedCanonical fam edgeTyping w
    have count := targetSpine fam i lambda y
    have lambdas := Q103JointFamily.lambdaBound count typed
    rw [canonicalLeading] at lambdas
    omega

end Problem5.Work.Q105GraphObstruction
