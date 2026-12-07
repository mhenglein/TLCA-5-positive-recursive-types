import Problem5.Work.Q017CommonArrows

namespace Problem5.Work.Q065VacuousPadding

open Omega Q006Confluence
open Q017CommonArrows (Mode Shape HasUniversal)

/-- A vacuous quantifier over a fresh proper type. -/
def box (t : Ty) := Ty.all .star (t.rename Nat.succ)

private theorem boxRen (t : Ty) (r : Nat → Nat) :
    (box t).rename r = box (t.rename r) := by
  simp only [box,Ty.rename,tyRR]; rfl

private theorem boxSub (t : Ty) (s : Nat → Ty) :
    (box t).subst s = box (t.subst s) := by
  simp only [box,Ty.subst,tySR,tyRS]; rfl

/-- Protect the two endpoints of every written arrow. Constructors at other kinds retain their shape. -/
def pad : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (box (pad a)) (box (pad b))
  | .all k b => .all k (pad b)
  | .abs k b => .abs k (pad b)
  | .app f a => .app (pad f) (pad a)

theorem padRen (t : Ty) (r : Nat → Nat) : pad (t.rename r) = (pad t).rename r := by
  induction t generalizing r with
  | var => rfl
  | arr a b ha hb => simp only [pad,Ty.rename,ha,hb,boxRen]
  | all _ _ ih | abs _ _ ih => simp only [pad,Ty.rename,ih]
  | app _ _ f a => simp only [pad,Ty.rename,f,a]

theorem padSub (t : Ty) (s : Nat → Ty) :
    pad (t.subst s) = (pad t).subst (fun i => pad (s i)) := by
  induction t generalizing s with
  | var => rfl
  | arr a b ha hb => simp only [pad,Ty.subst,ha,hb,boxSub]
  | app _ _ f a => simp only [pad,Ty.subst,f,a]
  | all k b ih | abs k b ih =>
    simp only [pad,Ty.subst,ih]
    congr 2
    funext i
    cases i <;> simp [liftSub,pad,padRen]

private theorem padInst (b a : Ty) : pad (instantiate b a) = instantiate (pad b) (pad a) := by
  simp only [instantiate,padSub]
  congr 1
  funext i
  cases i <;> rfl

private theorem boxKind (ka : HasKind d a .star) : HasKind d (box a) .star :=
  .all (Q001Basis.kindRen (r := Nat.succ) ka (fun _ _ e => e))

theorem padKind (k : HasKind d t l) : HasKind d (pad t) l := by
  induction k with
  | var hit => exact .var hit
  | arr _ _ ha hb => exact .arr (boxKind ha) (boxKind hb)
  | all _ ih => exact .all ih
  | abs _ ih => exact .abs ih
  | app _ _ f a => exact .app f a

private theorem boxConv (h : Conv a b) : Conv (box a) (box b) :=
  .all (Q023Normalization.convRename h Nat.succ)

theorem padConv (h : Conv a b) : Conv (pad a) (pad b) := by
  induction h with
  | refl => exact .refl
  | sym _ ih => exact ih.sym
  | trans _ _ ha hb => exact ha.trans hb
  | beta => rw [padInst]; exact .beta
  | arr _ _ ha hb => exact .arr (boxConv ha) (boxConv hb)
  | all _ ih => exact .all ih
  | abs _ ih => exact .abs ih
  | app _ _ f a => exact .app f a

private theorem boxed (h : HasType d g m a) : HasType d g m (box a) :=
  .gen (Q015Reduction.typeLiftFull h .star)

private theorem opened (h : HasType d g m (box a)) : HasType d g m a := by
  have use := HasType.inst h (Q025UniversalDomains.bottomKind (d := d))
  simpa only [box,instantiate,tySR,tyIdentity] using use

/-- Same raw term; only the implicit type derivation changes. -/
theorem padTyping (h : HasType d g m a) :
    HasType d (g.map (fun v => box (pad v))) m (pad a) := by
  induction h with
  | var hit k => exact opened (.var (by simp [hit]) (boxKind (padKind k)))
  | lam k _ ih => exact .lam (boxKind (padKind k)) (boxed ih)
  | app _ _ f a => exact opened (.app f (boxed a))
  | gen _ ih =>
    apply HasType.gen
    simpa only [List.map_map,Function.comp_def,padRen,boxRen] using ih
  | inst _ k ih => rw [padInst]; exact .inst ih (padKind k)
  | conv _ eq k ih => exact .conv ih (padConv eq) (padKind k)

private theorem paddedShapes (h : Shape tag y) :
    Shape .universalInput (pad y) ∧ Shape .universalOutput (pad y) := by
  induction h with
  | arrow _ cv =>
    exact ⟨.arrow (a := box _) (b := box _) ⟨_,_,.refl⟩ (padConv cv),
      .arrow (a := box _) (b := box _) ⟨_,_,.refl⟩ (padConv cv)⟩
  | all _ cv ih => exact ⟨.all ih.1 (padConv cv),.all ih.2 (padConv cv)⟩

/-- The generic identity type P cannot be a compulsory variable instance at every successful H I input. -/
theorem commonWithoutGeneric (sc : Q001Basis.InScope 0 h) (typed : Omega.Typable (.app h Term.identity)) :
    ∃ y z, HasType [] [] h (.arr y z) ∧ HasType [] [] Term.identity y ∧
      (¬ HasType [] [y] (.var 0) Q017CommonArrows.P) ∧
      (∀ a b, HasType [] [y] (.var 0) (.arr a b) → HasUniversal a ∧ HasUniversal b) := by
  obtain ⟨y,z,op,ident⟩ := (Q001Basis.closedInterface sc
    (show Q001Basis.InScope 0 Term.identity by change 0 < 1; decide)).mp typed
  obtain ⟨_,old⟩ := Q017CommonArrows.identityShape ident rfl
  obtain ⟨left,right⟩ := paddedShapes old
  have l : Shape .universalInput (box (pad y)) := .all left.shift .refl
  have r : Shape .universalOutput (box (pad y)) := .all right.shift .refl
  exact ⟨_,_,padTyping op,boxed (padTyping ident),l.excludesGeneric,
    fun _ _ arrow => ⟨l.instanceArrow arrow,r.instanceArrow arrow⟩⟩

/-- The normalized arrow may sit under any telescope; the two inserted universals survive specialization. -/
private theorem inputShapeOfEnd (t : Ty) (h : Q025UniversalDomains.endsInArrow t = true) :
    Shape .universalInput (pad t) := by
  induction t with
  | var | app | abs => contradiction
  | arr => exact .arrow ⟨_,_,.refl⟩ .refl
  | all _ _ ih => exact .all (ih h) .refl

/-- Quantification ranges over *all* closed target arrows of the literal operator. -/
def Forces (h : Term) (a : Ty) := ∀ y z, HasType [] [] h (.arr y z) → HasType [] [y] (.var 0) a

/-- Forcing only the generic identity P is already equivalent to forcing every proper result. -/
theorem forcesGenericIffAll : Forces h Q017CommonArrows.P ↔ ∀ t, HasKind [] t .star → Forces h t := by
  constructor
  · intro forces t kt y z op
    cases Q012.resultKind op with
    | arr ky _ =>
      obtain ⟨n,hn,cv⟩ := Q023Normalization.normalizeKind ky
      have no : Q025UniversalDomains.endsInArrow n = false := by
        cases en : Q025UniversalDomains.endsInArrow n with
        | false => rfl
        | true =>
          have raw := (inputShapeOfEnd n en).convert (padConv cv).sym
          have tagged : Shape .universalInput (box (pad y)) := .all raw.shift .refl
          exact False.elim (tagged.excludesGeneric (forces _ _ (padTyping op)))
      exact (Q021Matching.literalArrow ky).mp (((Q025UniversalDomains.universalDomains ky hn cv).mpr no) t kt)
  · intro all
    exact all _ (.all (.arr (.var rfl) (.var rfl)))

theorem forcesGenericIffBottom : Forces h Q017CommonArrows.P ↔ Forces h Q025UniversalDomains.bottom := by
  constructor
  · exact fun all => forcesGenericIffAll.mp all _ Q025UniversalDomains.bottomKind
  · intro forces y z op
    exact .inst (forces y z op) (.all (.arr (.var rfl) (.var rfl)))

/-- This one all-domain requirement therefore excludes every closed operand reducing to a lambda. -/
theorem noLambdaOperand (sc : Q001Basis.InScope 0 h) (su : Q001Basis.InScope 0 u)
    (red : Q001Basis.Steps u (.lam body)) (forces : Forces h Q017CommonArrows.P) :
    ¬ Omega.Typable (.app h u) := by
  intro app
  obtain ⟨y,z,op,arg⟩ := (Q001Basis.closedInterface sc su).mp app
  have bottom := forcesGenericIffBottom.mp forces y z op
  exact Q025UniversalDomains.lambdaOperandExcludesBottom arg red (.lam (Q012.resultKind arg) bottom)

theorem separatorOfGeneric (source : Positive.Typable (.app h Term.identity))
    (sc : Q001Basis.InScope 0 h) (forces : Forces h Q017CommonArrows.P) : Target.Separation :=
  ⟨_, source, noLambdaOperand sc (by change 0 < 1; decide) .refl forces⟩

end Problem5.Work.Q065VacuousPadding
