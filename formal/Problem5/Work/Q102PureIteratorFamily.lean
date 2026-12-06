import Problem5.Work.Q102PureIterator

namespace Problem5.Work.Q102PureIteratorFamily

open Omega
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)
open Q053IndexedClients (indexKind endo)

-- P interprets an ordinary atom at a constructor index. Each arrow binds its argument index.
def family (p : Ty) : SimpleTy → Ty → Ty
  | .atom _, i => .app p i
  | .arr a b, i => .all (indexKind a) (.arr
      (family (p.rename Nat.succ) a (.var 0))
      (family (p.rename Nat.succ) b (.app (i.rename Nat.succ) (.var 0))))

private theorem liftCancel (p : Ty) (s : Nat → Ty) :
    (p.rename Nat.succ).subst (liftSub s) = (p.subst s).rename Nat.succ := by
  rw [Q006Confluence.tySR, Q006Confluence.tyRS]
  rfl

private theorem familySub (a : SimpleTy) (p i : Ty) (s : Nat → Ty) :
    (family p a i).subst s = family (p.subst s) a (i.subst s) := by
  induction a generalizing p i s with
  | atom => rfl
  | arr a b ih jh =>
    simp only [family,Ty.subst,ih,jh,liftCancel,liftSub]

private theorem familyRen (a : SimpleTy) (p i : Ty) (r : Nat → Nat) :
    (family p a i).rename r = family (p.rename r) a (i.rename r) := by
  simpa only [Q023Normalization.substVarRename] using familySub a p i (fun n => .var (r n))

private theorem lifted (h : HasKind d v k) : HasKind (l :: d) (v.rename Nat.succ) k :=
  Q001Basis.kindRen (r := Nat.succ) h (fun _ _ e => e)

private theorem familyKind (a : SimpleTy) (hp : HasKind d p Q010.unary) (hi : HasKind d i (indexKind a)) :
    HasKind d (family p a i) .star := by
  induction a generalizing d p i with
  | atom => exact .app hp hi
  | arr a b ih jh =>
    exact .all (.arr (ih (lifted hp) (.var rfl)) (jh (lifted hp) (.app (lifted hi) (.var rfl))))

private theorem mapIndex (a : SimpleTy) (p : Ty) (c : Conv i j) :
    Conv (family p a i) (family p a j) := by
  induction a generalizing p i j with
  | atom => exact .app .refl c
  | arr a b ih jh => exact .all (.arr .refl (jh _ (.app (Q023Normalization.convRename c _) .refl)))

private theorem cancel (i v : Ty) : instantiate (i.rename Nat.succ) v = i := by
  unfold instantiate
  rw [Q006Confluence.tySR,Q006Confluence.tyIdentity]

private theorem applyIndex {p : Ty} {a b : SimpleTy}
    (op : HasType d g m (family p (.arr a b) f)) (arg : HasKind d u (indexKind a)) :
    HasType d g m (.arr (family p a u) (family p b (.app f u))) := by
  have inst := op.inst arg
  change HasType _ _ _ (instantiate (.arr _ _) u) at inst
  have cp := cancel p u
  have cf := cancel f u
  unfold instantiate at *
  simpa only [Ty.subst,familySub,cp,cf] using inst

private def Fits (p : Ty) (d : List Kind) (g : List SimpleTy) (e : List Ty) : Prop :=
  ∀ (i : Nat) a, g[i]? = some a → ∃ j, HasKind d j (indexKind a) ∧ e[i]? = some (family p a j)

private theorem extend (ok : Fits p d g e) (a : SimpleTy) :
    Fits (p.rename Nat.succ) (indexKind a :: d) (a :: g)
      (family (p.rename Nat.succ) a (.var 0) :: e.map (Ty.rename Nat.succ)) := by
  intro i b loc
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at loc
    subst b
    exact ⟨_,.var rfl,rfl⟩
  | succ i =>
    obtain ⟨j,k,found⟩ := ok i b loc
    exact ⟨_,lifted k,by simp [found,familyRen]⟩

/-- The same ordinary term works with an arbitrary proper-type-valued base family. -/
private theorem fundamental (h : SimplyTyped g m a) (hp : HasKind d p Q010.unary) (ok : Fits p d g e) :
    ∃ j, HasKind d j (indexKind a) ∧ HasType d e m (family p a j) := by
  induction h generalizing p d e with
  | var loc =>
    obtain ⟨j,k,found⟩ := ok _ _ loc
    exact ⟨j,k,.var found (familyKind _ hp k)⟩
  | @lam a g m b h ih =>
    obtain ⟨j,k,body⟩ := ih (lifted hp) (extend ok a)
    have fresh := Q053IndexedClients.freshBeta (indexKind a) j
    have res := mapIndex b (p.rename Nat.succ) fresh.sym
    have out := body.conv res (familyKind b (lifted hp) (.app (lifted (HasKind.abs k)) (.var rfl)))
    exact ⟨_,.abs k,.gen (.lam (familyKind a (lifted hp) (.var rfl)) out)⟩
  | app _ _ ihf ihu =>
    obtain ⟨f,kf,hf⟩ := ihf hp ok
    obtain ⟨x,kx,hx⟩ := ihu hp ok
    exact ⟨_,.app kf kx,.app (applyIndex hf kx) hx⟩

/-- One declaration for a closed ordinary term, quantified over the interpretation of atoms. -/
theorem sharedIn {g : List Ty} (h : SimplyTyped [] m a) :
    ∃ j, HasKind [Q010.unary] j (indexKind a) ∧
      HasType [] g m (.all Q010.unary (family (.var 0) a j)) := by
  obtain ⟨j,k,v⟩ := fundamental (d := [Q010.unary]) (e := g.map (Ty.rename Nat.succ)) h
    (HasKind.var (i := 0) rfl) (fun i a loc => by simp at loc)
  exact ⟨j,k,.gen v⟩

open Q055PushPeel (D)
open Q025UniversalDomains (bottom bottomKind)
private abbrev ident := Ty.abs .star (.var 0)
private abbrev ignore := Ty.abs .star bottom
private abbrev pushD := Q053IndexedClients.push D
private theorem dKind : HasKind d D .star := .all (.arr (.var rfl) (.var rfl))
private theorem idKind : HasKind d ident Q010.unary := .abs (.var rfl)
private theorem ignoredKind : HasKind d ignore Q010.unary := .abs bottomKind
private theorem pushKind : HasKind d pushD Q010.unary := .abs (.arr dKind (.var rfl))

private theorem receive
    {p f : Ty} (kp : HasKind [] p Q010.unary) (kf : HasKind [] f Q010.unary)
    (v : HasType [] g s (.all Q010.unary (family (.var 0) (.arr (endo i) a) j))) :
    HasType [] g s (.arr (family p (endo i) f) (family p a (.app (instantiate j p) f))) := by
  have inst : HasType [] g s (family p (.arr (endo i) a) (instantiate j p)) := by
    simpa only [instantiate,familySub,Ty.subst] using v.inst kp
  exact applyIndex inst kf

private theorem pushInput (i : Nat) : HasType [] g Term.kestrel (family ident (endo i) pushD) := by
  have c : Conv (family ident (endo i) pushD) (Q053IndexedClients.supplier D) :=
    .all (.arr .beta (.trans .beta .beta))
  exact (Q053IndexedClients.kestrelSupplier dKind).conv c.sym (familyKind _ idKind pushKind)

private theorem peelInput (i : Nat) (atA : g[1]? = some D) :
    HasType [] g (.lam (.app (.var 0) (.var 2))) (family ignore (endo i) ident) := by
  have plain : HasType [] g (.lam (.app (.var 0) (.var 2))) (.all .star (.arr bottom bottom)) := by
    apply HasType.gen
    apply HasType.lam bottomKind
    have atR : HasType [.star] (bottom :: g.map (Ty.rename Nat.succ)) (.var 0) bottom :=
      .var rfl bottomKind
    have fn : HasType [.star] (bottom :: g.map (Ty.rename Nat.succ)) (.var 0) (.arr D bottom) :=
      atR.inst (HasKind.arr dKind bottomKind)
    exact .app fn (.var (by simp [List.getElem?_map,atA]; rfl) dKind)
  have c : Conv (family ignore (endo i) ident) (.all .star (.arr bottom bottom)) :=
    .all (.arr .beta .beta)
  exact plain.conv c.sym (familyKind _ ignoredKind idKind)

/-- A single binding of any ordinary endomorphism client can serve both
    observer calls, even when the client's result has higher ordinary type. -/
theorem twoCalls (h : SimplyTyped [] m (.arr (endo i) a)) :
    ∃ z, HasType [] [] (Q089Rechoose.use m) (.arr D z) := by
  obtain ⟨j,k,input⟩ := sharedIn (g := [D]) h
  let common := Ty.all Q010.unary (family (.var 0) (.arr (endo i) a) j)
  have proper : HasKind [] common .star := Q012.resultKind input
  let ctx := [common,D]
  have v : HasType [] ctx (.var 0) common := .var rfl proper
  have peel := HasType.app (receive ignoredKind idKind v) (peelInput i (g := ctx) rfl)
  have r := Q012.resultKind peel
  have v' : HasType [] (family ignore a (.app (instantiate j ignore) ident) :: ctx) (.var 1) common := .var (by rfl) proper
  have push := HasType.app (receive idKind pushKind v') (pushInput i)
  exact ⟨_,.lam dKind (.app (.lam proper (.app (.lam r push) peel)) input)⟩

/-- Both systems type the same two-call program for every ordinary result
    type. The only simple-type assumption on W is its one endomorphism input. -/
theorem bothSystems (h : SimplyTyped [] m (.arr (endo i) a)) :
    Positive.Typable (Q089Rechoose.use m) ∧ Omega.Typable (Q089Rechoose.use m) := by
  let out := (Q102PureIterator.asStream a).code (.atom 0)
  let step := Positive.Ty.arr Q012.stream Q012.stream
  let input := Positive.Ty.arr step out
  have supplied : Positive.HasType [Q012.atom] m input :=
    Q014Translation.sourcePositive (Q102PureIterator.closedSource h (.atom 0) [.atom 0])
  have ok : Positive.valid input = true := Q001Basis.resultValid supplied
  have outOk : Positive.valid out = true := by
    change (Positive.valid step && Positive.valid out) = true at ok
    simpa only [show Positive.valid step = true from rfl, Bool.true_and] using ok
  have k : Positive.HasType [out,input,Q012.atom] Term.kestrel step :=
    .lam rfl (.fold (b := Q012.body) rfl (.lam rfl (.var rfl rfl)))
  have pop : Positive.HasType [input,Q012.atom] (.lam (.app (.var 0) (.var 2))) step :=
    .lam rfl (.app (.unfold (b := Q012.body) (.var rfl rfl)) (.var rfl rfl))
  have src : Positive.HasType [] (Q089Rechoose.use m) (.arr Q012.atom out) :=
    .lam rfl (.app (.lam ok (.app (.lam outOk (.app (.var rfl ok) k)) (.app (.var rfl ok) pop))) supplied)
  obtain ⟨z,target⟩ := twoCalls h
  exact ⟨⟨[],_,by simp,src⟩,⟨[],[],_,by simp,target⟩⟩

/-- Literal application trees are ordinary iterators at every simple base. -/
theorem treeOrdinary (t : Q012.NumeralTree) (a : SimpleTy) :
    SimplyTyped [] t.term (.arr (.arr a a) (.arr a a)) := by
  induction t generalizing a with
  | numeral n =>
    rw [Q090ShapeReduction.leafTerm]
    apply SimplyTyped.lam
    apply SimplyTyped.lam
    change SimplyTyped [a,.arr a a] (Q010.iterTerm (.var 1) (.var 0) n) a
    induction n with
    | zero => exact .var rfl
    | succ n ih => exact .app (.var rfl) ih
  | app f u ihf ihu => exact .app (ihf (.arr a a)) (ihu a)

/-- This independent proof of numeral-tree typability does not calculate a stack depth. -/
theorem treeObserver (t : Q012.NumeralTree) :
    Positive.Typable (Q089Rechoose.use t.term) ∧ Omega.Typable (Q089Rechoose.use t.term) :=
  bothSystems (i := 0) (treeOrdinary t (.atom 0))

end Problem5.Work.Q102PureIteratorFamily
