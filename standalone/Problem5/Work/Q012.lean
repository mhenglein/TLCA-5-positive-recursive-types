import Problem5.Work.Q002

namespace Problem5.Work.Q012

open Positive
open Q002 (UnfoldOnly)

abbrev atom := Ty.var 0
abbrev body := Ty.arr (.var 1) (.var 0)
abbrev stream := Ty.mu body
abbrev step := Ty.arr atom stream
abbrev castTy := Ty.arr step stream

/-- A source proof may fold at this one type any number of times. -/
inductive StreamFolds : List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → valid a = true → StreamFolds g (.var i) a
  | lam : valid a = true → StreamFolds (a :: g) m b → StreamFolds g (.lam m) (.arr a b)
  | app : StreamFolds g f (.arr a b) → StreamFolds g u a → StreamFolds g (.app f u) b
  | unfold : StreamFolds g m (.mu b) → StreamFolds g m (unfoldBody b)
  | fold : StreamFolds g m step → StreamFolds g m stream

/-- Exactly one fold, immediately consumed as an application argument. -/
inductive OneFold : List Ty → Term → Ty → Prop where
  | site : UnfoldOnly g f (.arr stream b) → UnfoldOnly g u step → OneFold g (.app f u) b
  | lam : valid a = true → OneFold (a :: g) m b → OneFold g (.lam m) (.arr a b)
  | fn : OneFold g f (.arr a b) → UnfoldOnly g u a → OneFold g (.app f u) b
  | arg : UnfoldOnly g f (.arr a b) → OneFold g u a → OneFold g (.app f u) b
  | unfold : OneFold g m (.mu b) → OneFold g m (unfoldBody b)

theorem oneFoldPositive (h : OneFold g m a) : HasType g m a := by
  induction h with
  | site hf hu => exact .app (Q002.toPositive hf) (.fold (b := body) rfl (Q002.toPositive hu))
  | lam ok _ ih => exact .lam ok ih
  | fn _ hu ih => exact .app ih (Q002.toPositive hu)
  | arg hf _ ih => exact .app (Q002.toPositive hf) ih
  | unfold _ ih => exact .unfold ih

/-- The translation inserts c at a marked node and renames original variables
    by r. Under a lambda the fresh index and the old names both shift. -/
inductive Marked : (Nat → Nat) → Nat → Term → Term → Prop where
  | var : Marked r c (.var i) (.var (r i))
  | lam : Marked (upRen r) (c+1) m t → Marked r c (.lam m) (.lam t)
  | app : Marked r c f f' → Marked r c u u' → Marked r c (.app f u) (.app f' u')
  | mark : Marked r c m t → Marked r c m (.app (.var c) t)

private theorem extract (h : StreamFolds g m a) (r : Nat → Nat) (c : Nat)
    (lookup : ∀ i, g'[r i]? = g[i]?) (castAt : g'[c]? = some castTy) :
    ∃ t, Marked r c m t ∧ UnfoldOnly g' t a := by
  induction h generalizing g' r c with
  | @var _ i _ atIndex ok =>
    exact ⟨_, .var, .var ((lookup i).trans atIndex) ok⟩
  | @lam a original _ _ ok _ ih =>
    have up : ∀ i, (a :: g')[upRen r i]? = (a :: original)[i]? := by
      intro i
      cases i with
      | zero => rfl
      | succ j => exact lookup j
    obtain ⟨t, marked, typed⟩ := ih (upRen r) (c+1) up castAt
    exact ⟨_, .lam marked, .lam ok typed⟩
  | app _ _ ihf ihu =>
    obtain ⟨_, mf, hf⟩ := ihf r c lookup castAt
    obtain ⟨_, mu, hu⟩ := ihu r c lookup castAt
    exact ⟨_, .app mf mu, .app hf hu⟩
  | unfold _ ih =>
    obtain ⟨_, marked, typed⟩ := ih r c lookup castAt
    exact ⟨_, marked, .unfold typed⟩
  | fold _ ih =>
    obtain ⟨_, marked, typed⟩ := ih r c lookup castAt
    exact ⟨_, .mark marked, .app (.var castAt rfl) typed⟩

/-- λx.(λy.y) x has exactly one fold, on x at the argument site. -/
def helper : Term := .lam (.app Term.identity (.var 0))

theorem helperOneFold : OneFold g helper castTy :=
  .lam rfl (.site (.lam rfl (.var rfl rfl)) (.var rfl rfl))

def wrap (t : Term) : Term := .app (.lam t) helper

theorem shareFolds (h : StreamFolds g m a) :
    ∃ t, Marked Nat.succ 0 m t ∧ UnfoldOnly (castTy :: g) t a ∧ OneFold g (wrap t) a := by
  obtain ⟨t, marked, typed⟩ := extract (g' := castTy :: g) h Nat.succ 0 (fun _ => rfl) rfl
  exact ⟨t, marked, typed, .arg (.lam rfl typed) helperOneFold⟩

/-- Selected ambient variables with old type q → R may also be used at R.
    Ordinary inner lambda binders stay rigid. -/
inductive VariableFolds : (Nat → Bool) → List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → valid a = true → VariableFolds pick g (.var i) a
  | promote : pick i = true → g[i]? = some step → VariableFolds pick g (.var i) stream
  | lam : valid a = true → VariableFolds (fun | 0 => false | n+1 => pick n) (a :: g) m b →
      VariableFolds pick g (.lam m) (.arr a b)
  | app : VariableFolds pick g f (.arr a b) → VariableFolds pick g u a →
      VariableFolds pick g (.app f u) b
  | unfold : VariableFolds pick g m (.mu b) → VariableFolds pick g m (unfoldBody b)

/-- A shared change of assumptions repairs all the selected folds. Old
    uses get one unfold. Promoted uses read the changed declaration directly. -/
theorem repairVariables (h : VariableFolds pick g m a)
    (agree : ∀ i t, g[i]? = some t →
      if pick i then t = step ∧ g'[i]? = some stream else g'[i]? = some t) :
    UnfoldOnly g' m a := by
  induction h generalizing g' with
  | @var _ i t selected atIndex ok =>
    have entry := agree i t atIndex
    cases heq : selected i <;> simp [heq] at entry
    · exact .var entry ok
    · obtain ⟨rfl, atStream⟩ := entry
      exact .unfold (b := body) (.var atStream rfl)
  | @promote _ _ i picked atIndex =>
    have entry := agree i step atIndex
    simp [picked] at entry
    exact .var entry rfl
  | @lam a pick g m b ok _ ih =>
    apply UnfoldOnly.lam ok
    apply ih
    intro i t entry
    cases i with
    | zero => simpa using entry
    | succ j => exact agree j t entry
  | app _ _ ihf ihu => exact .app (ihf agree) (ihu agree)
  | unfold _ ih => exact .unfold (ih agree)

/-- Apply the local context repair under all the surrounding term rules. -/
theorem variableFoldsTypable {g' : List Ty} (h : VariableFolds pick g m a)
    (agree : ∀ i t, g[i]? = some t →
      if pick i then t = step ∧ g'[i]? = some stream else g'[i]? = some t) :
    Omega.Typable m :=
  Q002.unfoldOnlyTypable (repairVariables h agree)

/-- λx f h. h (f x) x. x is shared across the fold and another application. -/
def sharedUse : Term :=
  .lam (.lam (.lam (.app (.app (.var 0) (.app (.var 1) (.var 2))) (.var 2))))

private abbrev headTy (b z : Ty) := Ty.arr b (.arr step z)
private abbrev useTy (x b z : Ty) := Ty.arr x (.arr (.arr stream b) (.arr (headTy b z) z))

theorem sharedOneFold (hb : valid b = true) (hz : valid z = true) :
    OneFold [] sharedUse (useTy step b z) := by
  have fOk : valid (.arr stream b) = true := by simpa [valid, stream, body, sameSign] using hb
  have hOk : valid (headTy b z) = true := by simp [valid, sameSign, hb, hz]
  apply OneFold.lam rfl
  apply OneFold.lam fOk
  apply OneFold.lam hOk
  exact .fn (.arg (.var rfl hOk) (.site (.var rfl fOk) (.var rfl rfl))) (.var rfl rfl)

theorem sharedRepaired (hb : valid b = true) (hz : valid z = true) :
    UnfoldOnly [] sharedUse (useTy stream b z) := by
  have fOk : valid (.arr stream b) = true := by simpa [valid, stream, body, sameSign] using hb
  have hOk : valid (headTy b z) = true := by simp [valid, sameSign, hb, hz]
  apply UnfoldOnly.lam rfl
  apply UnfoldOnly.lam fOk
  apply UnfoldOnly.lam hOk
  have x : UnfoldOnly [headTy b z, .arr stream b, stream] (.var 2) stream := .var rfl rfl
  exact .app (.app (.var rfl hOk) (.app (.var rfl fOk) x)) (.unfold (b := body) x)

private abbrev endo (a : Ty) := Ty.arr a a

private theorem upLookup {j : Omega.Kind}
    (keep : ∀ i l, d[i]? = some l → d'[r i]? = some l) :
    ∀ i l, (j :: d)[i]? = some l → (j :: d')[upRen r i]? = some l := by
  intro i l entry
  cases i with
  | zero => exact entry
  | succ n => exact keep n l entry

private theorem renameKind (h : Omega.HasKind d t k)
    (r : Nat → Nat) (keep : ∀ i j, d[i]? = some j → d'[r i]? = some j) :
    Omega.HasKind d' (t.rename r) k := by
  induction h generalizing d' r with
  | var atIndex => exact .var (keep _ _ atIndex)
  | arr _ _ ha hb => exact .arr (ha r keep) (hb r keep)
  | all _ ih => exact .all (ih (upRen r) (upLookup keep))
  | abs _ ih => exact .abs (ih (upRen r) (upLookup keep))
  | app _ _ hf ha => exact .app (hf r keep) (ha r keep)

private theorem upSub {j : Omega.Kind}
    (hs : ∀ i l, d[i]? = some l → Omega.HasKind d' (s i) l) :
    ∀ i l, (j :: d)[i]? = some l → Omega.HasKind (j :: d') (Omega.liftSub s i) l := by
  intro i l entry
  cases i with
  | zero => exact .var entry
  | succ n => exact renameKind (hs n l entry) Nat.succ (fun _ _ e => e)

private theorem substKind (h : Omega.HasKind d t k) (s : Nat → Omega.Ty)
    (hs : ∀ i j, d[i]? = some j → Omega.HasKind d' (s i) j) :
    Omega.HasKind d' (t.subst s) k := by
  induction h generalizing d' s with
  | var atIndex => exact hs _ _ atIndex
  | arr _ _ ha hb => exact .arr (ha s hs) (hb s hs)
  | all _ ih => exact .all (ih _ (upSub hs))
  | abs _ ih => exact .abs (ih _ (upSub hs))
  | app _ _ hf ha => exact .app (hf s hs) (ha s hs)

theorem resultKind (h : Omega.HasType d g m a) : Omega.HasKind d a .star := by
  induction h with
  | var _ k | conv _ _ k _ => exact k
  | lam k _ ih => exact .arr k ih
  | app _ _ ih _ => cases ih with | arr _ k => exact k
  | gen _ ih => exact .all ih
  | inst _ arg ih =>
    cases ih with
    | all b =>
      apply substKind b
      intro i j lookup
      cases i with
      | zero =>
        simp at lookup
        subst j
        exact arg
      | succ n => exact .var lookup

private abbrev polyId := Omega.Ty.all .star (.arr (.var 0) (.var 0))
private theorem polyKind : Omega.HasKind d polyId .star := .all (.arr (.var rfl) (.var rfl))

/-- A stack of marks at a single source occurrence. -/
private inductive Shell (c : Nat) (u : Term) : Term → Prop where
  | nil : Shell c u u
  | push : Shell c u t → Shell c u (.app (.var c) t)

private def Pieces (r : Nat → Nat) (c : Nat) (m t : Term) : Prop :=
  match m with
  | .var i => Shell c (.var (r i)) t
  | .lam b => ∃ u, Marked (upRen r) (c+1) b u ∧ Shell c (.lam u) t
  | .app f a => ∃ f' a', Marked r c f f' ∧ Marked r c a a' ∧ Shell c (.app f' a') t

private theorem piecesOf (h : Marked r c m t) : Pieces r c m t := by
  induction h with
  | var => exact .nil
  | lam h _ => exact ⟨_, h, .nil⟩
  | app hf ha _ _ => exact ⟨_, _, hf, ha, .nil⟩
  | @mark r c m t _ ih =>
    cases m with
    | var => exact Shell.push ih
    | lam =>
      obtain ⟨_, mb, s⟩ := ih
      exact ⟨_, mb, .push s⟩
    | app =>
      obtain ⟨_, _, mf, ma, s⟩ := ih
      exact ⟨_, _, mf, ma, .push s⟩

private theorem shellType (s : Shell c m t) (base : Omega.HasType d g m a)
    (atC : g[c]? = some polyId) : Omega.HasType d g t a := by
  have ident : Omega.HasType d g (.var c) polyId := .var atC polyKind
  have fn : Omega.HasType d g (.var c) (.arr a a) := .inst ident (resultKind base)
  induction s with
  | nil => exact base
  | push _ ih => exact .app fn ih

theorem marksType (h : Omega.HasType d g m a) (mark : Marked r c m t)
    (keep : ∀ i b, g[i]? = some b → g'[r i]? = some b) (atC : g'[c]? = some polyId) :
    Omega.HasType d g' t a := by
  induction h generalizing r c t g' with
  | var atIndex k => exact shellType (piecesOf mark) (.var (keep _ _ atIndex) k) atC
  | lam k _ ih =>
    obtain ⟨_, mb, shell⟩ := piecesOf mark
    apply shellType shell (.lam k (ih mb ?_ atC)) atC
    intro i b entry
    cases i with
    | zero => exact entry
    | succ n => exact keep n b entry
  | app _ _ ihf iha =>
    obtain ⟨_, _, mf, ma, shell⟩ := piecesOf mark
    exact shellType shell (.app (ihf mf keep atC) (iha ma keep atC)) atC
  | gen _ ih =>
    apply Omega.HasType.gen
    apply ih mark
    · intro i b e
      simp only [List.getElem?_map, Option.map_eq_some_iff] at e ⊢
      obtain ⟨v, hv, he⟩ := e
      exact ⟨v, keep i v hv, he⟩
    · simp [atC, polyId, Omega.Ty.rename, upRen]
  | inst _ k ih => exact .inst (ih mark keep atC) k
  | conv _ eq k ih => exact .conv (ih mark keep atC) eq k

/-- Use one polymorphic identity assumption at all marked occurrences, even
    under constructor generalization and at unrelated higher-kinded types. -/
theorem wrapOmega (marked : Marked Nat.succ 0 m t) (h : Omega.HasType d g m a) :
    Omega.HasType d g (wrap t) a := by
  have lifted := marksType (g' := polyId :: g) h marked (fun _ _ e => e) rfl
  apply Omega.HasType.app (.lam polyKind lifted)
  apply Omega.HasType.gen
  apply Omega.HasType.lam (.var rfl)
  exact .app (.lam (.var rfl) (.var rfl (.var rfl))) (.var rfl (.var rfl))

/-- Every μ type is opaque on introduction. No restriction on fold count or body. -/
inductive FoldOnly : List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → valid a = true → FoldOnly g (.var i) a
  | lam : valid a = true → FoldOnly (a :: g) m b → FoldOnly g (.lam m) (.arr a b)
  | app : FoldOnly g f (.arr a b) → FoldOnly g u a → FoldOnly g (.app f u) b
  | fold : valid (.mu b) = true → FoldOnly g m (unfoldBody b) → FoldOnly g m (.mu b)

theorem foldOnlyPositive (h : FoldOnly g m a) : HasType g m a := by
  induction h with
  | var found ok => exact .var found ok
  | lam ok _ ih => exact .lam ok ih
  | app _ _ ihf ihu => exact .app ihf ihu
  | fold ok _ ih => exact .fold ok ih

def indexKind : Ty → Omega.Kind
  | .arr a b => .arr (indexKind a) (indexKind b)
  | .var _ | .mu _ => .star

/-- Closed constructor E_A. In the arrow case its bound variables are f and i. -/
def family : Ty → Omega.Ty
  | .arr a b => .abs (.arr (indexKind a) (indexKind b)) (.all (indexKind a)
      (.arr (.app (family a) (.var 0)) (.app (family b) (.app (.var 1) (.var 0)))))
  | .var _ | .mu _ => .abs .star (.var 0)

abbrev atIndex (a : Ty) (i : Omega.Ty) := Omega.Ty.app (family a) i

theorem familyKind (a : Ty) : Omega.HasKind d (family a) (.arr (indexKind a) .star) := by
  induction a generalizing d with
  | var | mu => exact .abs (.var rfl)
  | arr a b ha hb => exact .abs (.all (.arr (.app ha (.var rfl)) (.app hb (.app (.var rfl) (.var rfl)))))

theorem familyRen (a : Ty) (r : Nat → Nat) : (family a).rename r = family a := by
  induction a generalizing r with
  | var | mu => rfl
  | arr a b ha hb => simp [family, Omega.Ty.rename, upRen, ha, hb]

private theorem familySub (a : Ty) (s : Nat → Omega.Ty) : (family a).subst s = family a := by
  induction a generalizing s with
  | var | mu => rfl
  | arr a b ha hb => simp [family, Omega.Ty.subst, Omega.liftSub, Omega.Ty.rename, ha, hb]

private theorem cancelRen (t : Omega.Ty) (r : Nat → Nat) (s : Nat → Omega.Ty)
    (cancel : ∀ i, s (r i) = .var i) : (t.rename r).subst s = t := by
  induction t generalizing r s with
  | var i => exact cancel i
  | arr _ _ ha hb | app _ _ ha hb =>
    simp [Omega.Ty.rename, Omega.Ty.subst, ha r s cancel, hb r s cancel]
  | abs _ _ ih | all _ _ ih =>
    simp only [Omega.Ty.rename, Omega.Ty.subst]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ n => simp [upRen, Omega.liftSub, cancel, Omega.Ty.rename]

private theorem liftKind (k : Omega.HasKind d t j) : Omega.HasKind (l :: d) (t.rename Nat.succ) j :=
  renameKind k Nat.succ (fun _ _ e => e)

private def view (a b : Ty) (f : Omega.Ty) : Omega.Ty :=
  .all (indexKind a) (.arr (atIndex a (.var 0)) (atIndex b (.app (f.rename Nat.succ) (.var 0))))

theorem openArrow (a b : Ty) (f : Omega.Ty) :
    Omega.Conv (atIndex (.arr a b) f) (view a b f) := by
  apply Omega.Conv.trans Omega.Conv.beta
  simp only [view, atIndex, Omega.instantiate, Omega.Ty.subst, Omega.liftSub, familySub]
  exact .refl

private theorem viewKind (hf : Omega.HasKind d f (.arr (indexKind a) (indexKind b))) :
    Omega.HasKind d (view a b f) .star :=
  .all (.arr (.app (familyKind a) (.var rfl)) (.app (familyKind b) (.app (liftKind hf) (.var rfl))))

/-- Specialize an indexed function at the actual argument constructor before supplying a term. -/
theorem indexedArrowAt (hf : Omega.HasType d g m (atIndex (.arr a b) f))
    (kf : Omega.HasKind d f (.arr (indexKind a) (indexKind b)))
    (ki : Omega.HasKind d i (indexKind a)) :
    Omega.HasType d g m (.arr (atIndex a i) (atIndex b (.app f i))) := by
  have opened := Omega.HasType.conv hf (openArrow a b f) (viewKind kf)
  have applied := Omega.HasType.inst opened ki
  have back : Omega.instantiate (f.rename Nat.succ) i = f :=
    cancelRen f Nat.succ _ (fun _ => rfl)
  simp only [Omega.instantiate] at back
  simpa only [Omega.instantiate, Omega.Ty.subst, familySub, back] using applied

private theorem useArrow (hf : Omega.HasType d g m (atIndex (.arr a b) f))
    (kf : Omega.HasKind d f (.arr (indexKind a) (indexKind b)))
    (hu : Omega.HasType d g u (atIndex a i)) (ki : Omega.HasKind d i (indexKind a)) :
    Omega.HasType d g (.app m u) (atIndex b (.app f i)) :=
  .app (indexedArrowAt hf kf ki) hu

theorem closeArrow {j : Omega.Ty}
    (kj : Omega.HasKind (indexKind a :: d) j (indexKind b))
    (bodyProof : Omega.HasType (indexKind a :: d)
      (atIndex a (.var 0) :: g.map (Omega.Ty.rename Nat.succ)) m (atIndex b j)) :
    Omega.HasType d g (.lam m) (atIndex (.arr a b) (.abs (indexKind a) j)) := by
  have gen := Omega.HasType.gen (Omega.HasType.lam (.app (familyKind a) (.var rfl)) bodyProof)
  have back : Omega.instantiate (j.rename (upRen Nat.succ)) (.var 0) = j :=
    cancelRen j (upRen Nat.succ) _ (fun i => by cases i <;> rfl)
  have beta : Omega.Conv (.app ((Omega.Ty.abs (indexKind a) j).rename Nat.succ) (.var 0)) j := by
    simpa only [Omega.Ty.rename, back] using
      (Omega.Conv.beta (k := indexKind a) (b := j.rename (upRen Nat.succ)) (a := .var 0))
  exact .conv gen (.trans (.all (.arr .refl (.app .refl beta.sym))) (openArrow a b _).sym)
    (.app (familyKind (.arr a b)) (.abs kj))

/-- Each term assumption gets one tag at the kind of its source type. -/
def IndexAssignment (d : List Omega.Kind) (g : List Ty) (e : List Omega.Ty) : Prop :=
  ∀ (n : Nat) a, g[n]? = some a → ∃ i, Omega.HasKind d i (indexKind a) ∧ e[n]? = some (atIndex a i)

private theorem extendAssignment (hs : IndexAssignment d g e) :
    IndexAssignment (indexKind a :: d) (a :: g) (atIndex a (.var 0) :: e.map (Omega.Ty.rename Nat.succ)) := by
  intro n b eq
  cases n with
  | zero =>
    simp at eq
    subst b
    exact ⟨_, .var rfl, rfl⟩
  | succ n =>
    obtain ⟨i, ki, atI⟩ := hs n b eq
    exact ⟨_, liftKind ki, by simp [atI, atIndex, Omega.Ty.rename, familyRen]⟩

theorem indexedTranslation (h : FoldOnly g m a) (hs : IndexAssignment d g e) :
    ∃ i, Omega.HasKind d i (indexKind a) ∧ Omega.HasType d e m (atIndex a i) := by
  induction h generalizing d e with
  | var atN _ =>
    obtain ⟨i, k, found⟩ := hs _ _ atN
    exact ⟨i, k, .var found (.app (familyKind _) k)⟩
  | lam _ _ ih =>
    obtain ⟨j, k, h⟩ := ih (extendAssignment hs)
    exact ⟨_, .abs k, closeArrow k h⟩
  | app _ _ ihf ihu =>
    obtain ⟨f, kf, hf⟩ := ihf hs
    obtain ⟨i, ki, hu⟩ := ihu hs
    exact ⟨_, .app kf ki, useArrow hf kf hu ki⟩
  | @fold b _ _ _ _ ih =>
    obtain ⟨j, k, h⟩ := ih hs
    have proper := Omega.HasKind.app (familyKind (unfoldBody b)) k
    exact ⟨_, proper, .conv h (Omega.Conv.beta (k := .star) (b := .var 0) (a := atIndex (unfoldBody b) j)).sym (.app (familyKind (.mu b)) proper)⟩

private def seed : Omega.Kind → Omega.Ty
  | .star => polyId
  | .arr k j => .abs k (seed j)

private theorem seedKind (k : Omega.Kind) : Omega.HasKind d (seed k) k := by
  induction k generalizing d with
  | star => exact polyKind
  | arr _ _ _ ih => exact .abs ih

theorem foldOnlyTypable (h : FoldOnly g m a) : Omega.Typable m := by
  let entry := fun t => atIndex t (seed (indexKind t))
  have hs : IndexAssignment [] g (g.map entry) := by
    intro n t found
    exact ⟨_, seedKind _, by simp [entry, found]⟩
  obtain ⟨_, _, derived⟩ := indexedTranslation h hs
  refine ⟨[], g.map entry, _, ?_, derived⟩
  intro t ht
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
  exact .app (familyKind b) (seedKind (indexKind b))

/-- Application trees of Church numerals, before any term reduction. -/
inductive NumeralTree where
  | numeral (n : Nat)
  | app (left right : NumeralTree)

def iterateVar : Nat → Term
  | 0 => .var 0
  | n+1 => .app (.var 1) (iterateVar n)

def NumeralTree.term : NumeralTree → Term
  | .numeral n => .lam (.lam (iterateVar n))
  | .app l r => .app l.term r.term

/-- λx.(λz.z)(λy.x), an identity expansion of K. -/
def expandedK : Term := .lam (.app Term.identity (.lam (.var 1)))

private inductive Simple : List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → valid a = true → Simple g (.var i) a
  | lam : valid a = true → Simple (a :: g) m b → Simple g (.lam m) (.arr a b)
  | app : Simple g f (.arr a b) → Simple g u a → Simple g (.app f u) b

private theorem simpleUnfold (h : Simple g m a) : UnfoldOnly g m a := by
  induction h with
  | var e k => exact .var e k
  | lam k _ ih => exact .lam k ih
  | app _ _ hf hu => exact .app hf hu

private theorem simpleFold (h : Simple g m a) : FoldOnly g m a := by
  induction h with
  | var e k => exact .var e k
  | lam k _ ih => exact .lam k ih
  | app _ _ hf hu => exact .app hf hu

private theorem numeralTreeSimple (t : NumeralTree) (a : Ty) (ok : valid a = true) :
    Simple g t.term (endo (endo a)) := by
  induction t generalizing a with
  | numeral n =>
    have okf : valid (endo a) = true := by simp [valid, ok]
    apply Simple.lam okf
    apply Simple.lam ok
    induction n with
    | zero => exact .var rfl ok
    | succ _ ih => exact .app (.var rfl okf) ih
  | app _ _ left right => exact .app (left (endo a) (by simp [valid, ok])) (right a ok)

/-- Ordinary numerals can be instantiated at any valid positive carrier
    throughout an unreduced tree of numeral applications. -/
theorem numeralTreeSource (t : NumeralTree) (a : Ty) (ok : valid a = true) :
    HasType g t.term (endo (endo a)) :=
  foldOnlyPositive (simpleFold (numeralTreeSimple t a ok))

theorem treeOneFold (t : NumeralTree) : OneFold [] (.app t.term expandedK) (endo stream) := by
  apply OneFold.arg (simpleUnfold (numeralTreeSimple t stream rfl))
  apply OneFold.lam rfl
  exact .site (.lam rfl (.var rfl rfl)) (.lam rfl (.var rfl rfl))

theorem treeOmega (t : NumeralTree) : Omega.Typable (.app t.term expandedK) := by
  apply foldOnlyTypable (g := []) (a := endo stream)
  apply FoldOnly.app (simpleFold (numeralTreeSimple t stream rfl))
  apply FoldOnly.lam rfl
  exact .app (.lam rfl (.var rfl rfl)) (.fold (b := body) rfl (.lam rfl (.var rfl rfl)))

theorem expanded22KOneFold : OneFold [] (.app (.app Term.two Term.two) expandedK) (endo stream) :=
  treeOneFold (.app (.numeral 2) (.numeral 2))

theorem expanded22KOmega : Omega.Typable (.app (.app Term.two Term.two) expandedK) :=
  treeOmega (.app (.numeral 2) (.numeral 2))

/-- Apply the generic translation directly to the original published subject. -/
theorem original22KOmega : Omega.Typable Term.twoTwoK := by
  apply foldOnlyTypable (g := []) (a := endo stream)
  have iter := simpleFold (numeralTreeSimple (g := []) (.app (.numeral 2) (.numeral 2)) stream rfl)
  exact .app iter (.lam rfl (.fold (b := body) rfl (.lam rfl (.var rfl rfl))))

/-- (2 (λr.r a)) (λy.x), in the open term context [a,x]. -/
def twicePeel : Term := .app (.app Term.two (.lam (.app (.var 0) (.var 1)))) (.lam (.var 2))

theorem twicePeelOneFold : OneFold [atom, stream] twicePeel stream := by
  apply OneFold.site
  · apply UnfoldOnly.app (simpleUnfold (numeralTreeSimple (.numeral 2) stream rfl))
    exact .lam rfl (.app (.unfold (b := body) (.var rfl rfl)) (.var rfl rfl))
  · exact .lam rfl (.var rfl rfl)

private abbrev qAtom := Omega.Ty.var 0
private abbrev answer := Omega.Ty.var 1
private abbrev tailTy := Omega.Ty.arr qAtom answer
private abbrev seedTy := Omega.Ty.arr qAtom tailTy
private abbrev peelTy := Omega.Ty.all .star (.arr (.arr (.var 1) (.var 0)) (.var 0))

/-- All quantifiers in this derivation bind proper types. -/
theorem twicePeelOmega :
    Omega.HasType [.star, .star] [qAtom, tailTy] twicePeel answer := by
  let d := [Omega.Kind.star, .star]
  let g := [qAtom, tailTy]
  have qk : Omega.HasKind d qAtom .star := .var rfl
  have bk : Omega.HasKind d answer .star := .var rfl
  have tk : Omega.HasKind d tailTy .star := .arr qk bk
  have sk : Omega.HasKind d seedTy .star := .arr qk tk
  have pk : Omega.HasKind d peelTy .star := .all (.arr (.arr (.var rfl) (.var rfl)) (.var rfl))
  have two : Omega.HasType d g Term.two (.arr peelTy (.arr seedTy answer)) := by
    apply Omega.HasType.lam pk
    apply Omega.HasType.lam sk
    have fn : Omega.HasType d (seedTy :: peelTy :: g) (.var 1) peelTy := .var rfl pk
    have inner : Omega.HasType d _ (.var 1) (.arr seedTy tailTy) := .inst fn tk
    have outer : Omega.HasType d _ (.var 1) (.arr tailTy answer) := .inst fn bk
    exact .app outer (.app inner (.var rfl sk))
  have peel : Omega.HasType d g (.lam (.app (.var 0) (.var 1))) peelTy := by
    apply Omega.HasType.gen
    apply Omega.HasType.lam (.arr (.var rfl) (.var rfl))
    exact .app (.var rfl (.arr (.var rfl) (.var rfl))) (.var rfl (.var rfl))
  exact .app (.app two peel) (.lam qk (.var rfl tk))

end Problem5.Work.Q012
