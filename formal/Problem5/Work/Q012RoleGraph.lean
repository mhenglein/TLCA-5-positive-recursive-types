import Problem5.Omega

namespace Problem5.Work.Q012RoleGraph

/-- A leaf stops expansion of the type graph. Only mixed vertices retain
    their two outgoing edges. -/
inductive Shape where
  | neverLam
  | store
  | arr (dom cod : Shape)

/-- An annotation constrains the roles at term constructors. Lookup uses
    one shared shape for every occurrence of a given variable. -/
inductive Annotated : List Shape → Term → Shape → Prop where
  | var : g[n]? = some a → Annotated g (.var n) a
  | storeLam : Annotated (a :: g) m b → Annotated g (.lam m) .store
  | indexedLam : Annotated (a :: g) m b → Annotated g (.lam m) (.arr a b)
  | bottomApp : Annotated g f .neverLam → Annotated g u a → Annotated g (.app f u) b
  | indexedApp : Annotated g f (.arr a b) → Annotated g u a → Annotated g (.app f u) b

private abbrev bottom := Omega.Ty.all .star (.var 0)

private theorem bottomKind : Omega.HasKind d bottom .star := .all (.var rfl)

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

def indexKind : Shape → Omega.Kind
  | .arr a b => .arr (indexKind a) (indexKind b)
  | .store | .neverLam => .star

/-- Closed constructor E_A. In the arrow case its bound variables are f and i. -/
def family : Shape → Omega.Ty
  | .arr a b => .abs (.arr (indexKind a) (indexKind b)) (.all (indexKind a)
      (.arr (.app (family a) (.var 0)) (.app (family b) (.app (.var 1) (.var 0)))))
  | .store => .abs .star (.var 0)
  | .neverLam => .abs .star bottom

abbrev atIndex (a : Shape) (i : Omega.Ty) := Omega.Ty.app (family a) i

private theorem familyKind (a : Shape) : Omega.HasKind d (family a) (.arr (indexKind a) .star) := by
  induction a generalizing d with
  | store => exact .abs (.var rfl)
  | neverLam => exact .abs bottomKind
  | arr a b ha hb => exact .abs (.all (.arr (.app ha (.var rfl)) (.app hb (.app (.var rfl) (.var rfl)))))

private theorem familyRen (a : Shape) (r : Nat → Nat) : (family a).rename r = family a := by
  induction a generalizing r with
  | store | neverLam => rfl
  | arr a b ha hb => simp [family, Omega.Ty.rename, upRen, ha, hb]

private theorem familySub (a : Shape) (s : Nat → Omega.Ty) : (family a).subst s = family a := by
  induction a generalizing s with
  | store | neverLam => rfl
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

private def view (a b : Shape) (f : Omega.Ty) : Omega.Ty :=
  .all (indexKind a) (.arr (atIndex a (.var 0)) (atIndex b (.app (f.rename Nat.succ) (.var 0))))

private theorem openStore (tag : Omega.Ty) : Omega.Conv (atIndex .store tag) tag :=
  Omega.Conv.beta (k := .star) (b := .var 0) (a := tag)

private theorem openArrow (a b : Shape) (f : Omega.Ty) :
    Omega.Conv (atIndex (.arr a b) f) (view a b f) := by
  apply Omega.Conv.trans Omega.Conv.beta
  simp only [view, atIndex, Omega.instantiate, Omega.Ty.subst, Omega.liftSub, familySub]
  exact .refl

private theorem viewKind (hf : Omega.HasKind d f (.arr (indexKind a) (indexKind b))) :
    Omega.HasKind d (view a b f) .star :=
  .all (.arr (.app (familyKind a) (.var rfl)) (.app (familyKind b) (.app (liftKind hf) (.var rfl))))

private theorem useArrow (hf : Omega.HasType d g m (atIndex (.arr a b) f))
    (kf : Omega.HasKind d f (.arr (indexKind a) (indexKind b)))
    (hu : Omega.HasType d g u (atIndex a i)) (ki : Omega.HasKind d i (indexKind a)) :
    Omega.HasType d g (.app m u) (atIndex b (.app f i)) := by
  have opened := Omega.HasType.conv hf (openArrow a b f) (viewKind kf)
  have applied := Omega.HasType.inst opened ki
  have back : Omega.instantiate (f.rename Nat.succ) i = f :=
    cancelRen f Nat.succ _ (fun _ => rfl)
  simp only [Omega.instantiate] at back
  simp only [Omega.instantiate, Omega.Ty.subst, familySub, back] at applied
  exact .app applied hu

private theorem closeArrow {j : Omega.Ty}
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

/-- Each term assumption keeps one tag at the kind of its shape. -/
def IndexAssignment (d : List Omega.Kind) (g : List Shape) (e : List Omega.Ty) : Prop :=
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

private def seed : Omega.Kind → Omega.Ty
  | .star => bottom
  | .arr k j => .abs k (seed j)

private theorem seedKind (k : Omega.Kind) : Omega.HasKind d (seed k) k := by
  induction k generalizing d with
  | star => exact bottomKind
  | arr _ _ _ ih => exact .abs ih

/-- Every assignment to the shared inputs supports a result tag and an
    Fω derivation of the literal annotated subject. -/
theorem translate (h : Annotated g m a) (hs : IndexAssignment d g e) :
    ∃ i, Omega.HasKind d i (indexKind a) ∧ Omega.HasType d e m (atIndex a i) := by
  induction h generalizing d e with
  | var atN =>
    obtain ⟨i, ki, found⟩ := hs _ _ atN
    exact ⟨i, ki, .var found (.app (familyKind _) ki)⟩
  | indexedLam _ ih =>
    obtain ⟨j, kj, body⟩ := ih (extendAssignment hs)
    exact ⟨_, .abs kj, closeArrow kj body⟩
  | @storeLam a _ _ b _ ih =>
    obtain ⟨j, kj, body⟩ := ih (extendAssignment hs)
    have input : Omega.HasKind (indexKind a :: d) (atIndex a (.var 0)) .star :=
      .app (familyKind a) (.var rfl)
    have tag := Omega.HasKind.all (Omega.HasKind.arr input (.app (familyKind b) kj))
    have stored := Omega.HasType.gen (Omega.HasType.lam input body)
    exact ⟨_, tag, .conv stored (openStore _).sym (.app (familyKind .store) tag)⟩
  | indexedApp _ _ ihf ihu =>
    obtain ⟨f, kf, hf⟩ := ihf hs
    obtain ⟨i, ki, hu⟩ := ihu hs
    exact ⟨_, .app kf ki, useArrow hf kf hu ki⟩
  | @bottomApp _ _ _ a b _ _ ihf ihu =>
    obtain ⟨_, _, hf⟩ := ihf hs
    obtain ⟨i, ki, hu⟩ := ihu hs
    have kb := seedKind (d := d) (indexKind b)
    have arrow := Omega.HasKind.arr (.app (familyKind a) ki) (.app (familyKind b) kb)
    have empty := Omega.HasType.conv hf Omega.Conv.beta bottomKind
    exact ⟨_, kb, .app (Omega.HasType.inst empty arrow) hu⟩

theorem annotatedTypable (h : Annotated g m a) : Omega.Typable m := by
  let entry := fun t => atIndex t (seed (indexKind t))
  have hs : IndexAssignment [] g (g.map entry) := by
    intro n t found
    exact ⟨_, seedKind _, by simp [entry, found]⟩
  obtain ⟨_, _, derived⟩ := translate h hs
  refine ⟨[], g.map entry, _, ?_, derived⟩
  intro t ht
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
  exact .app (familyKind b) (seedKind (indexKind b))

/-- The only graph dependencies that contribute to shapes are outgoing
    edges of vertices with both roles. -/
inductive Role where
  | neverLam
  | store
  | mixed
  deriving DecidableEq

structure RankedGraph (V : Type) where
  role : V → Role
  dom : V → V
  cod : V → V
  rank : V → Nat
  descends : ∀ v, role v = .mixed → rank (dom v) < rank v ∧ rank (cod v) < rank v

/-- A topological ranking need only compare two mixed vertices. Terminal
    shapes can have arbitrary outgoing edges, including self-loops. -/
def RankedGraph.ofMixedRank (role : V → Role) (dom cod : V → V) (rank : V → Nat)
    (decreases : ∀ v w, role v = .mixed → role w = .mixed →
      (w = dom v ∨ w = cod v) → rank w < rank v) : RankedGraph V := by
  let height := fun v => if role v = .mixed then rank v + 1 else 0
  refine ⟨role, dom, cod, height, ?_⟩
  intro v hv
  have lower (w : V) (edge : w = dom v ∨ w = cod v) : height w < height v := by
    by_cases hw : role w = .mixed
    · simpa [height, hv, hw] using decreases v w hv hw edge
    · simp [height, hv, hw]
  exact ⟨lower _ (.inl rfl), lower _ (.inr rfl)⟩

def RankedGraph.shape (graph : RankedGraph V) (v : V) : Shape :=
  match _roleAt : graph.role v with
  | .neverLam => .neverLam
  | .store => .store
  | .mixed => .arr (graph.shape (graph.dom v)) (graph.shape (graph.cod v))
termination_by graph.rank v
decreasing_by
  · exact (graph.descends v _roleAt).1
  · exact (graph.descends v _roleAt).2

/-- Local incidence properties of the graph of a term. All occurrences
    of the same binder refer to its one vertex in the context. -/
inductive Realizes (graph : RankedGraph V) : List V → Term → V → Prop where
  | var : g[n]? = some v → Realizes graph g (.var n) v
  | lam : graph.role v ≠ .neverLam → Realizes graph (graph.dom v :: g) m (graph.cod v) →
      Realizes graph g (.lam m) v
  | app : graph.role v ≠ .store → Realizes graph g f v → Realizes graph g u (graph.dom v) →
      Realizes graph g (.app f u) (graph.cod v)

theorem annotate (h : Realizes graph g m v) :
    Annotated (g.map graph.shape) m (graph.shape v) := by
  induction h with
  | var lookup => exact .var (by simp [lookup])
  | @lam v _ _ allowed _ ih =>
    cases roleAt : graph.role v with
    | neverLam => exact False.elim (allowed roleAt)
    | store =>
      rw [RankedGraph.shape, roleAt]
      exact .storeLam ih
    | mixed =>
      rw [RankedGraph.shape, roleAt]
      exact .indexedLam ih
  | @app v _ _ _ allowed _ _ ihf ihu =>
    cases roleAt : graph.role v with
    | neverLam =>
      rw [RankedGraph.shape, roleAt] at ihf
      exact .bottomApp ihf ihu
    | store => exact False.elim (allowed roleAt)
    | mixed =>
      rw [RankedGraph.shape, roleAt] at ihf
      exact .indexedApp ihf ihu

theorem graphTypable (h : Realizes graph g m v) : Omega.Typable m :=
  annotatedTypable (annotate h)

/-- This literal term exercises both application and both lambda cases.
    The self-application vertex has a self-loop outside the mixed subgraph. -/
private inductive ControlVertex where
  | outerFn | operand | self | result

private def controlGraph : RankedGraph ControlVertex where
  role
    | .outerFn => .mixed
    | .operand => .store
    | .self | .result => .neverLam
  dom
    | .outerFn => .operand
    | .operand | .self => .self
    | .result => .result
  cod
    | .outerFn => .operand
    | .operand | .self | .result => .result
  rank
    | .outerFn => 1
    | _ => 0
  descends := by intro v hv; cases v <;> simp_all

theorem cyclicControl : Omega.Typable (.app Term.identity Term.selfApp) := by
  apply graphTypable (graph := controlGraph) (g := []) (v := .operand)
  apply Realizes.app (graph := controlGraph) (v := .outerFn) (by decide)
  · exact .lam (by decide) (.var (n := 0) rfl)
  · apply Realizes.lam (by decide)
    exact Realizes.app (graph := controlGraph) (v := .self) (by decide) (.var (n := 0) rfl) (.var (n := 0) rfl)

end Problem5.Work.Q012RoleGraph
