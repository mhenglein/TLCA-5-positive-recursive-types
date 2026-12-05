import Problem5.Work.Q062LayeredTyping

namespace Problem5.Work.Q062PrincipalGraph

open Q038SourceSemantics
open Q043ConsumerSets
open Q062LayeredTyping
open Q045ConflictOrder (OnlyConflict)

/-! The raw source semantics names a value at every literal syntax site.  The
    graph used by the finite search is the least quotient of those sites which
    respects the arrow equations.  `ArrowAt` records the equations before
    quotienting.  In particular, an application contributes an equation at its
    function site, while a nested equation is lifted through its path. -/

inductive ArrowAt : {m : Term} → Site m → Site m → Site m → Prop where
  | lam {b : Term} :
      ArrowAt (.result : Site (.lam b)) .binder (.body .result)
  | app {f u : Term} :
      ArrowAt (.fn (.result : Site f) : Site (.app f u))
        (.arg (.result : Site u)) (.result : Site (.app f u))
  | body {b : Term} {q a c : Site b} :
      ArrowAt q a c → ArrowAt (.body q) (.body a) (.body c)
  | fn {f u : Term} {q a c : Site f} :
      ArrowAt q a c → ArrowAt (.fn q) (.fn a) (.fn c)
  | arg {f u : Term} {q a c : Site u} :
      ArrowAt q a c → ArrowAt (.arg q) (.arg a) (.arg c)

/-! A link relation is the only term-specific part of the quotient.  For a
    closed de Bruijn term it links each variable occurrence to its binder.
    Keeping it as a field makes the quotient reusable for open terms and lets
    the binder-resolution proof be checked independently. -/
structure SiteLink (m : Term) where
  link : Site m → Site m → Prop
  sound : ∀ {g : List Value} {v : Site m → Value},
    RawLaws g m v → ∀ {x y}, link x y → v x = v y

/-! The least equivalence closed under arrow decomposition.  The two
    decomposition constructors are deliberately part of the inductive
    closure: if equivalent heads carry arrow equations, their inputs and
    outputs become equivalent. -/
inductive PrincipalEq {m : Term} (L : SiteLink m) : Site m → Site m → Prop where
  | refl (x : Site m) : PrincipalEq L x x
  | symm {x y : Site m} : PrincipalEq L x y → PrincipalEq L y x
  | trans {x y z : Site m} : PrincipalEq L x y → PrincipalEq L y z → PrincipalEq L x z
  | link {x y : Site m} : L.link x y → PrincipalEq L x y
  | input {x y a c b d : Site m} :
      PrincipalEq L x y → ArrowAt x a b → ArrowAt y c d → PrincipalEq L a c
  | output {x y a c b d : Site m} :
      PrincipalEq L x y → ArrowAt x a b → ArrowAt y c d → PrincipalEq L b d

theorem principalEqEquivalence {m : Term} (L : SiteLink m) :
    Equivalence (PrincipalEq L) := by
  refine ⟨PrincipalEq.refl, ?_, ?_⟩
  · intro x y h
    exact PrincipalEq.symm h
  · intro x y z hxy hyz
    exact PrincipalEq.trans hxy hyz

def principalSetoid {m : Term} (L : SiteLink m) : Setoid (Site m) :=
  Setoid.mk (PrincipalEq L) (principalEqEquivalence L)

def Vertex {m : Term} (L : SiteLink m) := Quotient (principalSetoid L)

def classOf {m : Term} (L : SiteLink m) (s : Site m) : Vertex L :=
  Quotient.mk (principalSetoid L) s

/-! `EdgeRel` is the representative-independent edge relation.  We define it
    before choosing an `Option`-valued edge function.  This avoids choosing a
    syntax representative and exposes the exact uniqueness obligation. -/
def EdgeRel {m : Term} (L : SiteLink m)
    (q : Vertex L) (l r : Vertex L) : Prop :=
  ∃ (s a b : Site m), classOf L s = q ∧ ArrowAt s a b ∧
    classOf L a = l ∧ classOf L b = r

theorem edgeRelFunctional {m : Term} {L : SiteLink m} {q l r l' r' : Vertex L}
    (h₁ : EdgeRel L q l r) (h₂ : EdgeRel L q l' r') : l = l' ∧ r = r' := by
  rcases h₁ with ⟨s, a, b, hs, ha, hla, hra⟩
  rcases h₂ with ⟨t, c, d, ht, hc, hlc, hrd⟩
  have hst : PrincipalEq L s t := Quotient.exact (hs.trans ht.symm)
  have hac : PrincipalEq L a c := PrincipalEq.input hst ha hc
  have hbd : PrincipalEq L b d := PrincipalEq.output hst ha hc
  exact ⟨hla.symm.trans ((Quotient.sound hac).trans hlc),
    hra.symm.trans ((Quotient.sound hbd).trans hrd)⟩

noncomputable def principalEdge {m : Term} (L : SiteLink m) :
    Vertex L → Option (Vertex L × Vertex L) := by
  classical
  intro q
  if h : ∃ p : Vertex L × Vertex L, EdgeRel L q p.1 p.2
  then exact some (Classical.choose h)
  else exact none

theorem principalEdgeSpec {m : Term} {L : SiteLink m} {q : Vertex L}
    {l r : Vertex L} (h : EdgeRel L q l r) :
    principalEdge L q = some (l, r) := by
  classical
  unfold principalEdge
  split <;> rename_i hq
  · have hu := edgeRelFunctional (Classical.choose_spec hq) h
    rcases hu with ⟨hl, hr⟩
    have hp : Classical.choose hq = (l, r) := Prod.ext hl hr
    simp [hp]
  · exact False.elim (hq ⟨(l, r), h⟩)

theorem edgeRelOfPrincipalEdge {m : Term} {L : SiteLink m} {q : Vertex L}
    {l r : Vertex L} (h : principalEdge L q = some (l, r)) :
    EdgeRel L q l r := by
  classical
  unfold principalEdge at h
  split at h <;> rename_i hq
  · have heq : Classical.choose hq = (l, r) := Option.some.inj h
    have hfst : (Classical.choose hq).1 = l := congrArg Prod.fst heq
    have hsnd : (Classical.choose hq).2 = r := congrArg Prod.snd heq
    simpa [hfst, hsnd] using Classical.choose_spec hq
  · contradiction

theorem classRepresentativeExists {m : Term} {L : SiteLink m} (q : Vertex L) :
    ∃ s : Site m, classOf L s = q := by
  refine Quotient.inductionOn q ?_
  intro s
  exact ⟨s, rfl⟩

noncomputable def representative {m : Term} (L : SiteLink m) (q : Vertex L) : Site m :=
  Classical.choose (classRepresentativeExists q)

theorem representativeSpec {m : Term} {L : SiteLink m} (q : Vertex L) :
    classOf L (representative L q) = q :=
  Classical.choose_spec (classRepresentativeExists q)

/-! Each raw arrow equation is sound for every raw assignment. -/
theorem rawArrowOf {m : Term} {g : List Value} {v : Site m → Value}
    (laws : RawLaws g m v) {s a b : Site m} (h : ArrowAt s a b) :
    v s = arrow (v a) (v b) := by
  revert g v
  induction h with
  | lam =>
      intro g v laws
      exact laws.1
  | app =>
      intro g v laws
      exact laws.1
  | body h ih =>
      intro g v laws
      exact ih (v := fun q => v (.body q)) laws.2
  | fn h ih =>
      intro g v laws
      exact ih (v := fun q => v (.fn q)) laws.2.1
  | arg h ih =>
      intro g v laws
      exact ih (v := fun q => v (.arg q)) laws.2.2

theorem principalEqSound {m : Term} {L : SiteLink m} {g : List Value}
    {v : Site m → Value} (laws : RawLaws g m v) :
    ∀ {s t}, PrincipalEq L s t → v s = v t := by
  intro s t h
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | link hlink => exact L.sound laws hlink
  | input hxy ha hb ih =>
      rw [rawArrowOf laws ha, rawArrowOf laws hb] at ih
      exact (arrowInj ih).1
  | output hxy ha hb ih =>
      rw [rawArrowOf laws ha, rawArrowOf laws hb] at ih
      exact (arrowInj ih).2

theorem principalValue {m : Term} {L : SiteLink m} {g : List Value}
    {v : Site m → Value} (laws : RawLaws g m v) :
    ∃ w : Vertex L → Value, ∀ s, w (classOf L s) = v s := by
  classical
  let w : Vertex L → Value := Quotient.lift v (fun s t h => principalEqSound laws h)
  refine ⟨w, ?_⟩
  intro s
  change Quotient.lift v (fun s t h => principalEqSound laws h)
      (Quotient.mk (principalSetoid L) s) = v s
  rfl

theorem principalFits {m : Term} {L : SiteLink m} {g : List Value}
    {v : Site m → Value} (laws : RawLaws g m v) :
    ∃ w : Vertex L → Value, Fits (principalEdge L) w ∧
      ∀ s, w (classOf L s) = v s := by
  classical
  obtain ⟨w, hw⟩ := principalValue (L := L) laws
  have fitsW : Fits (principalEdge L) w := by
    intro q l r hq
    obtain ⟨s, a, b, hs, ha, hla, hra⟩ := edgeRelOfPrincipalEdge hq
    rw [← hs, ← hla, ← hra]
    rw [hw s, hw a, hw b]
    exact rawArrowOf laws ha
  exact ⟨w, fitsW, hw⟩

theorem principalSupported {m : Term} (L : SiteLink m) :
    Supported m (representative L) (principalEdge L) := by
  intro g v laws
  obtain ⟨w, fits, hw⟩ := principalFits (L := L) laws
  intro q l r edge
  have hfit := fits q l r edge
  rw [← representativeSpec (L := L) q, ← representativeSpec (L := L) l,
    ← representativeSpec (L := L) r] at hfit
  rw [hw, hw, hw] at hfit
  exact hfit

/-! Paths make the literal representatives of nested syntax explicit. -/

inductive Occ (M : Term) : Term → Type where
  | here : Occ M M
  | body {b : Term} : Occ M (.lam b) → Occ M b
  | fn {f u : Term} : Occ M (.app f u) → Occ M f
  | arg {f u : Term} : Occ M (.app f u) → Occ M u

def embedSite {M m : Term} : Occ M m → Site m → Site M
  | .here, s => s
  | @Occ.body _ b p, s => embedSite p (.body s)
  | @Occ.fn _ f _ p, s => embedSite p (.fn s)
  | @Occ.arg _ _ u p, s => embedSite p (.arg s)

theorem liftArrowAt {M m : Term} (p : Occ M m) {s a b : Site m}
    (h : ArrowAt s a b) :
    ArrowAt (embedSite p s) (embedSite p a) (embedSite p b) := by
  induction p with
  | here => exact h
  | body p ih => exact ih (ArrowAt.body h)
  | @fn f u p ih => exact ih (ArrowAt.fn (u := u) h)
  | @arg f u p ih => exact ih (ArrowAt.arg (f := f) h)

def principalProducer {M : Term} (L : SiteLink M) (q : Vertex L) : Prop :=
  ∃ (b : Term) (p : Occ M (.lam b)),
    classOf L (embedSite p .result) = q

def principalConsumer {M : Term} (L : SiteLink M) (q : Vertex L) : Prop :=
  ∃ (f u : Term) (p : Occ M (.app f u)),
    classOf L (embedSite (.fn p) .result) = q

theorem lamEdge {M : Term} {L : SiteLink M} {b : Term}
    (p : Occ M (.lam b)) :
    principalEdge L (classOf L (embedSite p .result)) =
      some (classOf L (embedSite p .binder),
        classOf L (embedSite (.body p) .result)) := by
  apply principalEdgeSpec
  refine ⟨embedSite p .result, embedSite p .binder,
    embedSite (.body p) .result, rfl, ?_, rfl, rfl⟩
  change ArrowAt (embedSite p (.result : Site (.lam b)))
    (embedSite p (.binder : Site (.lam b)))
    (embedSite p (.body (.result : Site b)))
  exact liftArrowAt p (ArrowAt.lam (b := b))

theorem appEdge {M : Term} {L : SiteLink M} {f u : Term}
    (p : Occ M (.app f u)) :
    principalEdge L (classOf L (embedSite (.fn p) .result)) =
      some (classOf L (embedSite (.arg p) .result),
        classOf L (embedSite p .result)) := by
  apply principalEdgeSpec
  refine ⟨embedSite (.fn p) .result, embedSite (.arg p) .result,
    embedSite p .result, rfl, ?_, rfl, rfl⟩
  change ArrowAt (embedSite p (.fn (.result : Site f)))
    (embedSite p (.arg (.result : Site u)))
    (embedSite p (.result : Site (.app f u)))
  exact liftArrowAt p (ArrowAt.app (f := f) (u := u))

/-! `Scope` records the exact binder stack of a literal occurrence.  The
    resolver premise below is therefore only a finite family of variable
    equalities, rather than an unrealistically universal statement about all
    contexts. -/

inductive Scope {M : Term} (L : SiteLink M) :
    {m : Term} → Occ M m → List (Vertex L) → Prop where
  | root : Scope L (.here : Occ M M) []
  | body {b : Term} {p : Occ M (.lam b)} {g : List (Vertex L)} :
      Scope L p g →
      Scope L (.body p) (classOf L (embedSite p .binder) :: g)
  | fn {f u : Term} {p : Occ M (.app f u)} {g : List (Vertex L)} :
      Scope L p g → Scope L (.fn p) g
  | arg {f u : Term} {p : Occ M (.app f u)} {g : List (Vertex L)} :
      Scope L p g → Scope L (.arg p) g

/-! The parallel site stack is useful for stating the binder constraint before
    quotienting.  Its mapped vertex stack is definitionally the stack in
    `Scope`. -/

inductive SiteScope {M : Term} (L : SiteLink M) :
    {m : Term} → Occ M m → List (Site M) → Prop where
  | root : SiteScope L (.here : Occ M M) []
  | body {b : Term} {p : Occ M (.lam b)} {ss : List (Site M)} :
      SiteScope L p ss →
      SiteScope L (.body p) (embedSite p .binder :: ss)
  | fn {f u : Term} {p : Occ M (.app f u)} {ss : List (Site M)} :
      SiteScope L p ss → SiteScope L (.fn p) ss
  | arg {f u : Term} {p : Occ M (.app f u)} {ss : List (Site M)} :
      SiteScope L p ss → SiteScope L (.arg p) ss

inductive RawScope (M : Term) :
    {m : Term} → Occ M m → List (Site M) → Prop where
  | root : RawScope M (.here : Occ M M) []
  | body {b : Term} {p : Occ M (.lam b)} {ss : List (Site M)} :
      RawScope M p ss → RawScope M (.body p) (embedSite p .binder :: ss)
  | fn {f u : Term} {p : Occ M (.app f u)} {ss : List (Site M)} :
      RawScope M p ss → RawScope M (.fn p) ss
  | arg {f u : Term} {p : Occ M (.app f u)} {ss : List (Site M)} :
      RawScope M p ss → RawScope M (.arg p) ss

theorem rawScopeOfSiteScope {M : Term} {L : SiteLink M}
    {m : Term} {p : Occ M m} {ss : List (Site M)} :
    SiteScope L p ss → RawScope M p ss := by
  intro h
  induction h with
  | root => exact .root
  | body _ ih => exact .body ih
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih

inductive RawBounded : Nat → Term → Prop where
  | var {i depth : Nat} : i < depth → RawBounded depth (.var i)
  | lam {depth : Nat} {b : Term} :
      RawBounded (depth + 1) b → RawBounded depth (.lam b)
  | app {depth : Nat} {f u : Term} :
      RawBounded depth f → RawBounded depth u → RawBounded depth (.app f u)

theorem rawBoundedOfEquations {g : List Value} {m : Term} {a : Value}
    (h : Equations g m a) : RawBounded g.length m := by
  induction m generalizing g a with
  | var i =>
      obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp h
      exact .var bound
  | lam b ih =>
      obtain ⟨x, y, _, body⟩ := h
      exact .lam (ih body)
  | app f u ihf ihu =>
      obtain ⟨x, fn, arg⟩ := h
      exact .app (ihf fn) (ihu arg)

theorem rawBoundedOfPositive {g : List Positive.Ty} {m : Term} {a : Positive.Ty}
    (h : Positive.HasType g m a) : RawBounded g.length m := by
  simpa using rawBoundedOfEquations (sourceEquations h (fun _ _ => False))

theorem rawScopeBounded {M : Term} {depth : Nat}
    (bounded : RawBounded depth M) :
    ∀ {m : Term} {p : Occ M m} {ss : List (Site M)},
      RawScope M p ss → RawBounded (depth + ss.length) m := by
  intro m p ss hscope
  induction hscope generalizing depth with
  | root => simpa using bounded
  | body hscope ih =>
      have parent := ih bounded
      cases parent with
      | lam body =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using body
  | fn hscope ih =>
      have parent := ih bounded
      cases parent with
      | app fn _ => exact fn
  | arg hscope ih =>
      have parent := ih bounded
      cases parent with
      | app _ arg => exact arg

theorem rawScopeVarLookup {M : Term} (bounded : RawBounded 0 M)
    {i : Nat} {p : Occ M (.var i)} {ss : List (Site M)}
    (hscope : RawScope M p ss) : ∃ s, ss[i]? = some s := by
  have h := rawScopeBounded bounded hscope
  cases h with
  | var bound =>
      let s : Site M := ss[i]'(by simpa using bound)
      exact ⟨s, (List.getElem?_eq_some_iff).2 ⟨by simpa using bound, rfl⟩⟩

theorem rawLawsAt {M : Term} {g : List Value} {v : Site M → Value}
    (laws : RawLaws g M v) :
    ∀ {m : Term} {p : Occ M m} {ss : List (Site M)},
      RawScope M p ss →
        RawLaws (ss.map v ++ g) m (fun q => v (embedSite p q)) := by
  intro m p ss hscope
  revert g v
  induction hscope with
  | root =>
      intro g v laws
      simpa [embedSite] using laws
  | body hscope ih =>
      intro g v laws
      have parent := ih laws
      exact (by
        simpa [embedSite, List.map_cons, List.append_assoc] using parent.2)
  | fn hscope ih =>
      intro g v laws
      have parent := ih laws
      exact (by
        simpa [embedSite] using parent.2.1)
  | arg hscope ih =>
      intro g v laws
      have parent := ih laws
      exact (by
        simpa [embedSite] using parent.2.2)

def LiteralLink (M : Term) (x y : Site M) : Prop :=
  ∃ (i : Nat) (p : Occ M (.var i)) (ss : List (Site M)),
    RawScope M p ss ∧ ss[i]? = some y ∧ x = embedSite p .result

theorem rawLawsLiteralLink {M : Term} {g : List Value} {v : Site M → Value}
    (laws : RawLaws g M v) {x y : Site M} (link : LiteralLink M x y) :
    v x = v y := by
  rcases link with ⟨i, p, ss, scope, lookup, rfl⟩
  have rawAt := rawLawsAt laws scope
  obtain ⟨bound, hval⟩ := List.getElem?_eq_some_iff.mp lookup
  have context : (ss.map v ++ g)[i]? = some (v y) := by
    simp [List.getElem?_append, bound]
    rw [hval]
  have occurrence : (ss.map v ++ g)[i]? =
      some (v (embedSite p .result)) := rawAt
  exact Option.some.inj (occurrence.symm.trans context)

def literalSiteLink (M : Term) : SiteLink M where
  link := LiteralLink M
  sound := by
    intro g v laws x y h
    exact rawLawsLiteralLink laws h

def VarResolved {M : Term} (L : SiteLink M) : Prop :=
  ∀ {i : Nat} {p : Occ M (.var i)} {g : List (Vertex L)},
    Scope L p g → g[i]? = some (classOf L (embedSite p .result))

theorem siteScopeOfScope {M : Term} {L : SiteLink M}
    {m : Term} {p : Occ M m} {g : List (Vertex L)} :
    Scope L p g → ∃ ss : List (Site M), SiteScope L p ss ∧
      g = ss.map (classOf L) := by
  intro h
  induction h with
  | root => exact ⟨[], .root, rfl⟩
  | body _ ih =>
      obtain ⟨ss, hs, rfl⟩ := ih
      exact ⟨_, .body hs, rfl⟩
  | fn _ ih =>
      obtain ⟨ss, hs, rfl⟩ := ih
      exact ⟨_, .fn hs, rfl⟩
  | arg _ ih =>
      obtain ⟨ss, hs, rfl⟩ := ih
      exact ⟨_, .arg hs, rfl⟩

def WellScoped {M : Term} (L : SiteLink M) : Prop :=
  ∀ {i : Nat} {p : Occ M (.var i)} {ss : List (Site M)},
    SiteScope L p ss → ∃ s, ss[i]? = some s

def BinderLinks {M : Term} (L : SiteLink M) : Prop :=
  ∀ {i : Nat} {p : Occ M (.var i)} {ss : List (Site M)} {s : Site M},
    SiteScope L p ss → ss[i]? = some s →
      L.link (embedSite p .result) s

theorem literalWellScoped {M : Term} (bounded : RawBounded 0 M) :
    WellScoped (literalSiteLink M) := by
  intro i p ss scope
  exact rawScopeVarLookup bounded (rawScopeOfSiteScope scope)

theorem literalBinderLinks {M : Term} :
    BinderLinks (literalSiteLink M) := by
  intro i p ss s scope lookup
  exact ⟨i, p, ss, rawScopeOfSiteScope scope, lookup, rfl⟩

theorem varResolvedOfBinderLinks {M : Term} {L : SiteLink M}
    (scopeOk : WellScoped L) (links : BinderLinks L) : VarResolved L := by
  intro i p g scope
  obtain ⟨ss, hss, rfl⟩ := siteScopeOfScope scope
  obtain ⟨s, hs⟩ := scopeOk hss
  have mapped : (ss.map (classOf L))[i]? = some (classOf L s) := by
    simp only [List.getElem?_map, Option.map_eq_some_iff]
    exact ⟨s, hs, rfl⟩
  have hlink := links hss hs
  have hclass : classOf L (embedSite p .result) = classOf L s :=
    Quotient.sound (PrincipalEq.link hlink)
  simp [mapped, hclass]

inductive SyntaxWitness {M : Term} (L : SiteLink M) :
    {m : Term} → (p : Occ M m) → (g : List (Vertex L)) → Prop where
  | var {i : Nat} {p : Occ M (.var i)} {g : List (Vertex L)} :
      g[i]? = some (classOf L (embedSite p .result)) →
      SyntaxWitness L (p := p) (g := g)
  | lam {b : Term} {p : Occ M (.lam b)} {g : List (Vertex L)} :
      SyntaxWitness L (p := .body p)
        (g := classOf L (embedSite p .binder) :: g) →
      SyntaxWitness L (p := p) (g := g)
  | app {f u : Term} {p : Occ M (.app f u)} {g : List (Vertex L)} :
      SyntaxWitness L (p := .fn p) (g := g) →
      SyntaxWitness L (p := .arg p) (g := g) →
      SyntaxWitness L (p := p) (g := g)

theorem buildSyntaxWitness {M : Term} {L : SiteLink M}
    (resolve : VarResolved L) :
    ∀ {m : Term} {p : Occ M m} {g : List (Vertex L)},
      Scope L p g → SyntaxWitness L (p := p) (g := g) := by
  intro m
  induction m with
  | var i =>
      intro p g scope
      exact .var (resolve scope)
  | lam b ih =>
      intro p g scope
      exact .lam (ih (p := .body p) (g := _) (.body scope))
  | app f u ihf ihu =>
      intro p g scope
      exact .app (ihf (p := .fn p) (g := g) (.fn scope))
        (ihu (p := .arg p) (g := g) (.arg scope))

theorem syntaxIncidence {M : Term} {L : SiteLink M}
    {m : Term} {p : Occ M m} {g : List (Vertex L)}
    (h : SyntaxWitness L (p := p) (g := g)) :
    Incidence (principalEdge L) (principalProducer L) (principalConsumer L)
      g m (classOf L (embedSite p .result)) := by
  induction h with
  | var atI => exact .var atI
  | @lam b p g body ih =>
      refine .lam ?_ (lamEdge p) ih
      exact ⟨b, p, rfl⟩
  | @app f u p g fn arg ihf ihu =>
      refine .app ?_ (appEdge p) ihf ihu
      exact ⟨f, u, p, rfl⟩

theorem principalIncidence {M : Term} {L : SiteLink M}
    (resolve : VarResolved L) :
    Incidence (principalEdge L) (principalProducer L) (principalConsumer L)
      [] M (classOf L (.result : Site M)) := by
  exact syntaxIncidence (buildSyntaxWitness resolve (Scope.root (M := M) (L := L)))

theorem literalVarResolvedOfPositive {M : Term} {ty : Positive.Ty}
    (pos : Positive.HasType [] M ty) : VarResolved (literalSiteLink M) := by
  apply varResolvedOfBinderLinks
    (literalWellScoped (rawBoundedOfPositive pos))
  exact literalBinderLinks

theorem literalIncidenceOfPositive {M : Term} {ty : Positive.Ty}
    (pos : Positive.HasType [] M ty) :
    Incidence (principalEdge (literalSiteLink M))
      (principalProducer (literalSiteLink M))
      (principalConsumer (literalSiteLink M))
      [] M (classOf (literalSiteLink M) (.result : Site M)) :=
  principalIncidence (literalVarResolvedOfPositive pos)

theorem positivePrincipalOneConflict {M : Term} {ty : Positive.Ty}
    (pos : Positive.HasType [] M ty)
    {r : Vertex (literalSiteLink M)}
    (only : OnlyConflict (principalEdge (literalSiteLink M))
      (Required (principalEdge (literalSiteLink M))
        (principalProducer (literalSiteLink M))
        (principalConsumer (literalSiteLink M)))
      (principalProducer (literalSiteLink M)) r) :
    ∃ t, Proper [] t ∧ SystemF [] [] M t := by
  exact Q062LayeredTyping.positiveOneConflict
    (literalIncidenceOfPositive pos) pos (principalSupported (literalSiteLink M)) only

end Problem5.Work.Q062PrincipalGraph
