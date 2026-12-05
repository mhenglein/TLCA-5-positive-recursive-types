import Problem5.Work.Q078IdentityOriginal

namespace Problem5.Work.Q078Kestrel

open Omega Q006Confluence Q043ConsumerSets Q048OpenTails
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context contract redex)
open Q062PrincipalGraph (Occ embedSite RawBounded RawScope ArrowAt)
open Q062OneConflict (packageRen)
open Q062SpineReplay (liftGen)
open Q071Principal
open Q071ProducerEdges
open Q072CanonicalCut (Laws)
open Q078IdentityTyping
open Q076Contraction (slot operand)

/-- A shared strict-System-F scheme for the first projection.

    The first argument is arbitrary.  The second argument is universally
    quantified so that the retained first argument can be returned at one
    more package slot. -/
abbrev kestrelScheme : Ty :=
  .all .star (.arr (.var 0) (.all .star (.arr (.var 0) (.var 1))))

private theorem kestrelStable : kestrelScheme.rename Nat.succ = kestrelScheme := by
  simp [kestrelScheme, Ty.rename, upRen]

private theorem kestrelProper : Proper d kestrelScheme := by
  exact .all (.arr (.var rfl) (.all (.arr (.var rfl) (.var rfl))))

/-- The literal K inhabits the shared scheme in every kind and term context. -/
theorem kestrelAtScheme : SystemF d g Term.kestrel kestrelScheme := by
  exact .gen (.lam (.var rfl) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))

/-- Applying the shared K declaration to any finite package spends one slot. -/
private theorem kestrelCall {d : List Kind} {g : List Ty} {f u : Term} {n : Nat}
    (hf : SystemF d g f kestrelScheme)
    (hu : SystemF d g u (packageTy n)) :
    SystemF d g (.app f u) (packageTy (n + 1)) := by
  apply SystemF.gen
  have fn := liftGen hf
  rw [kestrelStable] at fn
  have arg := liftGen hu
  rw [packageRen] at arg
  have fresh : Proper (.star :: d) (.var 0) := .var rfl
  have op := fn.inst (properPrefix n fresh)
  have opened := openPackage arg fresh
  have applied := op.app opened
  simpa [kestrelScheme, packageTy, prefixTy, instantiate, Ty.subst,
    liftSub, tySR, tyIdentity] using applied

/-- K is a package caller for the selected-supplier reconstruction. -/
theorem kestrelCaller : PackageCaller kestrelScheme :=
  ⟨kestrelStable, by intro d; exact kestrelProper,
    fun hf hu => ⟨_, kestrelCall hf hu⟩⟩

private def follow (p : Occ M m) : {n : Term} → Occ m n → Occ M n
  | _, .here => p
  | _, .body q => .body (follow p q)
  | _, .fn q => .fn (follow p q)
  | _, .arg q => .arg (follow p q)

private theorem atFollow (p : Occ M m) (q : Occ m n) (s : Site n) :
    embedSite (follow p q) s = embedSite p (embedSite q s) := by
  induction q with
  | here => rfl
  | body _ ih => exact ih (.body s)
  | fn _ ih => exact ih (.fn s)
  | arg _ ih => exact ih (.arg s)

private def holeOcc (m : Term) : (c : Context) → Occ (c.fill m) m
  | .hole => .here
  | .lam c => follow (.body .here) (holeOcc m c)
  | .left c _ => follow (.fn .here) (holeOcc m c)
  | .right _ c => follow (.arg .here) (holeOcc m c)

private theorem atHole (c : Context) (s : Site m) :
    embedSite (holeOcc m c) s = slot c s := by
  induction c with
  | hole => rfl
  | lam c ih => exact (atFollow (.body .here) (holeOcc m c) s).trans (congrArg Site.body ih)
  | left c arg ih => exact (atFollow (.fn .here) (holeOcc m c) s).trans (congrArg Site.fn ih)
  | right fn c ih => exact (atFollow (.arg .here) (holeOcc m c) s).trans (congrArg Site.arg ih)

private theorem lawsAt (bound : RawBounded 0 M) (p : Occ M m) (scope : RawScope M p ss) :
    Laws (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M))
      (ss.map (vertex (Literal M))) m (fun s => vertex (Literal M) (embedSite p s)) := by
  induction m generalizing ss with
  | var i =>
    obtain ⟨s,loc⟩ := Q062PrincipalGraph.rawScopeVarLookup bound scope
    have eq : vertex (Literal M) (embedSite p .result) = vertex (Literal M) s :=
      Quotient.sound (Same.binder ⟨_,p,ss,scope,loc,rfl⟩)
    simpa [Laws,loc] using (congrArg some eq.symm)
  | lam b ih =>
    exact ⟨⟨_,⟨b,p,rfl⟩,rfl⟩,.site (Q062PrincipalGraph.liftArrowAt p ArrowAt.lam),
      ih (.body p) (.body scope)⟩
  | app f u ihf ihu =>
    exact ⟨⟨f,u,p,rfl⟩,.site (Q062PrincipalGraph.liftArrowAt p ArrowAt.app),
      ihf (.fn p) (.fn scope),ihu (.arg p) (.arg scope)⟩

private theorem lawsInHole (C : Context) {l : Site (C.fill m) → V}
    (laws : Laws e prod use g (C.fill m) l) :
    ∃ ctx, Laws e prod use ctx m (fun s => l (slot C s)) := by
  induction C generalizing g with
  | hole => exact ⟨g,laws⟩
  | lam C ih => exact ih laws.2.2
  | left C _ ih => exact ih laws.2.2.1
  | right _ C ih => exact ih laws.2.2.2

/-! The remaining graph premise is isolated below.  It is the K analogue of
    `Q078IdentityTyping.diagonalInput`: selection travels through both literal
    producer edges of λu v.u, so the retained first input is selected and low. -/

theorem kestrelFirstInput
    (edge : V → V → V → Prop) (prod use : V → Prop) (q a b c : V)
    (madeQ : prod q) (madeB : prod b) (outer : edge q a b) (inner : edge b c a)
    (det : FunctionalOn edge prod) :
    FirstInput edge prod use q := by
  intro S L rules selected
  have highB := rules.body madeQ selected outer
  have highA := rules.body madeB highB inner
  have lowA : L a := rules.input madeQ selected outer highA |>.2
  have notLowQ : ¬ L q := rules.input madeQ selected outer highA |>.1
  refine ⟨notLowQ, ?_⟩
  intro x y qedge
  obtain ⟨rfl, rfl⟩ := det madeQ qedge outer
  exact ⟨highA, lowA⟩

/-- The K redex is typable in strict System F whenever its selected operand is
    used as the first argument of the canonical K graph.  The theorem keeps
    the original term unchanged and therefore includes bare K occurrences in
    any surrounding context. -/
theorem kestrelOriginal (c : Context)
    (pos : Positive.HasType [] (c.fill (redex b Term.kestrel)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b Term.kestrel)))
    (needed : Selected (c.fill (redex b Term.kestrel))
      (operand c b Term.kestrel)) :
    ∃ out, Proper [] out ∧
      SystemF [] [] (c.fill (redex b Term.kestrel)) out := by
  let M := c.fill (redex b Term.kestrel)
  let l := Literal M
  have laws := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨g,localLaws⟩ := lawsInHole c laws
  let atK := fun (s : Site Term.kestrel) => vertex l (slot c (.arg s))
  have kLaws : Laws (Edge l) (Producer l) (Call l) g Term.kestrel atK :=
    localLaws.2.2.2
  have alias : atK .binder = atK (.body (.body .result)) :=
    Option.some.inj kLaws.2.2.2.2
  have outerEdge : Edge l (atK .result) (atK .binder) (atK (.body .result)) :=
    kLaws.2.1
  have innerEdge : Edge l (atK (.body .result)) (atK (.body .binder)) (atK .binder) := by
    simpa only [alias] using kLaws.2.2.2.1
  let p := holeOcc (redex b Term.kestrel) c
  have distinctOuter : atK .result ≠ vertex l (slot c (.fn .result)) := by
    intro eq
    have heq : vertex l (slot c (.fn .result)) = Q075RedexSites.redexHead p :=
      congrArg (vertex l) (atHole c (.fn .result)).symm
    have clash := (Q075RedexSites.redexClass (eq.trans heq)).trans (atHole c _)
    have inj (C : Context) {m : Term} : Function.Injective (slot (m := m) C) := by
      induction C with
      | hole => exact fun _ _ h => h
      | lam _ ih => exact fun _ _ h => ih (Site.body.inj h)
      | left _ _ ih => exact fun _ _ h => ih (Site.fn.inj h)
      | right _ _ ih => exact fun _ _ h => ih (Site.arg.inj h)
    cases inj c clash
  have distinctInner : atK (.body .result) ≠ vertex l (slot c (.fn .result)) := by
    intro eq
    have heq : vertex l (slot c (.fn .result)) = Q075RedexSites.redexHead p :=
      congrArg (vertex l) (atHole c (.fn .result)).symm
    have clash := (Q075RedexSites.redexClass (eq.trans heq)).trans (atHole c _)
    have inj (C : Context) {m : Term} : Function.Injective (slot (m := m) C) := by
      induction C with
      | hole => exact fun _ _ h => h
      | lam _ ih => exact fun _ _ h => ih (Site.body.inj h)
      | left _ _ ih => exact fun _ _ h => ih (Site.fn.inj h)
      | right _ _ ih => exact fun _ _ h => ih (Site.arg.inj h)
    cases inj c clash
  let h := Q075RedexSites.redexHead p
  have heq : h = vertex l (slot c (.fn .result)) :=
    congrArg (vertex l) (atHole c (.fn .result))
  have notOuter : atK .result ≠ h := by
    intro eq
    apply distinctOuter
    exact eq.trans heq
  have notInner : atK (.body .result) ≠ h := by
    intro eq
    apply distinctInner
    exact eq.trans heq
  have det : FunctionalOn (Edge l) (fun v => Producer l v ∧ v ≠ h) := by
    intro v a b x y made first second
    exact deterministic l made.1 first second
  have firstH : FirstInput (Edge l) (fun v => Producer l v ∧ v ≠ h)
      (Call l) (atK .result) :=
    kestrelFirstInput (edge := Edge l)
      (prod := fun v => Producer l v ∧ v ≠ h) (use := Call l)
      (q := atK .result) (a := atK .binder) (b := atK (.body .result))
      (c := atK (.body .binder))
      ⟨kLaws.1,notOuter⟩ ⟨kLaws.2.2.1,notInner⟩ outerEdge innerEdge det
  apply Q078IdentityOriginal.supplierOriginal c pos two needed kestrelCaller kestrelAtScheme
  change FirstInput (Edge l)
    (fun v => Producer l v ∧ v ≠ vertex l (slot c (.fn .result)))
    (Call l) (atK .result)
  exact heq ▸ firstH

end Problem5.Work.Q078Kestrel
