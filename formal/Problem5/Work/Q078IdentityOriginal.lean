import Problem5.Work.Q076Contraction
import Problem5.Work.Q078IdentityTyping

namespace Problem5.Work.Q078IdentityOriginal

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite ArrowAt RawScope RawBounded)
open Q071Principal
open Q071ProducerEdges
open Q072CanonicalCut (Laws)
open Q039LinearExpansion (Context contract redex)
open Q043ConsumerSets (SystemF Proper)

open Q076Contraction (slot operand)
open Q078IdentityTyping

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

private theorem atHole (c : Context) (s : Site m) : embedSite (holeOcc m c) s = slot c s := by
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

private theorem without (laws : Laws e prod use g m l) (free : ∀ s, l s ≠ h) :
    Marked e (fun v => prod v ∧ v ≠ h) use g m (l .result) := by
  induction m generalizing g with
  | var => exact .var laws
  | lam m ih =>
    exact .lam ⟨laws.1,free _⟩ laws.2.1 (ih laws.2.2 (fun s => free (.body s)))
  | app f u ihf ihu =>
    exact .app laws.1 laws.2.1
      (ihf laws.2.2.1 (fun s => free (.fn s))) (ihu laws.2.2.2 (fun s => free (.arg s)))

private theorem markLaws (c : Context) {l : Site (c.fill (redex b u)) → V}
    (laws : Laws e prod use g (c.fill (redex b u)) l) (det : FunctionalOn e prod)
    (scheme : PackageCaller t) (value : ∀ {d g}, SystemF d g u t)
    (first : FirstInput e (fun v => prod v ∧ v ≠ h) use (l (slot c (.arg .result))))
    (only : ∀ s, l s = h → s = slot c (.fn .result)) :
    Marked e (fun v => prod v ∧ v ≠ h) use g (c.fill (redex b u)) (l .result) := by
  induction c generalizing g with
  | hole =>
    have fn := laws.2.2.1
    have pairs := det fn.1 fn.2.1 laws.2.1
    have ba := without fn.2.2 (h := h) (by
      intro s eq
      have bad := Site.fn.inj (only (.fn (.body s)) eq)
      cases bad)
    rw [pairs.1,pairs.2] at ba
    exact .supply scheme value first ba
  | lam c ih =>
    have retained : l .result ≠ h := by
      intro eq; have bad := only .result eq; contradiction
    exact .lam ⟨laws.1,retained⟩ laws.2.1
      (ih laws.2.2 first (by intro s eq; exact Site.body.inj (only (.body s) eq)))
  | left c u ih =>
    apply Marked.app laws.1 laws.2.1
    · exact ih laws.2.2.1 first (by intro s eq; exact Site.fn.inj (only (.fn s) eq))
    · exact without laws.2.2.2 (by intro s eq; have bad := only (.arg s) eq; contradiction)
  | right f c ih =>
    apply Marked.app laws.1 laws.2.1
    · exact without laws.2.2.1 (by intro s eq; have bad := only (.fn s) eq; contradiction)
    · exact ih laws.2.2.2 first (by intro s eq; exact Site.arg.inj (only (.arg s) eq))

private theorem restoreNeed
    (h : Need e (fun v => prod v ∧ v ≠ gone) use i) : Need e prod use i := by
  induction h with
  | call used => exact .call used
  | result _ made edge ih => exact .result ih made.1 edge

/-- Once a conflicting producer is removed, at most one old class can still conflict. -/
private theorem remainingClass {M : Term} {h x y : Vertex (Literal M)}
    (two : Q073Reduction.AtMostTwo M)
    (bad : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) h x y) :
    ∃ r, ∀ {i a b}, ConflictAt (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h)
      (Need (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h) (Call (Literal M))) i a b → i = r := by
  obtain ⟨l,r,cover⟩ := two
  have old {i a b} (conf : ConflictAt (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h)
      (Need (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h) (Call (Literal M))) i a b) :
      (i = l ∨ i = r) ∧ i ≠ h :=
    ⟨cover ⟨conf.1.1,restoreNeed conf.2.1,conf.2.2.1,restoreNeed conf.2.2.2⟩,conf.1.2⟩
  rcases cover bad with eq | eq
  · exact ⟨r,fun conf => by have v := old conf; grind⟩
  · exact ⟨l,fun conf => by have v := old conf; grind⟩

/-- Number of term binders in scope at the hole of a raw context. -/
def holeDepth : Context → Nat
  | .hole => 0
  | .lam c => holeDepth c + 1
  | .left c _ | .right _ c => holeDepth c

private theorem slotInjective (c : Context) {m : Term} : Function.Injective (slot (m := m) c) := by
  induction c with
  | hole => exact fun _ _ h => h
  | lam _ ih => exact fun _ _ h => ih (Site.body.inj h)
  | left _ _ ih => exact fun _ _ h => ih (Site.fn.inj h)
  | right _ _ ih => exact fun _ _ h => ih (Site.arg.inj h)

private theorem lawsInHole (c : Context) {l : Site (c.fill m) → V}
    (laws : Laws e prod use g (c.fill m) l) :
    ∃ ctx, ctx.length = holeDepth c + g.length ∧ Laws e prod use ctx m (fun s => l (slot c s)) := by
  induction c generalizing g with
  | hole => exact ⟨g,by simp [holeDepth],laws⟩
  | lam c ih =>
    obtain ⟨ctx,len,inner⟩ := ih laws.2.2
    exact ⟨ctx,by simpa [holeDepth,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len,inner⟩
  | left _ _ ih => exact ih laws.2.2.1
  | right _ _ ih => exact ih laws.2.2.2

private theorem packageFillings (c : Context) (pos : Positive.HasType [] (c.fill (redex b u)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b u)))
    (needed : Selected (c.fill (redex b u)) (operand c b u))
    (scheme : PackageCaller t) (value : ∀ {d g}, SystemF d g u t)
    (first : FirstInput (Edge (Literal (c.fill (redex b u))))
      (fun v => Producer (Literal (c.fill (redex b u))) v ∧
        v ≠ vertex (Literal (c.fill (redex b u))) (slot c (.fn .result)))
      (Call (Literal (c.fill (redex b u)))) (operand c b u)) :
    (∃ out, Proper [] out ∧ SystemF [] [] (c.fill (redex b u)) out) ∧
    (∃ out, Proper [] out ∧ SystemF [] (List.replicate (holeDepth c) (Q048OpenTails.packageTy 0))
      (redex b u) out) := by
  let M := c.fill (redex b u)
  let p := holeOcc (redex b u) c
  let h := Q075RedexSites.redexHead p
  have only (s : Site M) (eq : vertex (Literal M) s = h) : s = slot c (.fn .result) :=
    (Q075RedexSites.redexClass eq).trans (atHole c _)
  have heq : h = vertex (Literal M) (slot c (.fn .result)) := congrArg (vertex (Literal M)) (atHole c _)
  have ann := markLaws c (lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root)
    (deterministic (Literal M)) scheme value (heq.symm ▸ first) only
  have needed' : Selected M (vertex (Literal M) (embedSite (.arg p) .result)) := by
    simpa only [embedSite, p, atHole] using needed
  have bad : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) h
      (vertex (Literal M) (embedSite (.arg p) .result)) (vertex (Literal M) (embedSite p .result)) :=
    ⟨⟨_,⟨b,.fn p,rfl⟩,rfl⟩,.call ⟨_,_,p,rfl⟩,.site (Q062PrincipalGraph.liftArrowAt p ArrowAt.app),needed'⟩
  obtain ⟨r,onlyConflict⟩ := remainingClass two bad
  obtain ⟨v,_,laws⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := realized (Literal M) (v := v) laws
  have none : ∀ i j, ¬ Link (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h)
      (Need (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h) (Call (Literal M))) i j := by
    intro i j link
    obtain ⟨a,b',c',d,head,last,path⟩ := link
    obtain rfl : i = j := (onlyConflict head).trans (onlyConflict last).symm
    exact noSelfLink (vals := values) real ⟨_,_,_,_,head,last,path⟩
  obtain ⟨_,rules⟩ := splitOfNoLink none
  constructor
  · exact Q078IdentityTyping.typing ann (fun made => deterministic (Literal M) made.1) rules
  · have allLaws := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
    obtain ⟨g,len,localLaws⟩ := lawsInHole c allLaws
    have inside := markLaws .hole localLaws (deterministic (Literal M)) scheme value
      (heq.symm ▸ first) (by intro s eq; exact slotInjective c (only _ eq))
    have inner := Q078IdentityTyping.typing inside (fun made => deterministic (Literal M) made.1) rules
    simpa [List.map_const',len,Context.fill] using inner

/-- A uniform first-call interface at the actual supplier class suffices in arbitrary surrounding syntax. -/
theorem supplierOriginal (c : Context) (pos : Positive.HasType [] (c.fill (redex b u)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b u)))
    (needed : Selected (c.fill (redex b u)) (operand c b u))
    (scheme : PackageCaller t) (value : ∀ {d g}, SystemF d g u t)
    (first : FirstInput (Edge (Literal (c.fill (redex b u))))
      (fun v => Producer (Literal (c.fill (redex b u))) v ∧
        v ≠ vertex (Literal (c.fill (redex b u))) (slot c (.fn .result)))
      (Call (Literal (c.fill (redex b u)))) (operand c b u)) :
    ∃ out, Proper [] out ∧ SystemF [] [] (c.fill (redex b u)) out :=
  (packageFillings c pos two needed scheme value first).1

private theorem identityFirst (c : Context) (pos : Positive.HasType [] (c.fill (redex b Term.identity)) ty) :
    FirstInput (Edge (Literal (c.fill (redex b Term.identity))))
      (fun v => Producer (Literal (c.fill (redex b Term.identity))) v ∧
        v ≠ vertex (Literal (c.fill (redex b Term.identity))) (slot c (.fn .result)))
      (Call (Literal (c.fill (redex b Term.identity)))) (operand c b Term.identity) := by
  let M := c.fill (redex b Term.identity)
  let l := Literal M
  have laws := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨g,_,localLaws⟩ := lawsInHole c laws
  let atI := fun (s : Site Term.identity) => vertex l (slot c (.arg s))
  have idLaws : Laws (Edge l) (Producer l) (Call l) g Term.identity atI := localLaws.2.2.2
  have diagonal : atI .binder = atI (.body .result) := Option.some.inj idLaws.2.2
  have edge : Edge l (atI .result) (atI .binder) (atI (.body .result)) := idLaws.2.1
  rw [← diagonal] at edge
  let p := holeOcc (redex b Term.identity) c
  have distinct : atI .result ≠ vertex l (slot c (.fn .result)) := by
    intro eq
    have heq : vertex l (slot c (.fn .result)) = Q075RedexSites.redexHead p :=
      congrArg (vertex l) (atHole c _).symm
    have clash := (Q075RedexSites.redexClass (eq.trans heq)).trans (atHole c _)
    cases slotInjective c clash
  intro S L rules yes
  exact diagonalInput (prod := fun v => Producer l v ∧ v ≠ vertex l (slot c (.fn .result)))
    (use := Call l) ⟨idLaws.1,distinct⟩ edge (fun made => deterministic l made.1) rules yes

/-- The literal identity satisfies the first-call condition, including occurrences under binders. -/
theorem identityOriginal (c : Context) (pos : Positive.HasType [] (c.fill (redex b Term.identity)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b Term.identity)))
    (needed : Selected (c.fill (redex b Term.identity)) (operand c b Term.identity)) :
    ∃ out, Proper [] out ∧ SystemF [] [] (c.fill (redex b Term.identity)) out :=
  supplierOriginal c pos two needed identityCaller identityAtScheme (identityFirst c pos)

/-- At the occurrence itself every surrounding free declaration can be bottom simultaneously. -/
theorem identityOpen (c : Context) (pos : Positive.HasType [] (c.fill (redex b Term.identity)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b Term.identity)))
    (needed : Selected (c.fill (redex b Term.identity)) (operand c b Term.identity)) :
    ∃ out, Proper [] out ∧ SystemF [] (List.replicate (holeDepth c) (Q048OpenTails.packageTy 0))
      (redex b Term.identity) out :=
  (packageFillings c pos two needed identityCaller identityAtScheme (identityFirst c pos)).2

end Problem5.Work.Q078IdentityOriginal
