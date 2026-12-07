import Problem5.Work.Q076Contraction
import Problem5.Work.Q080DelayedTyping

namespace Problem5.Work.Q080DelayedOriginal

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite ArrowAt RawScope RawBounded)
open Q071Principal
open Q071ProducerEdges
open Q072CanonicalCut (Laws)
open Q039LinearExpansion (Context contract redex)
open Q043ConsumerSets (SystemF Proper)

open Q076Contraction (slot operand holeOcc atHole lawsAt remainingClass)
open Q078PackageInterface (PackageCaller)
open Q080DelayedTyping
open Q048OpenTails (prefixTy)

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
    (scheme : PackageCaller t) (value : ∀ {d g}, SystemF d g u (prefixTy k t))
    (first : Route e (fun v => prod v ∧ v ≠ h) use k (l (slot c (.arg .result))))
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

/-- The classes and edges in this route are those of the original supplied term;
    only the designated external lambda is removed from the producers. -/
abbrev PathAt (c : Context) (b u : Term) (k : Nat) :=
  let m := c.fill (redex b u)
  Route (Edge (Literal m))
    (fun v => Producer (Literal m) v ∧ v ≠ vertex (Literal m) (slot c (.fn .result)))
    (Call (Literal m)) k (operand c b u)

/-- Arbitrarily many unconstrained prefix arguments, in an arbitrary client and surrounding context. -/
theorem delayedOriginal (c : Context) (pos : Positive.HasType [] (c.fill (redex b u)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b u)))
    (needed : Selected (c.fill (redex b u)) (operand c b u))
    (scheme : PackageCaller t) (value : ∀ {d g}, SystemF d g u (prefixTy k t))
    (first : PathAt c b u k) :
    ∃ out, Proper [] out ∧ SystemF [] [] (c.fill (redex b u)) out := by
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
  exact Q080DelayedTyping.typing ann (fun made => deterministic (Literal M) made.1) rules

/-- Obtain pruned incidence laws for the supplied literal itself, including all its binders. -/
theorem supplierLaws (c : Context) (pos : Positive.HasType [] (c.fill (redex b u)) ty) :
    let M := c.fill (redex b u)
    let lab := vertex (Literal M)
    ∃ g, Laws (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ lab (slot c (.fn .result)))
      (Call (Literal M)) g u (fun s => lab (slot c (.arg s))) := by
  let M := c.fill (redex b u)
  let p := holeOcc (redex b u) c
  let lab := vertex (Literal M)
  obtain ⟨g,here⟩ := Q076Contraction.lawsInHole c (lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root)
  have inj {m : Term} (C : Context) : Function.Injective (slot (m := m) C) := by
    induction C with
    | hole => exact fun _ _ e => e
    | lam _ ih => exact fun _ _ e => ih (Site.body.inj e)
    | left _ _ ih => exact fun _ _ e => ih (Site.fn.inj e)
    | right _ _ ih => exact fun _ _ e => ih (Site.arg.inj e)
  have retain (s : Site u) : lab (slot c (.arg s)) ≠ lab (slot c (.fn .result)) := by
    intro eq
    have eq' : lab (slot c (.arg s)) = Q075RedexSites.redexHead p :=
      eq.trans (congrArg lab (atHole c _).symm)
    have bad := inj c ((Q075RedexSites.redexClass eq').trans (atHole c _))
    cases bad
  have prune {m : Term} {l : Site m → Vertex (Literal M)} {g} (laws : Laws (Edge (Literal M))
      (Producer (Literal M)) (Call (Literal M)) g m l) (keep : ∀ s, l s ≠ lab (slot c (.fn .result))) :
      Laws (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ lab (slot c (.fn .result)))
        (Call (Literal M)) g m l := by
    induction m generalizing g with
    | var => exact laws
    | lam m ih => exact ⟨⟨laws.1,keep _⟩,laws.2.1,ih laws.2.2 (fun s => keep (.body s))⟩
    | app f u ihf ihu => exact ⟨laws.1,laws.2.1,ihf laws.2.2.1 (fun s => keep (.fn s)),
        ihu laws.2.2.2 (fun s => keep (.arg s))⟩
  exact ⟨g,prune here.2.2.2 retain⟩

end Problem5.Work.Q080DelayedOriginal
