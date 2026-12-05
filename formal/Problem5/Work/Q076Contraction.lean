import Problem5.Work.Q075RedexSites
import Problem5.Work.Q061AliasExpansion
import Problem5.Work.Q068OneWayK

namespace Problem5.Work.Q076Contraction

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite ArrowAt RawScope RawBounded)
open Q071Principal
open Q071ProducerEdges
open Q072CanonicalCut (Laws)
open Q039LinearExpansion (Context contract redex)
open Q043ConsumerSets (SystemF Proper)

/-- The site in the filled term that corresponds to a site in the hole. -/
def slot (c : Context) (s : Site m) : Site (c.fill m) :=
  match c with
  | .hole => s
  | .lam c => .body (slot c s)
  | .left c _ => .fn (slot c s)
  | .right _ c => .arg (slot c s)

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
    Annotations e (fun v => prod v ∧ v ≠ h) use g m (l .result) := by
  induction m generalizing g with
  | var => exact .var laws
  | lam m ih =>
    exact .lam ⟨laws.1,free _⟩ laws.2.1 (ih laws.2.2 (fun s => free (.body s)))
  | app f u ihf ihu =>
    exact .app laws.1 laws.2.1
      (ihf laws.2.2.1 (fun s => free (.fn s))) (ihu laws.2.2.2 (fun s => free (.arg s)))

/-- Transport every retained lambda with its original producer class. -/
private theorem contractLaws (c : Context) {l : Site (c.fill (redex b u)) → V}
    (laws : Laws e prod use g (c.fill (redex b u)) l) (det : FunctionalOn e prod)
    (only : ∀ s, l s = h → s = slot c (.fn .result)) :
    Annotations e (fun v => prod v ∧ v ≠ h) use g (c.fill (contract b u)) (l .result) := by
  induction c generalizing g with
  | hole =>
    have fn := laws.2.2.1
    have pairs := det fn.1 fn.2.1 laws.2.1
    have ba := without fn.2.2 (h := h) (by
      intro s eq
      have bad := Site.fn.inj (only (.fn (.body s)) eq)
      cases bad)
    have ua := without laws.2.2.2 (h := h) (by
      intro s eq
      have bad := only (.arg s) eq
      contradiction)
    rw [pairs.1,pairs.2] at ba
    apply Q073Reduction.substitution ba
    intro i v loc
    cases i with
    | zero => cases loc; exact ua
    | succ j => exact .var loc
  | lam c ih =>
    have retained : l .result ≠ h := by
      intro eq; have bad := only .result eq; contradiction
    exact .lam ⟨laws.1,retained⟩ laws.2.1
      (ih laws.2.2 (by intro s eq; exact Site.body.inj (only (.body s) eq)))
  | left c u ih =>
    apply Annotations.app laws.1 laws.2.1
    · exact ih laws.2.2.1 (by intro s eq; exact Site.fn.inj (only (.fn s) eq))
    · exact without laws.2.2.2 (by intro s eq; have bad := only (.arg s) eq; contradiction)
  | right f c ih =>
    apply Annotations.app laws.1 laws.2.1
    · exact without laws.2.2.1 (by intro s eq; have bad := only (.fn s) eq; contradiction)
    · exact ih laws.2.2.2 (by intro s eq; exact Site.arg.inj (only (.arg s) eq))

abbrev operand (c : Context) (b u : Term) :=
  vertex (Literal (c.fill (redex b u))) (slot c (.arg .result))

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

/-- Contract one selected-operand redex, wherever it occurs, with any number of binder uses. -/
theorem noLinksAfterContraction (c : Context) (pos : Positive.HasType [] (c.fill (redex b u)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b u)))
    (needed : Selected (c.fill (redex b u)) (operand c b u)) :
    ∀ i j, ¬ Linked (c.fill (contract b u)) i j := by
  let M := c.fill (redex b u)
  let p := holeOcc (redex b u) c
  let h := Q075RedexSites.redexHead p
  have only (s : Site M) (eq : vertex (Literal M) s = h) : s = slot c (.fn .result) :=
    (Q075RedexSites.redexClass eq).trans (atHole c _)
  have ann := contractLaws c (lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root)
    (deterministic (Literal M)) only
  have needed' : Selected M (vertex (Literal M) (embedSite (.arg p) .result)) := by
    simpa only [embedSite, p, atHole] using needed
  have bad : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) h
      (vertex (Literal M) (embedSite (.arg p) .result)) (vertex (Literal M) (embedSite p .result)) :=
    ⟨⟨_,⟨b,.fn p,rfl⟩,rfl⟩,.call ⟨_,_,p,rfl⟩,.site (Q062PrincipalGraph.liftArrowAt p ArrowAt.app),needed'⟩
  obtain ⟨r,onlyConflict⟩ := remainingClass two bad
  obtain ⟨v,_,laws⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := realized (Literal M) (v := v) laws
  obtain ⟨f⟩ := Q072CanonicalCut.factor ann (fun made => deterministic (Literal M) made.1)
  intro i j link
  have mapped := Q072CanonicalCut.mapLink f link
  obtain ⟨a,b',c',d,first,last,path⟩ := mapped
  have eq : f.map i = f.map j := (onlyConflict first).trans (onlyConflict last).symm
  have self := eq ▸ (show Link (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h)
      (Need (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h) (Call (Literal M)))
      (f.map i) (f.map j) from ⟨a,b',c',d,first,last,path⟩)
  exact noSelfLink (vals := values) real self

private theorem betaIn (c : Context) : Q013.Beta (c.fill (redex b u)) (c.fill (contract b u)) := by
  induction c with
  | hole => exact .root
  | lam _ ih => exact .lam ih
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

/-- The reduct has a strict System F typing before any further normalization. -/
theorem typedAfterContraction (c : Context) (pos : Positive.HasType [] (c.fill (redex b u)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b u)))
    (needed : Selected (c.fill (redex b u)) (operand c b u)) :
    ∃ t, Proper [] t ∧ SystemF [] [] (c.fill (contract b u)) t :=
  closedNoLinks (Q062PrincipalGraph.rawBoundedOfPositive (Q039LinearExpansion.Source.reduction pos (betaIn c)))
    (noLinksAfterContraction c pos two needed)

/-- Any linear or safely erasing instance types the unchanged subject at the reduct's target type. -/
theorem reversibleOriginal (c : Context) (pos : Positive.HasType [] (c.fill (redex b u)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b u)))
    (needed : Selected (c.fill (redex b u)) (operand c b u))
    (safe : Q039LinearExpansion.Step (redex b u) (contract b u)) :
    ∃ t, Proper [] t ∧ Omega.HasType [] [] (c.fill (redex b u)) t := by
  obtain ⟨t,proper,typed⟩ := typedAfterContraction c pos two needed
  exact ⟨t,proper,Q039LinearExpansion.compatibleExpansion (Q043ConsumerSets.embed typed) (c.liftStep safe)⟩

/-- A variable can supply the exceptional redex under arbitrary binders and with any use count. -/
theorem aliasOriginal (c : Context) (pos : Positive.HasType [] (c.fill (redex b (.var i))) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b (.var i))))
    (needed : Selected (c.fill (redex b (.var i))) (operand c b (.var i))) :
    Omega.Typable (c.fill (redex b (.var i))) := by
  obtain ⟨t,_,typed⟩ := typedAfterContraction c pos two needed
  exact (Q061AliasExpansion.typableIff (Q061AliasExpansion.inContext c (Nat.lt_succ_self i))).mpr
    ⟨[],[],t,by simp,Q043ConsumerSets.embed typed⟩

open Q031FixedObserver (observer occurrences)

private theorem observerDemand (u : Term) :
    Selected (.app observer u) (operand .hole (.app (.var 0) Term.identity) u) := by
  let m := Term.app observer u
  let l := Literal m
  have left : Edge l (vertex l (.fn .result)) (vertex l (.fn .binder))
      (vertex l (.fn (.body .result))) := .site (L := l) (ArrowAt.fn (u := u) (ArrowAt.lam (b := .app (.var 0) Term.identity)))
  have right : Edge l (vertex l (.fn .result)) (vertex l (.arg .result))
      (vertex l .result) := .site (L := l) (ArrowAt.app (f := observer) (u := u))
  have prod : Producer l (vertex l (.fn .result)) := ⟨_,⟨_,.fn .here,rfl⟩,rfl⟩
  have alias : Same l (.fn (.body (.fn .result))) (.fn .binder) :=
    .binder ⟨0,.fn (.body (.fn .here)),[.fn .binder],.fn (.body (.fn .root)),rfl,rfl⟩
  have used : Selected m (vertex l (.fn (.body (.fn .result)))) := .call ⟨_,_,.body (.fn .here),rfl⟩
  have eq : vertex l (.fn (.body (.fn .result))) = vertex l (.arg .result) :=
    (Quotient.sound alias).trans (deterministic l prod left right).1
  rw [eq] at used
  exact used

/-- In the fixed-observer representation any counterexample requires at least three conflict heads. -/
theorem observerNeedsThree (pos : Positive.HasType [] (.app observer u) ty)
    (excluded : ¬ Omega.Typable (.app observer u)) : ¬ Q073Reduction.AtMostTwo (.app observer u) := by
  intro two
  obtain ⟨t,_,ht⟩ := reversibleOriginal (b := .app (.var 0) Term.identity) (u := u)
    .hole pos two (observerDemand u) (.linear (by decide))
  exact excluded ⟨[],[],t,by simp,ht⟩

theorem separationIffObserverThree : Target.Separation ↔
    ∃ b j a, occurrences 0 b = 1 ∧ Q027NormalTest.Normal (.lam b) ∧
      Q031FixedObserver.SimplyTyped [] (.lam b) j ∧ Positive.HasType [] (.app observer (.lam b)) a ∧
      ¬ Q073Reduction.AtMostTwo (.app observer (.lam b)) ∧ ¬ Omega.Typable (.app observer (.lam b)) := by
  constructor
  · intro sep
    obtain ⟨b,j,a,one,normal,simple,pos,excluded⟩ := Q031FixedObserver.fixedObserver.mp sep
    exact ⟨b,j,a,one,normal,simple,pos,observerNeedsThree pos excluded,excluded⟩
  · rintro ⟨b,j,a,one,normal,simple,pos,_,excluded⟩
    exact Q031FixedObserver.fixedObserver.mpr ⟨b,j,a,one,normal,simple,pos,excluded⟩

open Q068OneWayK (Client)

/-- At least one occurrence of the guarded parameter is actually called. -/
def usesShared : Client → Prop
  | .var _ => False
  | .lam b => usesShared b
  | .app f u => usesShared f ∨ usesShared u
  | .call _ => True

private theorem demandsShared (c : Client) (yes : usesShared c)
    {l : Site (c.surface j r) → V} (laws : Laws e prod use g (c.surface j r) l)
    (loc : g[j]? = some value) : use value := by
  induction c generalizing j r g with
  | var => contradiction
  | lam b ih => exact ih yes laws.2.2 (j := j+1) (by exact loc)
  | app f u ihf ihu =>
    rcases yes with hf | hu
    · exact ihf hf laws.2.2.1 loc
    · exact ihu hu laws.2.2.2 loc
  | call u _ =>
    have seen := laws.1
    have found := laws.2.2.1
    change g[j]? = some (l (.fn .result)) at found
    rwa [Option.some.inj (found.symm.trans loc)] at seen

private theorem lawsInHole (C : Context) {l : Site (C.fill m) → V}
    (laws : Laws e prod use g (C.fill m) l) :
    ∃ ctx, Laws e prod use ctx m (fun s => l (slot C s)) := by
  induction C generalizing g with
  | hole => exact ⟨g,laws⟩
  | lam C ih => exact ih laws.2.2
  | left C _ ih => exact ih laws.2.2.1
  | right _ C ih => exact ih laws.2.2.2

/-- The unchanged two-conflict term is typable when a shared K only occurs as the head of a call. -/
theorem guardedKOriginal (C : Context) (c : Client) (yes : usesShared c)
    (pos : Positive.HasType [] (C.fill (c.bind Term.kestrel)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (c.bind Term.kestrel))) :
    ∃ t, Proper [] t ∧ Omega.HasType [] [] (C.fill (c.bind Term.kestrel)) t := by
  let M := C.fill (c.bind Term.kestrel)
  let label := vertex (Literal M)
  have old : Laws (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)) [] M label :=
    lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨ctx,localRules⟩ := lawsInHole C old
  have fn := localRules.2.2.1
  have call := demandsShared c yes fn.2.2 (j := 0) rfl
  have input := (deterministic (Literal M) fn.1 fn.2.1 localRules.2.1).1
  rw [input] at call
  have need : Selected M (operand C (c.surface 0 Nat.succ) Term.kestrel) := .call call
  obtain ⟨t,proper,typed⟩ := typedAfterContraction C pos two need
  exact ⟨t,proper,Q068OneWayK.inverseKContraction C c (by simp [Q015Reduction.Good]) (Q043ConsumerSets.embed typed)⟩

end Problem5.Work.Q076Contraction
