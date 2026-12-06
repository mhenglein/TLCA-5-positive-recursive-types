import Problem5.Work.Q097PermutationLaws

namespace Problem5.Work.Q097GuardedMove

open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context)
open Q062PrincipalGraph (Occ RawBounded embedSite liftArrowAt ArrowAt)
open Q071Principal Q071ProducerEdges Q072CanonicalCut
open Q075RedexSites (redexHead redexSite redexClass)
open Q076Contraction (slot holeOcc atHole)
open Q097PermutationSites Q097PermutationLaws

abbrev label (c : Context) (s : Site m) := vertex (Literal (c.fill m)) (slot c s)
private abbrev oz {b u v} : Site (old b u v) := .fn (.fn .result)
private abbrev nz {b u v} : Site (moved b u v) := .fn .result
private abbrev oa {b u v} : Site (old b u v) := .fn (.arg .result)
private abbrev na {b u v} : Site (moved b u v) := .arg .result
private abbrev nh {b u v} : Site (moved b u v) := .fn (.body (.fn .result))

private theorem slotInj (c : Context) {s t : Site m} (eq : slot c s = slot c t) : s = t := by
  induction c with
  | hole => exact eq
  | lam _ ih => exact ih (Site.body.inj eq)
  | left _ _ ih => exact ih (Site.fn.inj eq)
  | right _ _ ih => exact ih (Site.arg.inj eq)

private theorem beforeOnly (c : Context) (s : Site (c.fill (old b u v))) (eq : vertex _ s = label c oz) :
    s = slot c oz := by
  let p := Occ.fn (holeOcc (old b u v) c)
  have site : redexSite p = slot c oz := atHole c _
  exact (redexClass (p := p) (by simpa only [redexHead,site] using eq)).trans site

private theorem afterOnly (c : Context) (s : Site (c.fill (moved b u v))) (eq : vertex _ s = label c nz) :
    s = slot c nz := by
  let p := holeOcc (moved b u v) c
  have site : redexSite p = slot c nz := atHole c _
  exact (redexClass (p := p) (by simpa only [redexHead,site] using eq)).trans site

private abbrev OE (c : Context) (b u v : Term) :=
  Redirect (Edge (Literal (c.fill (old b u v)))) (label c oz) (label c oa) (label c .result)
private abbrev NE (c : Context) (b u v : Term) :=
  Redirect (Edge (Literal (c.fill (moved b u v)))) (label c nz) (label c na) (label c nh)

private theorem forwardMap (c : Context) (bounded : RawBounded 0 (c.fill (old b u v))) :
    ∃ f : MapTo (c.fill (moved b u v)) (OE c b u v)
      (Producer (Literal (c.fill (old b u v)))) (Call (Literal (c.fill (old b u v)))),
      ∀ s, f.map (vertex _ s) = vertex _ (liftMap newToOld c s) := by
  let M := c.fill (old b u v)
  let l := vertex (Literal M)
  have ls : Laws (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)) [] M l :=
    Q076Contraction.lawsAt bounded .here .root
  apply factorSites (det := functional (deterministic _))
  apply around c (z := oz) (f := newToOld) rfl (by intro eq; cases eq) ls (beforeOnly c)
    (fun ne e => Or.inr ⟨ne,e⟩)
  intro g hole
  exact forward hole (deterministic _) (fun s hs => slotInj c (beforeOnly c _ hs))

private theorem backwardMap (c : Context) (bounded : RawBounded 0 (c.fill (moved b u v))) :
    ∃ f : MapTo (c.fill (old b u v)) (NE c b u v)
      (Producer (Literal (c.fill (moved b u v)))) (Call (Literal (c.fill (moved b u v)))),
      ∀ s, f.map (vertex _ s) = vertex _ (liftMap oldToNew c s) := by
  let N := c.fill (moved b u v)
  let l := vertex (Literal N)
  have ls : Laws (Edge (Literal N)) (Producer (Literal N)) (Call (Literal N)) [] N l :=
    Q076Contraction.lawsAt bounded .here .root
  apply factorSites (det := functional (deterministic _))
  apply around c (z := nz) (f := oldToNew) rfl (by intro eq; cases eq) ls (afterOnly c)
    (fun ne e => Or.inr ⟨ne,e⟩)
  intro g hole
  exact backward hole (deterministic _) (fun s hs => slotInj c (afterOnly c _ hs))

private theorem restore (need : Need (Redirect e h a b) p k v) (yes : Need e p k b) : Need e p k v := by
  induction need with
  | call z => exact .call z
  | result _ made hit ih =>
    rcases hit with ⟨_,_,rfl⟩|⟨_,edge⟩
    · exact yes
    · exact .result ih made edge

private theorem restoreHead (conf : ConflictAt (Redirect e h a b) p (Need (Redirect e h a b) p k) i x y)
    (yes : Need e p k b) (oldEdge : e h a r) : ∃ x' y', ConflictAt e p (Need e p k) i x' y' := by
  obtain ⟨made,head,edge,arg⟩ := conf
  rcases edge with ⟨rfl,rfl,_⟩|⟨_,edge⟩
  · exact ⟨_,_,made,restore head yes,oldEdge,restore arg yes⟩
  · exact ⟨_,_,made,restore head yes,edge,restore arg yes⟩

private theorem newOutput (c : Context) :
    label (m := moved b u v) c .result = label c (.fn (.body .result)) := by
  let p := holeOcc (moved b u v) c
  let L := Literal (c.fill (moved b u v))
  have made : Producer L (redexHead p) := ⟨_,⟨_,.fn p,rfl⟩,rfl⟩
  have eq := (deterministic L made (.site (liftArrowAt p .app)) (.site (liftArrowAt (.fn p) .lam))).2
  simpa only [p,embedSite,atHole] using eq

/-- If the outer application result was already selected, moving its argument
    under the earlier lambda preserves the upper bound on literal conflict heads. -/
theorem guardedTwo (c : Context) (oldScope : RawBounded 0 (c.fill (old b u v)))
    (newScope : RawBounded 0 (c.fill (moved b u v)))
    (guard : Selected _ (label (m := old b u v) c .result))
    (two : Q073Reduction.AtMostTwo (c.fill (old b u v))) : Q073Reduction.AtMostTwo (c.fill (moved b u v)) := by
  obtain ⟨f,front⟩ := forwardMap c oldScope
  obtain ⟨g,back⟩ := backwardMap c newScope
  have inverse (i : Vertex (Literal (c.fill (moved b u v)))) : g.map (f.map i) = i := by
    refine Quotient.inductionOn i ?_
    intro s
    change g.map (f.map (vertex _ s)) = vertex _ s
    rw [front,back]
    exact inverseAt c (vertex _) (newOutput c) s
  let site := Occ.fn (holeOcc (old b u v) c)
  have arrow : Edge (Literal (c.fill (old b u v))) (label c oz) (label c oa) (label c (.fn .result)) := by
    simpa only [site,embedSite,atHole] using
      (Edge.site (L := Literal (c.fill (old b u v))) (liftArrowAt site .app))
  obtain ⟨x,y,cover⟩ := two
  refine ⟨g.map x,g.map y,?_⟩
  intro i a b conf
  obtain ⟨_,_,bad⟩ := restoreHead (mapConflict f conf) guard arrow
  rcases cover bad with eq|eq
  · exact Or.inl ((inverse i).symm.trans (congrArg g.map eq))
  · exact Or.inr ((inverse i).symm.trans (congrArg g.map eq))

/-- Every selected old site still maps to a selected site after the move,
    including the operand and binder of the newly exposed supply. -/
theorem retained (c : Context) (newScope : RawBounded 0 (c.fill (moved b u v)))
    (s : Site (c.fill (old b u v))) (yes : Selected _ (vertex _ s)) :
    Selected _ (vertex _ (liftMap oldToNew c s)) := by
  obtain ⟨g,back⟩ := backwardMap c newScope
  have call : Selected _ (label (m := moved b u v) c nh) := by
    let p := Occ.body (Occ.fn (holeOcc (moved b u v) c))
    have hit : Call (Literal (c.fill (moved b u v))) (label c nh) :=
      ⟨_,_,p,by simp only [p,embedSite,atHole,label,nh]⟩
    exact .call hit
  rw [←back]
  exact restore (mapNeed g yes) call

/-- A lambda producer at H's result selects the outer application result
    through the actual call edge. -/
theorem guardOfProducer (c : Context)
    (made : Producer (Literal (c.fill (old b u v))) (label c (.fn .result))) :
    Selected _ (label (m := old b u v) c .result) := by
  let p := holeOcc (old b u v) c
  have call : Call (Literal (c.fill (old b u v))) (label c (.fn .result)) :=
    ⟨_,_,p,by simp only [p,embedSite,atHole,label]⟩
  apply Need.result (.call call) made (a := label c (.arg .result))
  simpa only [p,embedSite,atHole] using
    (Edge.site (L := Literal (c.fill (old b u v))) (liftArrowAt p .app))

end Problem5.Work.Q097GuardedMove
