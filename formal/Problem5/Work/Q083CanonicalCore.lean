import Problem5.Work.Q068NormalPair
import Problem5.Work.Q076Contraction

namespace Problem5.Work.Q083CanonicalCore

open Q001Basis (InScope)
open Q016Identity (feed)
open Q038SourceSemantics (Site)
open Q071Principal (Vertex Literal vertex Producer Edge Call Selected Linked)
open Q071ProducerEdges (Annotations FunctionalOn ConflictAt Need Through Link)
open Q072CanonicalCut (Laws atApp atLam)

private abbrev seed (h : Term) := Term.app (.app (.var 0) h) Term.identity

/-- The projection test of C062, with the discarded identity displayed separately. -/
def subject (n : Nat) (h : Term) : Term := .app (.lam (feed n (seed h))) Term.kestrel

private theorem extra (n : Nat) (m : Term) : feed (n+1) m = feed n (.app m Term.identity) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Term.app · Term.identity) ih

theorem asOperator (n : Nat) (h : Term) :
    subject n h = .app (Q054KCompleteness.operator n h) Term.kestrel := by
  simp only [subject,Q054KCompleteness.operator,Q031FixedObserver.client,extra n]

private inductive Tag where
  | outer | kestrel | tail | core
  deriving DecidableEq

private def frame : Tag → Tag → Tag → Prop
  | .outer, a, b => a = .kestrel ∧ b = .core
  | .kestrel, a, b => a = .core ∧ b = .tail
  | .tail, a, b | .core, a, b => a = .core ∧ b = .core

private theorem frameDet : FunctionalOn frame (fun _ => True) := by
  intro i a b x y _ left right
  cases i <;> simp_all [frame]

private theorem coreLaws (scope : InScope depth m) (g : List Tag)
    (ctx : ∀ i, i < depth → g[i]? = some .core) :
    Laws frame (fun _ => True) (fun _ => True) g m (fun _ => .core) := by
  induction m generalizing depth g with
  | var i => exact ctx i scope
  | lam b ih =>
    refine ⟨trivial,⟨rfl,rfl⟩,ih scope _ ?_⟩
    intro i lt
    cases i with
    | zero => rfl
    | succ i => exact ctx i (by omega)
  | app f u ihf ihu => exact ⟨trivial,⟨rfl,rfl⟩,ihf scope.1 g ctx,ihu scope.2 g ctx⟩

private def feedTags (h : Term) : (n : Nat) → Site (feed n (seed h)) → Tag
  | 0 => atApp .core (atApp .tail (fun _ => .kestrel) (fun _ => .core)) (fun _ => .core)
  | n+1 => atApp .core (feedTags h n) (fun _ => .core)

private theorem rootCore (n : Nat) : feedTags h n .result = .core := by cases n <;> rfl

private def tags (n : Nat) (h : Term) : Site (subject n h) → Tag :=
  atApp .core (atLam .outer .kestrel (feedTags h n))
    (atLam .kestrel .core (atLam .tail .core (fun _ => .core)))

private theorem frameLaws (hClosed : InScope 0 h) (n : Nat) :
    Laws frame (fun _ => True) (fun _ => True) [] (subject n h) (tags n h) := by
  have closedHead := coreLaws hClosed [Tag.kestrel] (by intro i lt; omega)
  have ids : Laws frame (fun _ => True) (fun _ => True) [.kestrel] Term.identity (fun _ => .core) :=
    ⟨trivial,⟨rfl,rfl⟩,rfl⟩
  have inner : Laws frame (fun _ => True) (fun _ => True) [.kestrel] (feed n (seed h)) (feedTags h n) := by
    induction n with
    | zero => exact ⟨trivial,⟨rfl,rfl⟩,⟨trivial,⟨rfl,rfl⟩,rfl,closedHead⟩,ids⟩
    | succ n ih =>
      refine ⟨trivial,?_,ih,ids⟩
      change frame (feedTags h n .result) .core .core
      rw [rootCore]
      exact ⟨rfl,rfl⟩
  refine ⟨trivial,⟨rfl,rfl⟩,⟨trivial,?_,inner⟩,
    ⟨trivial,⟨rfl,rfl⟩,⟨trivial,⟨rfl,rfl⟩,rfl⟩⟩⟩
  exact ⟨rfl,rootCore n⟩

/-- A retained closed subtree can drop unused outside binders and producers. -/
private theorem retain {survives : V → Prop} (scope : InScope depth m) {l : Site m → V}
    (laws : Laws e prod use g m l) (keep : ∀ s, survives (l s))
    (ctx : ∀ i, i < depth → g'[i]? = g[i]?) :
    Annotations e (fun v => prod v ∧ survives v) use g' m (l .result) := by
  induction m generalizing depth g g' with
  | var i => exact .var ((ctx i scope).trans laws)
  | lam b ih =>
    refine .lam ⟨laws.1,keep _⟩ laws.2.1 (ih scope laws.2.2 (fun s => keep (.body s)) ?_)
    intro i lt
    cases i with
    | zero => rfl
    | succ i => exact ctx i (by omega)
  | app f u ihf ihu =>
    exact .app laws.1 laws.2.1 (ihf scope.1 laws.2.2.1 (fun s => keep (.fn s)) ctx)
      (ihu scope.2 laws.2.2.2 (fun s => keep (.arg s)) ctx)

/-- Keep the n actual applications outside the discarded argument. -/
private theorem splitFeed {color : V → Tag} (n : Nat) {l : Site (feed n (seed h)) → V}
    (laws : Laws e prod use g (feed n (seed h)) l)
    (mark : ∀ s, color (l s) = feedTags h n s) :
    ∃ base : Site (seed h) → V, Laws e prod use g (seed h) base ∧
      (∀ s, color (base s) = feedTags h 0 s) ∧
      ∀ {t : Term}, Annotations e (fun v => prod v ∧ color v = Tag.core) use [] t (base .result) →
        Annotations e (fun v => prod v ∧ color v = Tag.core) use [] (feed n t) (l .result) := by
  induction n with
  | zero => exact ⟨l,laws,mark,fun ann => ann⟩
  | succ n ih =>
    obtain ⟨base,head,paint,rest⟩ := ih laws.2.2.1 (fun s => mark (.fn s))
    refine ⟨base,head,paint,fun ann => .app laws.1 laws.2.1 (rest ann) ?_⟩
    exact retain (m := Term.identity) (depth := 0) (by decide : 0 < 1) laws.2.2.2
      (fun s => mark (.arg s)) (by intro i lt; omega)

private theorem project {color : V → Tag} (closed : InScope 0 h)
    {l : Site (subject n h) → V} (laws : Laws e prod use [] (subject n h) l)
    (det : FunctionalOn e prod) (mark : ∀ s, color (l s) = tags n h s) :
    (∃ v, Annotations e (fun x => prod x ∧ color x = Tag.core) use [] (feed n h) v) ∧
      Link e prod (Need e prod use) (l (.fn .result)) (l (.arg .result)) := by
  have fn := laws.2.2.1
  have k := laws.2.2.2
  have alias := (det fn.1 fn.2.1 laws.2.1).1
  obtain ⟨base,atSeed,paint,rest⟩ := splitFeed (color := color) n fn.2.2
    (fun s => mark (.fn (.body s)))
  have left := atSeed.2.2.1
  have varK : base (.fn (.fn .result)) = l (.arg .result) :=
    (Option.some.inj left.2.2.1).symm.trans alias
  have kCall : e (l (.arg .result)) (base (.fn (.arg .result))) (base (.fn .result)) :=
    varK ▸ left.2.1
  have first := det k.1 k.2.1 kCall
  have tailCall : e (l (.arg (.body .result))) (base (.arg .result)) (base .result) := by
    rw [show l (.arg (.body .result)) = base (.fn .result) from first.2]
    exact atSeed.2.1
  have second := det k.2.2.1 k.2.2.2.1 tailCall
  have returns : l (.arg .binder) = l (.arg (.body (.body .result))) :=
    Option.some.inj k.2.2.2.2
  have output : base (.fn (.arg .result)) = base .result :=
    first.1.symm.trans (returns.trans second.2)
  have retained : Annotations e (fun v => prod v ∧ color v = Tag.core) use [] h
      (base (.fn (.arg .result))) :=
    retain closed left.2.2.2 (fun s => paint (.fn (.arg s))) (by intro i lt; omega)
  have chosen : Need e prod use (l (.arg .result)) := .call (varK ▸ left.1)
  have headChosen : Need e prod use (l (.arg .binder)) :=
    returns.symm ▸ Need.result (.result chosen k.1 k.2.1) k.2.2.1 k.2.2.2.1
  exact ⟨⟨_,rest (output ▸ retained)⟩,
    ⟨_,_,_,_,⟨fn.1,.call laws.1,laws.2.1,chosen⟩,⟨k.1,chosen,k.2.1,headChosen⟩,.refl⟩⟩

private theorem restoreNeed {keep : V → Prop}
    (h : Need e (fun v => prod v ∧ keep v) use i) : Need e prod use i := by
  induction h with
  | call called => exact .call called
  | result _ made hit ih => exact .result ih made.1 hit

private theorem restoreLink {keep : V → Prop} (link : Link e (fun v => prod v ∧ keep v)
    (Need e (fun v => prod v ∧ keep v) use) i j) :
    keep i ∧ keep j ∧ Link e prod (Need e prod use) i j := by
  obtain ⟨a,b,c,d,src,dst,path⟩ := link
  refine ⟨src.1.2,dst.1.2,a,b,c,d,⟨src.1.1,restoreNeed src.2.1,src.2.2.1,restoreNeed src.2.2.2⟩,
    ⟨dst.1.1,restoreNeed dst.2.1,dst.2.2.1,restoreNeed dst.2.2.2⟩,?_⟩
  clear src dst
  induction path with
  | refl => exact .refl
  | next made selected edge _ ih => exact .next made.1 (restoreNeed selected) edge ih

private theorem noFeedType (closed : InScope 0 h) (excluded : ¬ Omega.Typable (subject n h)) :
    ¬ Omega.Typable (feed n h) := by
  rintro ⟨d,g,t,ok,typed⟩
  apply excluded
  rw [asOperator]
  have good : Q015Reduction.Good d g := fun _ a loc => ok a (List.mem_of_getElem? loc)
  exact ⟨d,g,t,ok,(Q054KCompleteness.sameResult closed good).mpr typed⟩

abbrev outer (n : Nat) (h : Term) := vertex (Literal (subject n h)) (.fn .result)
abbrev projection (n : Nat) (h : Term) := vertex (Literal (subject n h)) (.arg .result)

open Omega Q043ConsumerSets

private theorem substProper (pt : Proper d t)
    (proper : ∀ i, d[i]? = some .star → Proper d' (σ i)) : Proper d' (t.subst σ) := by
  induction pt generalizing d' σ with
  | var loc => exact proper _ loc
  | arr _ _ a b => exact .arr (a proper) (b proper)
  | all _ ih =>
    apply Proper.all
    apply ih
    intro i loc
    cases i with
    | zero => exact .var rfl
    | succ j => exact properRen (proper j loc) (fun _ e => e)

private theorem resultProper (typed : SystemF d g m t) : Proper d t := by
  induction typed with
  | var _ p => exact p
  | lam p _ ih => exact .arr p ih
  | app _ _ ih _ => cases ih with | arr _ cod => exact cod
  | gen _ ih => exact .all ih
  | inst _ p ih =>
    cases ih with
    | all body =>
      apply substProper body
      intro i loc
      cases i with
      | zero => exact p
      | succ j => exact .var loc

private theorem addTail (typed : SystemF d g m t) (tail : List Ty) : SystemF d (g ++ tail) m t := by
  induction typed generalizing tail with
  | var loc p => exact .var (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp loc).choose]) p
  | lam p _ ih => exact .lam p (ih tail)
  | app _ _ f u => exact .app (f tail) (u tail)
  | gen _ ih => apply SystemF.gen; simpa using ih (tail.map (Ty.rename Nat.succ))
  | inst _ p ih => exact .inst (ih tail) p

private theorem strictSeed (head : SystemF d g h a) (entry : g[0]? = some Q054KCompleteness.selector) :
    SystemF d g (seed h) a := by
  have choice : SystemF d g (.var 0) Q054KCompleteness.selector :=
    .var entry (.all (.arr (.var rfl) (.arr (.all (.arr (.var rfl) (.var rfl))) (.var rfl))))
  exact .app (.app (.inst choice (resultProper head)) head) Q078IdentityTyping.identityAtScheme

private theorem strictFeed (typed : SystemF d g m t) (eq : m = feed n h)
    (entry : g[0]? = some Q054KCompleteness.selector) : SystemF d g (feed n (seed h)) t := by
  induction typed generalizing n h with
  | gen _ ih =>
    apply SystemF.gen
    apply ih eq
    simp [List.getElem?_map,entry]
    rfl
  | inst _ p ih => exact .inst (ih eq entry) p
  | var loc p =>
    cases n with
    | zero => cases eq; exact strictSeed (.var loc p) entry
    | succ => cases eq
  | lam p b _ =>
    cases n with
    | zero => cases eq; exact strictSeed (.lam p b) entry
    | succ => cases eq
  | app f u ih _ =>
    cases n with
    | zero => cases eq; exact strictSeed (.app f u) entry
    | succ => cases eq; exact .app (ih rfl entry) u

/-- The canonical wrapper preserves each strict System F result of a closed feed. -/
theorem strictExpand (typed : SystemF d [] (feed n h) t) : SystemF d [] (subject n h) t := by
  have k : SystemF d [] Term.kestrel Q054KCompleteness.selector :=
    .gen (.lam (.var rfl) (.lam (.all (.arr (.var rfl) (.var rfl))) (.var rfl (.var rfl))))
  exact .app (.lam (resultProper k) (strictFeed (addTail typed [Q054KCompleteness.selector]) rfl rfl)) k

private theorem rawBound (laws : Laws e prod use g m l) : Q062PrincipalGraph.RawBounded g.length m := by
  induction m generalizing g with
  | var i => exact .var (List.getElem?_eq_some_iff.mp laws).choose
  | lam b ih => exact .lam (ih laws.2.2)
  | app f u ihf ihu => exact .app (ihf laws.2.2.1) (ihu laws.2.2.2)

/-- If all links touch the outer lambda or K, the unreduced wrapper and its feed
    share a strict System F result. Closedness alone suffices for this direction. -/
theorem strictOfNoInterior (closed : InScope 0 h) (apart : ∀ i j,
    i ≠ outer n h → i ≠ projection n h → j ≠ outer n h → j ≠ projection n h →
    ¬ Linked (subject n h) i j) :
    ∃ t, Proper [] t ∧ SystemF [] [] (feed n h) t ∧ SystemF [] [] (subject n h) t := by
  let L := Literal (subject n h)
  have laws := frameLaws closed n
  obtain ⟨f,images⟩ := Q072CanonicalCut.factorSites laws frameDet
  obtain ⟨⟨_,ann⟩,_⟩ := project (color := f.map) closed
    (Q076Contraction.lawsAt (rawBound laws) .here .root) (Q071Principal.deterministic L) images
  have co : f.map (outer n h) = .outer := images (.fn .result)
  have ck : f.map (projection n h) = .kestrel := images (.arg .result)
  obtain ⟨t,pt,typed⟩ := Q071ProducerEdges.noLinkTyping ann
    (fun hp => Q071Principal.deterministic L hp.1) (by
      intro i j link
      obtain ⟨ci,cj,old⟩ := restoreLink link
      exact apart i j (by grind) (by grind) (by grind) (by grind) old)
  exact ⟨t,pt,typed,strictExpand typed⟩

/-- Every separating instance has an additional link with both endpoints apart
    from the outer operator and the supplied projection. -/
theorem residualLink (closed : InScope 0 h) (pos : Positive.HasType [] (subject n h) ty)
    (excluded : ¬ Omega.Typable (subject n h)) :
    ∃ i j, [outer n h, projection n h, i, j].Nodup ∧
      Linked (subject n h) (outer n h) (projection n h) ∧ Linked (subject n h) i j := by
  let L := Literal (subject n h)
  obtain ⟨f,images⟩ := Q072CanonicalCut.factorSites (frameLaws closed n) frameDet
  have core := project (color := f.map) closed
    (Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root)
    (Q071Principal.deterministic L) images
  obtain ⟨v,ann⟩ := core.1
  obtain ⟨val,_,src⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := Q071Principal.realized L (v := val) src
  obtain ⟨i,j,ij,link⟩ := Q071ProducerEdges.separatorNeedsProducerLink (vals := values) ann
    (fun made => Q071Principal.deterministic L made.1) real (noFeedType closed excluded)
  obtain ⟨ci,cj,old⟩ := restoreLink link
  have co : f.map (outer n h) = .outer := images (.fn .result)
  have ck : f.map (projection n h) = .kestrel := images (.arg .result)
  refine ⟨i,j,?_,core.2,old⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
  grind

/-- A graph with this property contains two links on four distinct vertices. -/
def TwoDisjointLinks (m : Term) : Prop :=
  ∃ a b c d, [a,b,c,d].Nodup ∧ Linked m a b ∧ Linked m c d

/-- This restricted search is equivalent to the original, all-kinds separation question. -/
theorem separationIffDisjoint : Target.Separation ↔
    ∃ (n : Nat) (h : Term) (a : Positive.Ty), InScope 0 h ∧ Q027NormalTest.Normal h ∧
      Positive.HasType [] (subject n h) a ∧ TwoDisjointLinks (subject n h) ∧ ¬ Omega.Typable (subject n h) := by
  constructor
  · rintro ⟨m,⟨g,t,valid,source⟩,outside⟩
    obtain ⟨lib,a,h,sc,ord,norm,red⟩ := Q054KCompleteness.represent source valid
    have pos := (Q054KCompleteness.sourceApplication ord).2.2
    have bad : ¬ Omega.Typable (.app (Q054KCompleteness.operator lib.length h) Term.kestrel) :=
      fun typed => outside (Q001Basis.openOfClosed (Q001Basis.stepsKeep Q015Reduction.typableSubjectReduction red typed))
    rw [← asOperator] at pos bad
    obtain ⟨i,j,nodup,first,last⟩ := residualLink sc pos bad
    exact ⟨lib.length,h,a,sc,norm,pos,⟨_,_,_,_,nodup,first,last⟩,bad⟩
  · rintro ⟨n,h,a,_,_,pos,_,bad⟩
    exact ⟨_,⟨[],a,by simp,pos⟩,bad⟩

private theorem sourceTail (typed : Positive.HasType g m t) (tail : List Positive.Ty) :
    Positive.HasType (g ++ tail) m t := by
  induction typed with
  | var loc p => exact .var (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp loc).choose]) p
  | lam p _ ih => exact .lam p ih
  | app _ _ f u => exact .app f u
  | fold p _ ih => exact .fold p ih
  | unfold _ ih => exact .unfold ih

private theorem singleSource (ty : Positive.HasType [] h (.arr (.arr s s) a)) :
    Positive.HasType [] (subject 1 h) a := by
  let headTy := Positive.Ty.arr (.arr s s) a
  let ident := Positive.Ty.arr (.var 0) (.var 0)
  let choice := Positive.Ty.arr headTy (.arr ident headTy)
  have valid := Q001Basis.resultValid ty
  have vs : Positive.valid s = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  have vc : Positive.valid choice = true := by
    simp [choice,ident,headTy,Positive.valid] at valid ⊢
    simp_all
  have inside : Positive.HasType [choice] h headTy := sourceTail ty [choice]
  have keep : Positive.HasType [] Term.kestrel choice :=
    .lam valid (.lam rfl (.var rfl valid))
  exact .app (.lam vc (.app (.app (.app (.var rfl vc) inside) (.lam rfl (.var rfl rfl)))
    (.lam vs (.var rfl vs)))) keep

/-- One surviving identity argument already suffices for the complete search. Its
    head is a closed, simply typable normal lambda using its parameter exactly once. -/
theorem singleFeedSearch : Target.Separation ↔
    ∃ b j s a, let h := Term.lam b
      Q031FixedObserver.occurrences 0 b = 1 ∧ Q027NormalTest.Normal h ∧
      Q031FixedObserver.SimplyTyped [] h j ∧ Positive.HasType [] h (.arr (.arr s s) a) ∧
      Positive.HasType [] (subject 1 h) a ∧
      (∃ i k, [outer 1 h, projection 1 h, i, k].Nodup ∧
        Linked (subject 1 h) (outer 1 h) (projection 1 h) ∧ Linked (subject 1 h) i k) ∧
      ¬ Omega.Typable (subject 1 h) := by
  constructor
  · intro sep
    obtain ⟨b,j,s,a,once,norm,simple,ty,bad⟩ := Q031FixedObserver.singleIdentity.mp sep
    have sc := Q001Basis.scopeOfPositive ty
    have pos := singleSource ty
    have excluded : ¬ Omega.Typable (subject 1 (.lam b)) := by
      rw [asOperator]
      exact fun ht => bad (Q001Basis.stepsKeep Q015Reduction.typableSubjectReduction
        (Q054KCompleteness.recovers sc) ht)
    exact ⟨b,j,s,a,once,norm,simple,ty,pos,residualLink sc pos excluded,excluded⟩
  · rintro ⟨_,_,_,a,_,_,_,_,pos,_,bad⟩
    exact ⟨_,⟨[],a,by simp,pos⟩,bad⟩

end Problem5.Work.Q083CanonicalCore
