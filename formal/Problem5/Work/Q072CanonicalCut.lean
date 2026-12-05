import Problem5.Work.Q071Principal

namespace Problem5.Work.Q072CanonicalCut

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite ArrowAt RawScope LiteralLink)
open Q071Principal (Literal Vertex vertex Edge LambdaSite Producer Call Selected Linked)
open Q071ProducerEdges (Annotations FunctionalOn Split Need Link Through ConflictAt)

/-- Record all occurrence labels of a single annotation, including bound variables. -/
def Laws (e : V → V → V → Prop) (prod use : V → Prop) (g : List V) :
    (m : Term) → (Site m → V) → Prop
  | .var i, l => g[i]? = some (l .result)
  | .lam b, l => prod (l .result) ∧ e (l .result) (l .binder) (l (.body .result)) ∧
      Laws e prod use (l .binder :: g) b (fun i => l (.body i))
  | .app f u, l => use (l (.fn .result)) ∧ e (l (.fn .result)) (l (.arg .result)) (l .result) ∧
      Laws e prod use g f (fun i => l (.fn i)) ∧ Laws e prod use g u (fun i => l (.arg i))

def atLam (v a : V) (l : Site b → V) : Site (.lam b) → V
  | .result => v
  | .binder => a
  | .body s => l s

def atApp (b : V) (l : Site f → V) (r : Site u → V) : Site (.app f u) → V
  | .result => b
  | .fn s => l s
  | .arg s => r s

private theorem labelSites (h : Annotations e prod use g m v) :
    ∃ l : Site m → _, l .result = v ∧ Laws e prod use g m l := by
  induction h with
  | var loc => exact ⟨fun _ => _,rfl,loc⟩
  | @lam v a b g m made edge _ ih =>
    obtain ⟨body,root,laws⟩ := ih
    refine ⟨atLam v a body,rfl,made,?_,laws⟩
    simpa [atLam,root] using edge
  | @app v a b g f u called edge _ _ ihf ihu =>
    obtain ⟨fn,fr,fl⟩ := ihf
    obtain ⟨arg,ar,al⟩ := ihu
    exact ⟨atApp b fn arg,rfl,by simpa [atApp,fr] using called,
      by simpa [atApp,fr,ar] using edge,fl,al⟩

private theorem arrowLabel (laws : Laws e prod use g M l) (arrow : ArrowAt s a b) :
    e (l s) (l a) (l b) := by
  induction arrow generalizing g with
  | lam => exact laws.2.1
  | app => exact laws.2.1
  | body _ ih => exact ih laws.2.2
  | fn _ ih => exact ih laws.2.2.1
  | arg _ ih => exact ih laws.2.2.2

private theorem scopeAt (p : Occ M m) : ∃ ss, RawScope M p ss := by
  induction p with
  | here => exact ⟨[],.root⟩
  | body _ ih => obtain ⟨ss,h⟩ := ih; exact ⟨_,.body h⟩
  | fn _ ih => obtain ⟨ss,h⟩ := ih; exact ⟨ss,.fn h⟩
  | arg _ ih => obtain ⟨ss,h⟩ := ih; exact ⟨ss,.arg h⟩

private theorem occurrenceLaws {V : Type u} {e : V → V → V → Prop} {prod use : V → Prop}
    {g : List V} {M m : Term} {l : Site M → V} {p : Occ M m} {ss : List (Site M)}
    (h : Laws e prod use g M l) (r : RawScope M p ss) :
    Laws e prod use (ss.map l ++ g) m (fun s => l (embedSite p s)) := by
  induction r with
  | root => exact h
  | body _ ih => exact ih.2.2
  | fn _ ih => exact ih.2.2.1
  | arg _ ih => exact ih.2.2.2

private theorem bindLabel (h : Laws e prod use g M l) (bind : LiteralLink M x y) : l x = l y := by
  obtain ⟨i,p,ss,stack,loc,rfl⟩ := bind
  have read : (ss.map l ++ g)[i]? = some (l (embedSite p .result)) := occurrenceLaws h stack
  obtain ⟨within,atIndex⟩ := List.getElem?_eq_some_iff.mp loc
  have other : (ss.map l ++ g)[i]? = some (l y) := by simp [List.getElem?_append,within,atIndex]
  exact Option.some.inj (read.symm.trans other)

private theorem producerLabel (h : Laws e prod use g M l) (made : LambdaSite x) : prod (l x) := by
  obtain ⟨b,p,rfl⟩ := made
  obtain ⟨ss,stack⟩ := scopeAt p
  exact (occurrenceLaws h stack).1

/-- Map the principal graph into the labels used by an arbitrary literal annotation. -/
structure MapTo (M : Term) (e : V → V → V → Prop) (prod use : V → Prop) where
  map : Vertex (Literal M) → V
  edge : ∀ {v a b}, Edge (Literal M) v a b → e (map v) (map a) (map b)
  producer : ∀ {v}, Producer (Literal M) v → prod (map v)
  call : ∀ {v}, Call (Literal M) v → use (map v)

/-- Retain the images of the individual sites for bounds on the number of conflicting heads. -/
theorem factorSites (laws : Laws e prod use g M l) (det : FunctionalOn e prod) :
    ∃ f : MapTo M e prod use, ∀ s, f.map (vertex (Literal M) s) = l s := by
  have respects {s t : Site M} (h : Q071Principal.Same (Literal M) s t) : l s = l t := by
    apply Q071Principal.least (R := fun s t => l s = l t) ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
      (fun link => bindLabel laws link) ?_ h
    intro s t head a b c d same meets made left right
    have marked : prod (l s) := meets.symm ▸ producerLabel laws made
    have second : e (l s) (l c) (l d) := same ▸ arrowLabel laws right
    exact det marked (arrowLabel laws left) second
  let f : Vertex (Literal M) → _ := Quotient.lift l (fun _ _ eq => respects eq)
  refine ⟨⟨f,?_,?_,?_⟩,fun _ => rfl⟩
  · intro i a b hit
    cases hit with
    | site raw => exact arrowLabel laws raw
  · rintro i ⟨s,made,rfl⟩
    exact producerLabel laws made
  · rintro i ⟨fn,arg,p,rfl⟩
    obtain ⟨ss,stack⟩ := scopeAt p
    exact (occurrenceLaws laws stack).1

theorem factor (ann : Annotations e prod use g M v) (det : FunctionalOn e prod) :
    Nonempty (MapTo M e prod use) := by
  obtain ⟨_,_,laws⟩ := labelSites ann
  obtain ⟨f,_⟩ := factorSites laws det
  exact ⟨f⟩

private theorem mapNeed (f : MapTo M e prod use) (needed : Selected M i) :
    Need e prod use (f.map i) := by
  induction needed with
  | call h => exact .call (f.call h)
  | result _ made hit ih => exact .result ih (f.producer made) (f.edge hit)

private theorem mapThrough (f : MapTo M e prod use)
    (p : Through (Edge (Literal M)) (Producer (Literal M)) (Selected M) i j) :
    Through e prod (Need e prod use) (f.map i) (f.map j) := by
  induction p with
  | refl => exact .refl
  | next made yes hit _ ih => exact .next (f.producer made) (mapNeed f yes) (f.edge hit) ih

theorem mapConflict (f : MapTo M e prod use)
    (bad : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) i a b) :
    ConflictAt e prod (Need e prod use) (f.map i) (f.map a) (f.map b) :=
  ⟨f.producer bad.1,mapNeed f bad.2.1,f.edge bad.2.2.1,mapNeed f bad.2.2.2⟩

theorem mapLink (f : MapTo M e prod use) (link : Linked M i j) :
    Link e prod (Need e prod use) (f.map i) (f.map j) := by
  obtain ⟨a,b,c,d,first,last,path⟩ := link
  exact ⟨_,_,_,_,mapConflict f first,mapConflict f last,mapThrough f path⟩

/-- Restrict possible principal conflicts by naming the allowed literal producer sites. -/
theorem conflictAtSites (laws : Laws e prod use g M l) (det : FunctionalOn e prod)
    (allowed : Site M → Prop)
    (locate : ∀ s, LambdaSite s → ∀ {a b}, ConflictAt e prod (Need e prod use) (l s) a b → allowed s)
    (bad : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) i a b) :
    ∃ s, allowed s ∧ vertex (Literal M) s = i := by
  obtain ⟨f,images⟩ := factorSites laws det
  obtain ⟨s,made,hs⟩ := bad.1
  have mapped := mapConflict f bad
  rw [← hs,images] at mapped
  exact ⟨s,locate s made mapped,hs⟩

private theorem needIn (rules : Split e prod use S L) (needed : Need e prod use i) : S i := by
  induction needed with
  | call h => exact rules.called h
  | result _ made hit ih => exact rules.body made ih hit

private theorem staysLow (rules : Split e prod use S L)
    (path : Through e prod (Need e prod use) i j) (lo : L i) : L j := by
  induction path with
  | refl => exact lo
  | next made needed hit _ ih => exact ih (rules.output made (needIn rules needed) lo hit)

theorem linkForbidsSplit (rules : Split e prod use S L) : ¬Link e prod (Need e prod use) i j := by
  rintro ⟨a,b,c,d,p,q,path⟩
  have lower := (rules.input p.1 (needIn rules p.2.1) p.2.2.1 (needIn rules p.2.2.2)).2
  have upper := (rules.input q.1 (needIn rules q.2.1) q.2.2.1 (needIn rules q.2.2.2)).1
  exact upper (staysLow rules path lower)

/-- Labels, edges and both selected sets can all be chosen freely. -/
def HasCut (M : Term) : Prop :=
  ∃ (V : Type) (e : V → V → V → Prop) (prod use S L : V → Prop) (v : V),
    Annotations e prod use [] M v ∧ FunctionalOn e prod ∧ Split e prod use S L

/-- A true conflict link rules out this entire proof technique on every admissible labeling. -/
theorem cutIffNoPrincipalLink (bound : Q062PrincipalGraph.RawBounded 0 M) :
    HasCut M ↔ ∀ i j, ¬Linked M i j := by
  constructor
  · rintro ⟨V,e,prod,use,S,L,v,ann,det,cut⟩ i j link
    obtain ⟨f⟩ := factor ann det
    exact linkForbidsSplit cut (mapLink f link)
  · intro apart
    obtain ⟨low,cut⟩ := Q071ProducerEdges.splitOfNoLink apart
    exact ⟨_,_,_,_,_,low,_,Q071Principal.annotated _ (Q062PrincipalGraph.literalWellScoped bound)
      Q062PrincipalGraph.literalBinderLinks,Q071Principal.deterministic _,cut⟩

end Problem5.Work.Q072CanonicalCut
