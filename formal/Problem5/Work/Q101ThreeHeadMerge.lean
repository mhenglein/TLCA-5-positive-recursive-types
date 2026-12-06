import Problem5.Work.Q101ThreeHeadModel
import Problem5.Work.Q076Contraction

namespace Problem5.Work.Q101ThreeHeadMerge

open Q071ProducerEdges

variable {V : Type} {e : V → V → V → Prop} {p u : V → Prop} {g : List V} {v left right inner : V}

private theorem varLabel (h : Annotations e p u g (.var i) v) (atI : g[i]? = some w) : v = w := by
  cases h with | var hit => exact Option.some.inj (hit.symm.trans atI)

private theorem shape (h : Annotations e p u g Term.two l) :
    ∃ f inner x z y, p l ∧ e l f inner ∧ p inner ∧ e inner x z ∧ u f ∧ e f x y ∧ e f y z := by
  cases h with
  | lam pl el inner =>
    cases inner with
    | lam pi ei body =>
      cases body with
      | app _ outerStep fn arg =>
        cases arg with
        | app call innerStep fn' tail =>
          have a := varLabel fn rfl
          have b := varLabel fn' rfl
          have c := varLabel tail rfl
          rw [a] at outerStep
          rw [b] at innerStep call
          rw [c] at innerStep
          exact ⟨_,_,_,_,_,pl,el,pi,ei,call,innerStep,outerStep⟩

/-- These three edges include the head of the left inner lambda and the
    head of its right-hand operand. The latter two have equal input and output. -/
theorem fork (det : FunctionalOn e p) (called : u left) (applyStep : e left right inner)
    (one : Annotations e p u g Term.two left) (two : Annotations e p u g Term.two right) :
    ∃ step tail,
      ConflictAt e p (Need e p u) left right inner ∧
      ConflictAt e p (Need e p u) right step step ∧
      ConflictAt e p (Need e p u) inner step step ∧
      ConflictAt e p (Need e p u) step tail tail := by
  obtain ⟨f,i,x,z,y,pl,el,pi,ei,cf,ex,ey⟩ := shape one
  obtain ⟨s,j,t,r,q,pr,er,pj,ej,cs,et,eq⟩ := shape two
  obtain ⟨rfl,rfl⟩ := det pl applyStep el
  obtain ⟨rfl,rfl⟩ := det pr er ex
  obtain ⟨sj,rz⟩ := det pr er ey
  subst j
  subst z
  obtain ⟨tq,_⟩ := det pj et eq
  subst q
  have sl := Need.call (edge := e) (prod := p) called
  have sr := Need.call (edge := e) (prod := p) cf
  have ss := Need.call (edge := e) (prod := p) cs
  exact ⟨_,_,⟨pl,sl,el,sr⟩,⟨pr,sr,er,ss⟩,⟨pi,.result sl pl el,ei,ss⟩,⟨pj,ss,et,.result ss pj et⟩⟩

def AtMostThree (e : V → V → V → Prop) (p u : V → Prop) :=
  ∃ a b c : V, ∀ {h x y}, ConflictAt e p (Need e p u) h x y → h = a ∨ h = b ∨ h = c

/-- In any semantically realized graph with at most three conflicting heads,
    the result of the prefix and its right numeral have the very same label. -/
theorem forced (det : FunctionalOn e p) (sem : Realized e vals) (cover : AtMostThree e p u)
    (called : u left) (applyStep : e left right inner) (one : Annotations e p u g Term.two left)
    (two : Annotations e p u g Term.two right) :
    ∃ step tail, inner = right ∧ left ≠ right ∧ right ≠ step ∧ left ≠ step ∧
      ConflictAt e p (Need e p u) left right inner ∧ ConflictAt e p (Need e p u) right step step ∧
      ConflictAt e p (Need e p u) step tail tail := by
  obtain ⟨s,t,hl,hr,hi,hs⟩ := fork (e := e) (p := p) det called applyStep one two
  have ne {x y} (link : Link e p (Need e p u) x y) : x ≠ y := by
    rintro rfl
    exact noSelfLink (edge := e) (vals := vals) (prod := p) (sel := Need e p u) sem link
  have lr := ne (show Link e p (Need e p u) left right from ⟨_,_,_,_,hl,hr,.refl⟩)
  have rs := ne (show Link e p (Need e p u) right s from ⟨_,_,_,_,hr,hs,.refl⟩)
  have ls := ne (show Link e p (Need e p u) left s from
    ⟨_,_,_,_,hl,hs,.next hr.1 hr.2.1 hr.2.2.1 .refl⟩)
  have ins := ne (show Link e p (Need e p u) inner s from ⟨_,_,_,_,hi,hs,.refl⟩)
  have il : inner ≠ left := by
    rintro rfl
    exact rs (det hl.1 hl.2.2.1 hi.2.2.1).1
  obtain ⟨x,y,z,covers⟩ := cover
  have cl := covers hl
  have cr := covers hr
  have ci := covers hi
  have cs := covers hs
  have ir : inner = right := by grind only
  exact ⟨s,t,ir,lr,rs,ls,hl,hr,hs⟩

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ RawBounded)
open Q071Principal (Literal Vertex vertex Edge Producer Call)
open Q072CanonicalCut (MapTo Laws)

abbrev pair := Term.app Term.two Term.two

private theorem mapped {T : Term} {g' : List (Vertex (Literal T))} (f : MapTo T e p u) {m : Term} {l : Site m → Vertex (Literal T)}
    (ls : Laws (Edge (Literal T)) (Producer (Literal T)) (Call (Literal T)) g' m l) :
    Annotations e p u (g'.map f.map) m (f.map (l .result)) := by
  induction m generalizing g' with
  | var i => exact .var (by simp [show g'[i]? = some (l .result) from ls])
  | lam b ih => exact .lam (f.producer ls.1) (f.edge ls.2.1) (ih ls.2.2)
  | app a b ha hb => exact .app (f.call ls.1) (f.edge ls.2.1) (ha ls.2.2.1) (hb ls.2.2.2)

/-- Every map from the literal pair graph into a three-conflict positive
    ancestor identifies the two named sites. This fixes their raw addresses. -/
theorem mapIdentifies (pos : Positive.HasType [] M ty)
    (small : AtMostThree (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)))
    (f : MapTo pair (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M))) :
    f.map (vertex (Literal pair) .result) = f.map (vertex (Literal pair) (.arg .result)) := by
  have bound : RawBounded 0 pair := by
    unfold pair Term.two
    repeat first | apply RawBounded.app | apply RawBounded.lam | apply RawBounded.var | decide
  have ls := Q076Contraction.lawsAt bound (.here : Occ pair pair) .root
  have left := mapped f ls.2.2.1
  have right := mapped f ls.2.2.2
  obtain ⟨v,_,source⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨vs,real⟩ := Q071Principal.realized (Literal M) (v := v) source
  obtain ⟨_,_,id,_,_,_,_,_,_⟩ := forced (Q071Principal.deterministic _) (vals := vs) real small
    (f.call ls.1) (f.edge ls.2.1) left right
  exact id

/-- The map above exists whenever the pair occurs under any binders in any
    finite beta-reduct of the original closed positive term. -/
theorem inAncestor (pos : Positive.HasType [] M ty)
    (small : AtMostThree (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)))
    (steps : Q001Basis.Steps M N) (site : Occ N pair) :
    ∃ f : MapTo pair (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)),
      f.map (vertex (Literal pair) .result) = f.map (vertex (Literal pair) (.arg .result)) := by
  obtain ⟨f⟩ := Q073Reduction.mapToAncestorAt (Q062PrincipalGraph.rawBoundedOfPositive pos) steps site
  exact ⟨f,mapIdentifies pos small f⟩

end Problem5.Work.Q101ThreeHeadMerge
