import Problem5.Work.Q080NormalTelescope
import Problem5.Work.Q076Contraction
import Problem5.Work.Q066NormalProjection

namespace Problem5.Work.Q080NormalTelescopeSyntax

open Q080NormalTelescope

open Q038SourceSemantics (Site Value arrow)
open Q016Identity (nest)
open Q072CanonicalCut (Laws)
open Q071ProducerEdges (Realized Need ConflictAt)
open Q066NormalProjection (headArity)
open Q071Principal (vertex Literal Selected Producer Edge Call)
open Q039LinearExpansion (Context redex)
open Q076Contraction (slot operand)

/-- A leading binder's literal site, indexed from the outermost lambda.
    Theorems use this function only at i < k. -/
def binderSite (b : Term) : (k i : Nat) → Site (nest k b)
  | 0, _ => .result
  | _+1, 0 => .binder
  | k+1, i+1 => .body (binderSite b k i)

private def lambdaSite (b : Term) : (k i : Nat) → Site (nest k b)
  | 0, _ => .result
  | _+1, 0 => .result
  | k+1, i+1 => .body (lambdaSite b k i)

def inside {b : Term} : (k : Nat) → Site b → Site (nest k b)
  | 0, s => s
  | k+1, s => .body (inside k s)

def stack {b : Term} : (k : Nat) → (Site (nest k b) → V) → List V → List V
  | 0, _, g => g
  | k+1, l, g => stack k (fun s => l (.body s)) (l .binder :: g)

private theorem stackOutside (l : Site (nest k b) → V) (g : List V) (n : Nat) :
    (stack k l g)[k+n]? = g[n]? := by
  induction k generalizing g n with
  | zero => simp [stack]
  | succ k ih =>
    rw [show k+1+n = k+(n+1) by omega]
    exact ih _ _ (n+1)

theorem lookupBinder (l : Site (nest k b) → V) (g : List V) (hi : i < k) :
    (stack k l g)[k-1-i]? = some (l (binderSite b k i)) := by
  induction k generalizing g i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simpa [stack,binderSite] using stackOutside (k := k) (fun s => l (.body s)) (l .binder :: g) 0
    | succ i =>
      have eq : k+1-1-(i+1) = k-1-i := by omega
      rw [eq]
      exact ih _ _ (by omega)

private theorem liftRight (eq : v = arrow a b) (n : Nat) :
    right n b = right (n+1) v := by
  have step : right 1 v = b := eq ▸ outputOfArrow _ _
  rw [← step,rightAdd,Nat.add_comm 1 n]

theorem bodyLaws {l : Site (nest k b) → V} (h : Laws e p u g (nest k b) l) :
    Laws e p u (stack k l g) b (fun s => l (inside k s)) := by
  induction k generalizing g with
  | zero => exact h
  | succ k ih => exact ih h.2.2

private theorem bodyFacts {l : Site (nest k b) → V} (h : Laws e p u g (nest k b) l)
    (real : Realized e vals) (sel : Need e p u (l .result)) :
    Laws e p u (stack k l g) b (fun s => l (inside k s)) ∧
    Need e p u (l (inside k .result)) ∧ vals (l (inside k .result)) = right k (vals (l .result)) := by
  induction k generalizing g with
  | zero => exact ⟨h,sel,rfl⟩
  | succ k ih =>
    obtain ⟨hb,sb,endAt⟩ := ih h.2.2 (.result sel h.1 h.2.1)
    exact ⟨hb,sb,endAt.trans (liftRight (real h.2.1) k)⟩

private theorem frameFacts {l : Site (nest k b) → V} (h : Laws e p u g (nest k b) l)
    (real : Realized e vals) (sel : Need e p u (l .result)) (hi : i < k) :
    let head := l (lambdaSite b k i)
    let arg := l (binderSite b k i)
    p head ∧ Need e p u head ∧ (∃ z, e head arg z) ∧ vals head = right i (vals (l .result)) := by
  induction k generalizing g i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => exact ⟨h.1,sel,⟨_,h.2.1⟩,rfl⟩
    | succ i =>
      obtain ⟨made,yes,ed,atDepth⟩ := ih h.2.2 (.result sel h.1 h.2.1) (i := i) (by omega)
      exact ⟨made,yes,ed,atDepth.trans (liftRight (real h.2.1) i)⟩

private theorem misses {l : Site (nest k b) → V} (h : Laws e p u g (nest k b) l)
    (root : l .result ≠ outer) (child : ∀ {h x y}, e h x y → y ≠ outer) (hi : i < k) :
    l (lambdaSite b k i) ≠ outer := by
  induction k generalizing g i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => exact root
    | succ i => exact ih h.2.2 (child h.2.1) (by omega)

/-- A variable applied to finitely many arbitrary raw arguments. -/
inductive HeadAt (j : Nat) : Term → Prop where
  | var : HeadAt j (.var j)
  | app : HeadAt j f → HeadAt j (.app f u)

theorem findHead (norm : Q029NormalSpine.Normal b) (sc : Q001Basis.InScope k b)
    (neutral : ∀ z, b ≠ .lam z) : ∃ j, j < k ∧ HeadAt j b := by
  induction b with
  | var j => exact ⟨j,sc,.var⟩
  | lam z _ => exact (neutral _ rfl).elim
  | app f u ih _ =>
    obtain ⟨j,lt,hd⟩ := ih norm.1 sc.1 norm.2.2
    exact ⟨j,lt,.app hd⟩

private theorem headFacts {l : Site b → V} (head : HeadAt j b) (h : Laws e p u g b l)
    (real : Realized e vals) (sel : Need e p u (l .result)) (loc : g[j]? = some a) :
    Need e p u a ∧ right (headArity b) (vals a) = vals (l .result) := by
  induction head with
  | var =>
    have eq := Option.some.inj (loc.symm.trans h)
    exact ⟨eq ▸ sel,congrArg vals eq⟩
  | app _ ih =>
    obtain ⟨yes,step⟩ := ih h.2.2.1 (.call h.1)
    exact ⟨yes,(congrArg Q041SingleProducer.output step).trans (real h.2.1 ▸ outputOfArrow _ _)⟩


/-- The selected leading binder is exactly the variable at the head of the
    final body. In the raw body j is a de Bruijn index, whereas i counts
    leading lambdas from the outside. The head arguments may be arbitrary. -/
theorem binderSelectedIff (C : Context) (head : HeadAt j b) (bound : j < k)
    (pos : Positive.HasType [] (C.fill (redex client (nest k b))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (nest k b))))
    (yes : Selected (C.fill (redex client (nest k b))) (operand C client (nest k b))) (hi : i < k) :
    let M := C.fill (redex client (nest k b))
    Selected M (vertex (Literal M) (slot C (.arg (binderSite b k i)))) ↔ i = k-1-j := by
  let W := nest k b
  let M := C.fill (redex client W)
  let l : Site W → Q071Principal.Vertex (Literal M) := fun s => vertex (Literal M) (slot C (.arg s))
  let occ := Q076Contraction.holeOcc (redex client W) C
  let outer := Q075RedexSites.redexHead occ
  have atOuter : outer = vertex (Literal M) (slot C (.fn .result)) :=
    congrArg (vertex (Literal M)) (Q076Contraction.atHole C (.fn .result))
  have old := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨g,localLaws⟩ := Q076Contraction.lawsInHole C old
  have hW : Laws (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)) g W l := localLaws.2.2.2
  obtain ⟨sites,_,source⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨v,real⟩ := Q071Principal.realized (Literal M) (v := sites) source
  let j' := k-1-j
  have hj : j' < k := by dsimp [j']; omega
  have index : k-1-j' = j := by dsimp [j']; omega
  have found := lookupBinder l g hj
  rw [index] at found
  obtain ⟨body,bodySel,bodyOut⟩ := bodyFacts hW real yes
  obtain ⟨chosen,called⟩ := headFacts head body real bodySel found
  change Selected M (l (binderSite b k i)) ↔ i = j'
  refine ⟨?_,fun eq => eq ▸ chosen⟩
  intro other
  apply Classical.byContradiction
  intro ne
  obtain ⟨pj,sj,⟨bj,ej⟩,vj⟩ := frameFacts hW real yes hj
  obtain ⟨pi,si,⟨bi,ei⟩,vi⟩ := frameFacts hW real yes hi
  have unequal := distinctAtHead hj ne (vj ▸ real ej) (called.trans bodyOut)
  have sep : l (lambdaSite b k i) ≠ l (lambdaSite b k j') := by
    intro eq
    exact unequal (vi.symm.trans ((congrArg v eq).trans vj))
  have outerConflict : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) outer
      (l .result) (vertex (Literal M) (slot C .result)) := by
    rw [atOuter]
    exact ⟨localLaws.2.2.1.1,.call localLaws.1,localLaws.2.1,yes⟩
  have first := (Q075RedexSites.missesRedex occ localLaws.2.1).1
  have off (a : Nat) (ha : a < k) : l (lambdaSite b k a) ≠ outer :=
    misses hW first (fun h => (Q075RedexSites.missesRedex occ h).2) ha
  obtain ⟨x,y,cover⟩ := two
  have o := cover outerConflict
  have u := cover ⟨pi,si,ei,other⟩
  have w := cover ⟨pj,sj,ej,chosen⟩
  have oi := off i hi
  have oj := off j' hj
  grind only

/-- Closed β-normal suppliers with a maximal prefix satisfy the positional
    criterion without a separately supplied head witness. -/
theorem normalSelection (C : Context) (norm : Q029NormalSpine.Normal b) (sc : Q001Basis.InScope k b)
    (neutral : ∀ z, b ≠ .lam z) (pos : Positive.HasType [] (C.fill (redex client (nest k b))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (nest k b))))
    (yes : Selected (C.fill (redex client (nest k b))) (operand C client (nest k b))) :
    ∃ j, j < k ∧ HeadAt j b ∧ ∀ i, i < k →
      (Selected (C.fill (redex client (nest k b)))
        (vertex (Literal _) (slot C (.arg (binderSite b k i)))) ↔ i = k-1-j) := by
  obtain ⟨j,lt,head⟩ := findHead norm sc neutral
  exact ⟨j,lt,head,fun _ hi => binderSelectedIff C head lt pos two yes hi⟩


theorem maximalPrefix (W : Term) (norm : Q029NormalSpine.Normal W) (scope : Q001Basis.InScope n W) :
    ∃ k b, W = nest k b ∧ Q029NormalSpine.Normal b ∧ Q001Basis.InScope (k+n) b ∧ ∀ z, b ≠ .lam z := by
  induction W generalizing n with
  | var j => exact ⟨0,_,rfl,norm,by simpa using scope,by intro _ eq; cases eq⟩
  | app f a _ _ => exact ⟨0,_,rfl,norm,by simpa using scope,by intro _ eq; cases eq⟩
  | lam body ih =>
    obtain ⟨k,b,eq,nb,sb,head⟩ := ih norm scope
    exact ⟨k+1,b,congrArg Term.lam eq,nb,by simpa [Nat.add_assoc,Nat.add_comm 1 n] using sb,head⟩

/-- Start with an arbitrary closed normal raw operand. The conclusion exposes
    its maximal prefix, resolves the final head, and tests every leading binder
    against selection in the literal quotient of the original term. -/
theorem closedNormalSelection (C : Context) (norm : Q029NormalSpine.Normal W) (scope : Q001Basis.InScope 0 W)
    (pos : Positive.HasType [] (C.fill (redex client W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client W)))
    (yes : Selected (C.fill (redex client W)) (operand C client W)) :
    ∃ k b j, W = nest k b ∧ j < k ∧ HeadAt j b ∧ ∀ i, i < k →
      (Selected (C.fill (redex client (nest k b)))
        (vertex (Literal _) (slot C (.arg (binderSite b k i)))) ↔ i = k-1-j) := by
  obtain ⟨k,b,rfl,nb,sb,head⟩ := maximalPrefix W norm scope
  obtain ⟨j,lt,atHead,criterion⟩ := normalSelection C nb (by simpa using sb) head pos two yes
  exact ⟨k,b,j,rfl,lt,atHead,criterion⟩

/-- λa b.b (a b) has calls on both binders. If it is supplied at a
    selected redex of a closed positive term, two conflict heads never suffice. -/
theorem nestedCallNeedsThree (C : Context) (client : Term) :
    let b := Term.app (.var 0) (.app (.var 1) (.var 0))
    let W := nest 2 b
    let M := C.fill (redex client W)
    Positive.HasType [] M ty → Selected M (operand C client W) → ¬ Q073Reduction.AtMostTwo M := by
  intro b W M pos yes two
  let l : Site W → Q071Principal.Vertex (Literal M) := fun s => vertex (Literal M) (slot C (.arg s))
  have old := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨g,rules⟩ := Q076Contraction.lawsInHole C old
  have supply : Laws (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)) g W l := rules.2.2.2
  have inner := supply.2.2.2.2.2.2.2
  have first : some (l .binder) = some (l (.body (.body (.arg (.fn .result))))) := inner.2.2.1
  have sel : Selected M (l .binder) := Option.some.inj first ▸ Need.call inner.1
  have head : HeadAt 0 b := .app .var
  have bad := (binderSelectedIff (k := 2) (i := 0) C head (by decide) pos two yes (by decide)).mp sel
  contradiction

end Problem5.Work.Q080NormalTelescopeSyntax
