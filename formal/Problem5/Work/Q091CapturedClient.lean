import Problem5.Work.Q091CapturedIteration
import Problem5.Work.Q080DelayedOriginal

namespace Problem5.Work.Q091CapturedClient

open Omega Q043ConsumerSets Q048OpenTails Q071Principal Q071ProducerEdges
open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q072CanonicalCut (Laws)
open Q075Origin (pending)
open Q075RedexSites (redexHead redexClass)
open Q076Contraction (follow lawsAt)
open Q080DelayedTyping (Marked Route)
open Q091CapturedIteration (supplier)
open Q039LinearExpansion (nodes)

/-- Delete a conflict head as a producer, while retaining every originally
    selected class as a demand. The resulting graph admits a consistent split. -/
theorem retainedSplit (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (bad : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) h a b) :
    ∃ low, Split (Edge (Literal M)) (fun i => Producer (Literal M) i ∧ i ≠ h)
      (Selected M) (Selected M) low := by
  let e := Edge (Literal M)
  let p := fun i => Producer (Literal M) i ∧ i ≠ h
  let s := Selected M
  have same : Need e p s = s := by
    funext i
    apply propext
    constructor
    · intro selected
      induction selected with
      | call h => exact h
      | result _ made hit ih => exact Need.result ih made.1 hit
    · exact Need.call
  obtain ⟨u,v,cover⟩ := two
  obtain ⟨raw,_,laws⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := realized (Literal M) (v := raw) laws
  have none (i j) : ¬ Link e p s i j := by
    rintro ⟨a,b,c,d,left,right,path⟩
    have old {i a b} (one : ConflictAt e p s i a b) : (i = u ∨ i = v) ∧ i ≠ h :=
      ⟨cover ⟨one.1.1,one.2⟩,one.1.2⟩
    have hh := cover bad
    have hi := old left
    have hj := old right
    have eq : i = j := by grind
    subst j
    exact noSelfLink (vals := values) real ⟨_,_,_,_,left,right,path⟩
  obtain ⟨low,split⟩ := splitOfNoLink (use := s) (fun i j => same ▸ none i j)
  rw [same] at split
  exact ⟨low,split⟩

private theorem keepBody {M m : Term} {l : Site m → Vertex (Literal M)} {g : List (Vertex (Literal M))} {h : Vertex (Literal M)}
    (laws : Laws (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)) g m l)
    (outside : ∀ s, l s ≠ h) :
    Marked (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ h)
      (Selected M) g m (l .result) := by
  induction m generalizing g with
  | var i => exact .var laws
  | lam b ih =>
    exact .lam ⟨laws.1,outside _⟩ laws.2.1
      (ih laws.2.2 (fun s => outside (.body s)))
  | app f u ihf ihu =>
    exact .app (.call laws.1) laws.2.1
      (ihf laws.2.2.1 (fun s => outside (.fn s))) (ihu laws.2.2.2 (fun s => outside (.arg s)))

/-- λy a.(λx.b) (λp.(λz.y) U), with arbitrary client b and side computation U. -/
def subject (b U : Term) : Term := .lam (.lam (.app (.lam b) (supplier U)))

private abbrev top : Occ (subject b U) (.app (.lam b) (supplier U)) := .body (.body .here)
private abbrev pSite (b U : Term) : Site (subject b U) := .body (.body (.arg .binder))
private abbrev bot := packageTy 0

/-- Synthesize the unreduced supplier at a chosen result in its actual context. -/
private theorem valueAt
    (pos : Positive.HasType [] (subject b U) ty)
    (two : Q073Reduction.AtMostTwo (subject b U)) (edge : Linked (subject b U) i j)
    (need : Selected (subject b U) (vertex (Literal _) (embedSite (.arg top) .result)))
    {d : List Kind} {param r out : Ty} (pp : Proper d param) (pr : Proper d r) (po : Proper d out)
    (cap : Selected (subject b U) (vertex (Literal _) (pSite b U)) →
      param = bot ∨ param = prefixTy (nodes (subject b U)) r) :
    SystemF d [bot,bot] (supplier U) (.arr param out) := by
  let root := Occ.arg (top (b := b) (U := U))
  let atU : Occ (supplier U) U := .arg (.body .here)
  let ss : List (Site (subject b U)) := [pSite b U,.body .binder,.binder]
  have sc : RawScope (subject b U) (follow root atU) ss := .arg (.body (.arg (.body (.body .root))))
  have env : Q081FiniteArguments.Env (subject b U) ss d [param,bot,bot] (nodes (subject b U)) r := by
    intro i v loc
    cases i with
    | zero => cases loc; exact ⟨_,rfl,pp,cap⟩
    | succ i => cases i with
      | zero => cases loc; exact ⟨_,rfl,properPackage 0,fun _ => Or.inl rfl⟩
      | succ i => cases i with
        | zero => cases loc; exact ⟨_,rfl,properPackage 0,fun _ => Or.inl rfl⟩
        | succ i =>
          change ([] : List (Site (subject b U)))[i]? = some v at loc
          simp at loc
  have quiet {m} (p : Occ (supplier U) (.lam m)) := Q081InnerQuiet.innerQuiet pos two edge top need p
  have budget {m} (p : Occ (subject b U) m) : pending p ≤ nodes (subject b U) := by
    have := Q081InnerQuiet.pendingBudget p
    omega
  obtain ⟨t,pt,typed,_⟩ := Q081FiniteArguments.synthesizeIn (Q062PrincipalGraph.rawBoundedOfPositive pos)
    root quiet budget pr atU sc env [] rfl (by simp)
  exact .lam pp (.app (.lam pt (openPackage (n := 0) (.var rfl (properPackage 0)) po)) typed)

/-- Any client of the captured erasing supplier has a proper strict System F
    typing, provided the entire term is positive, has at most two conflicts,
    and selects this operand. The client and the unreduced side term are arbitrary. -/
theorem original (b U : Term) (pos : Positive.HasType [] (subject b U) ty)
    (two : Q073Reduction.AtMostTwo (subject b U))
    (need : Selected (subject b U) (vertex (Literal _) (embedSite (.arg top) .result))) :
    ∃ t, Proper [] t ∧ SystemF [] [] (subject b U) t := by
  classical
  let M := subject b U
  let root := top (b := b) (U := U)
  let graph := Literal M
  let lab := vertex graph
  let h := redexHead root
  let keep := fun v => Producer graph v ∧ v ≠ h
  let q := lab (embedSite (.arg root) .result)
  let d := nodes M
  let outer : List (Site M) := [.body .binder,.binder]
  have sr : RawScope M root outer := .body (.body .root)
  have bound := Q062PrincipalGraph.rawBoundedOfPositive pos
  have laws := lawsAt bound root sr
  have fn := laws.2.2.1
  have agree : lab (embedSite (.fn root) .binder) = q :=
    (deterministic graph fn.1 fn.2.1 laws.2.1).1
  have binderNeeded : Selected M (lab (embedSite (.fn root) .binder)) := by rw [agree]; exact need
  have bad := Q075Origin.pendingConflict (.fn root) (Nat.zero_lt_succ _) binderNeeded
  obtain ⟨low,rules⟩ := retainedSplit pos two bad
  have outside (s : Site b) : lab (embedSite (.body (.fn root)) s) ≠ h := by
    intro eq
    have impossible := redexClass (p := root) eq
    cases impossible
  have ann := keepBody (h := h) fn.2.2 outside
  change Marked (Edge graph) keep (Selected M)
    (lab (embedSite (.fn root) .binder) :: outer.map lab) b _ at ann
  rw [agree] at ann
  have determ : FunctionalOn (Edge graph) keep := fun p => deterministic graph p.1
  have applyClient {t : Ty} (pt : Proper [] t) (val : SystemF [] [bot,bot] (supplier U) t)
      (accept : (∃ n, t = packageTy n) ∨ ∃ k base, t = prefixTy k base ∧
        Q078PackageInterface.PackageCaller base ∧ Route (Edge graph) keep (Selected M) k q) :
      ∃ r, Proper [] r ∧ SystemF [] [] M r := by
    obtain ⟨out,po,body⟩ := Q080DelayedTyping.typingWithBinder ann determ rules pt accept
    exact ⟨_,.arr (properPackage 0) (.arr (properPackage 0) po),
      .lam (properPackage 0) (.lam (properPackage 0) (.app (.lam pt body) val))⟩
  by_cases linked : ∃ i j, Linked M i j
  · obtain ⟨i,j,edge⟩ := linked
    by_cases demanded : Selected M (lab (pSite b U))
    · let t := Q078UnaryPackage.callerScheme d 0
      have scheme := Q078UnaryPackage.generalCaller d 0
      have val : SystemF [] [bot,bot] (supplier U) t := by
        apply SystemF.gen
        exact valueAt pos two edge need (properPrefix d (Proper.var rfl))
          (Proper.var rfl) (Proper.var rfl) (fun _ => Or.inr rfl)
      have valueLaws := laws.2.2.2
      have made : keep q := ⟨valueLaws.1,by
        intro eq
        have impossible := redexClass (p := root) eq
        cases impossible⟩
      have first : Q078PackageInterface.FirstInput (Edge graph) keep (Selected M) q :=
        Q078IdentityTyping.firstInputOfSelected made valueLaws.2.1 determ (fun other _ => other.called demanded)
      exact applyClient scheme.proper val (.inr ⟨0,t,rfl,scheme,.last first⟩)
    · have val : SystemF [] [bot,bot] (supplier U) (packageTy 1) := by
        apply SystemF.gen
        apply SystemF.gen
        exact valueAt pos two edge need (Proper.var rfl) (Proper.var (i := 0) rfl)
          (Proper.var rfl) (fun selected => (demanded selected).elim)
      exact applyClient (properPackage 1) val (.inl ⟨1,rfl⟩)
  · exact closedNoLinks bound (fun i j edge => linked ⟨i,j,edge⟩)

end Problem5.Work.Q091CapturedClient
