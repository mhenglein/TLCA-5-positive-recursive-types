import Problem5.Work.Q100Heterogeneous

namespace Problem5.Work.Q100ExternalTerminal

open Omega Q043ConsumerSets Q048OpenTails Q084SupplierSpine
open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ RawScope RawBounded)
open Q071Principal Q071ProducerEdges
open Q075Origin (pending)
open Q076Contraction (follow lawsAt)
open Q098FramePaths (lab Facts)
open Q094CapturedContext (Captures)

private theorem scope {n : Nat} {m : Term} : RawBounded n m → Q001Basis.InScope n m
  | .var h => h
  | .lam h => by simpa [Q001Basis.InScope] using scope h
  | .app a b => ⟨scope a,scope b⟩

private theorem quietSpine {root : Occ M W} (facts : Facts root) (p : Occ W m) :
    quiet (Selected M) (pending (follow root p)) (lab root p) := by
  induction m with
  | var => trivial
  | app f u ih _ => exact ih (.fn p)
  | lam b ih => exact ⟨facts.quiet p,ih (.body p)⟩

/-- A selected terminal is either an actual external variable with a selected
    declaration, or an internally bound unmatched frame. -/
theorem source {root : Occ M W} (facts : Facts root) (p : Occ W m)
    (sc : RawScope M (follow root p) ss) (selected : Selected M (lab root p .result)) :
    match binding m (pending (follow root p)) with
    | .outside i => ∃ s, ss[i]? = some s ∧ Selected M (vertex (Literal M) s)
    | .supplied => False
    | .frame _ => True := by
  let k := pending (follow root p)
  change match binding m k with | .outside i => _ | .supplied => _ | .frame _ => _
  have bounded : RawBounded ss.length m := by
    simpa only [Nat.zero_add] using Q062PrincipalGraph.rawScopeBounded facts.bound sc
  obtain ⟨terminal,loc⟩ := terminalAt (scope bounded) (lawsAt facts.bound (follow root p) sc)
    selected (fun h => Need.call h) (fun pr s e => Need.result s pr e) (quietSpine facts p)
  change (match binding m k with | .outside i => _ | .supplied => _ | .frame _ => _) at loc
  cases eq : binding m k with
  | supplied => rwa [eq] at loc
  | frame => trivial
  | outside i =>
    rw [eq] at loc
    obtain ⟨s,atS,eqS⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ loc.2)
    exact ⟨s,atS,eqS.symm ▸ terminal⟩

/-- Follow an external index through a lambda, including matched lambdas. -/
theorem outsideBody {b : Term} {k i : Nat} (h : binding (.lam b) k = .outside i) :
    binding b k.pred = .outside (i+1) := by
  rw [binding] at h
  cases v : binding b k.pred with
  | outside j =>
    cases j with
    | zero => rw [v] at h; cases k <;> contradiction
    | succ j => rw [v] at h; change Binding.outside j = .outside i at h; cases h; rfl
  | supplied => rw [v] at h; contradiction
  | frame j => rw [v] at h; contradiction

theorem liftLookup {e : List Ty} {i : Nat} (hit : e[i]? = some (packageTy 0)) :
    (e.map (Ty.rename Nat.succ))[i]? = some (packageTy 0) := by
  simp [hit,Q062OneConflict.packageRen]

/-- In the real enclosing context from C117 the terminal declaration is bottom. -/
theorem outsideLookup {root : Occ M W} (facts : Facts root) (p : Occ W m)
    (sc : RawScope M (follow root p) ss) (sel : Selected M (lab root p .result))
    (ext : binding m (pending (follow root p)) = .outside i) (ctx : Captures M ss d e) :
    e[i]? = some (packageTy 0) := by
  have h := source facts p sc sel
  rw [ext] at h
  obtain ⟨s,atS,selected⟩ := h
  obtain ⟨t,atT,_,eq⟩ := ctx i s atS
  simpa only [eq selected] using atT

end Problem5.Work.Q100ExternalTerminal
