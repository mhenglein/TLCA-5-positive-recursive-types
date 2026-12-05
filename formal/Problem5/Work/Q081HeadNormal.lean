import Problem5.Work.Q081IndependentClients
import Problem5.Work.Q081FiniteArguments

namespace Problem5.Work.Q081HeadNormal

open Omega Q043ConsumerSets Q048OpenTails
open Q001Basis (InScope)
open Q016Identity (nest)
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex nodes)
open Q062PrincipalGraph (Occ embedSite RawScope)
open Q062SpineReplay (apps)
open Q071Principal (Literal Selected Linked vertex)
open Q075Origin (pending)
open Q076Contraction (operand slot holeOcc atHole follow)
open Q080NormalTelescopeSyntax (HeadAt stack)
open Q081HeadScopes (belowPrefix prefixScope spineSites)

/-- Each immediate argument starts with no pending applications. Its target
    environment covers its free variable indices, including the distinguished head. -/
private abbrev ArgumentTyping (W : Term) (D : Nat) : Prop :=
  ∀ {u} (part : Occ W u) {ss : List (Site W)} {d : List Kind} {g : List Ty} {t : Ty},
    RawScope W part ss → pending part = 0 → Proper d t →
    (∀ (i : Nat) (s : Site W), ss[i]? = some s → ∃ a, g[i]? = some a ∧ Proper d a ∧
      (Selected W (vertex (Literal W) s) → a = prefixTy D t ∨ a = packageTy 0)) →
    ∃ a, Proper d a ∧ SystemF d g u a

private theorem fromArguments (C : Context) (us : List Term) (lt : j < k)
    (pos : Positive.HasType [] (C.fill (redex client (nest k (apps (.var j) us)))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (nest k (apps (.var j) us)))))
    (needed : Selected _ (operand C client (nest k (apps (.var j) us))))
    (build : ArgumentTyping (nest k (apps (.var j) us)) (nodes (nest k (apps (.var j) us)))) :
    ∃ out, Proper [] out ∧ SystemF [] [] (C.fill (redex client (nest k (apps (.var j) us)))) out := by
  let b := apps (.var j) us
  let W := nest k b
  let M := C.fill (redex client W)
  let root := holeOcc (redex client W) C
  let r : Occ M W := .arg root
  let top := belowPrefix b k (.here : Occ W W)
  let D := nodes W
  let localRoot : Occ W W := .here
  have scB := prefixScope k (.here : Occ W W) localRoot (ss := []) (.root : RawScope W .here [])
  obtain ⟨_,sites⟩ := spineSites us top localRoot scB
  have finite := Q081InnerQuiet.pendingBudget top
  have fits : us.length ≤ D := by
    have h := Q081HeadScopes.spineBudget (.var j) us
    change _ + nodes (apps (.var j) us) ≤ D at finite
    omega
  let pre := k-1-j
  have len : pre+1+j = k := by dsimp [pre]; omega
  have split : nest k b = Q080DelayedHeads.leading pre (.lam (Q080DelayedHeads.leading j b)) := by
    rw [Q080DelayedHeads.leadingNest,Q080DelayedHeads.leadingNest,← Q080NormalClients.nestAround,len]
  have atHead : HeadAt j b := Q081HeadScopes.headApps us .var
  have scheme : ∀ {d g}, SystemF d g (nest pre (.lam (nest j b)))
      (prefixTy pre (Q078UnaryPackage.callerScheme D (j+(D-us.length)))) := by
    intro d g
    apply Q080PrefixContexts.around
    intro dy gamma tail proper env
    have types (i : Nat) (s : Site W) (lookup : (stack k (embedSite localRoot) [])[i]? = some s) :
        ∃ a, gamma[i]? = some a ∧ Proper dy a ∧
        (Selected W (vertex (Literal W) s) → a = prefixTy D tail ∨ a = packageTy 0) := by
      obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp lookup
      have hi : i < k := by simpa only [Q081HeadScopes.stackLength,List.length_nil,Nat.add_zero] using bound
      obtain ⟨a,atI,pr,which⟩ := env i (by omega)
      refine ⟨a,atI,pr,fun yes => Or.inl (which ?_)⟩
      have mapped := Q081InnerQuiet.selectedAt (Q062PrincipalGraph.rawBoundedOfPositive pos) r s yes
      have loc : ((stack k (embedSite localRoot) []).map (embedSite r))[i]? = some (embedSite r s) := by
        simp [lookup]
      rw [Q081HeadScopes.mapStack] at loc
      exact Q081HeadScopes.selectedIndex C atHead lt pos two needed hi [] loc mapped
    have argTypes (u : Term) (mem : u ∈ us) : ∃ a, Proper dy a ∧ SystemF dy gamma u a := by
      obtain ⟨fn,q,atQ⟩ := sites u mem
      have inside : RawScope W q (stack k (embedSite localRoot) []) := by simpa only [localRoot,Q081HeadScopes.followHere] using atQ
      exact build (.arg q) (RawScope.arg inside) rfl proper types
    obtain ⟨a,atJ,pr,eq⟩ := env j (by omega)
    obtain rfl := eq rfl
    have head : SystemF dy gamma (.var j) (prefixTy us.length (prefixTy (D-us.length) tail)) := by
      rw [Q078UnaryPackage.prefixAdd,show us.length+(D-us.length) = D by omega]
      exact .var atJ pr
    exact Q081Independent.applyIndependent us us.length rfl head argTypes
  change Positive.HasType [] (C.fill (redex client (nest k b))) ty at pos
  change Q073Reduction.AtMostTwo (C.fill (redex client (nest k b))) at two
  change Selected _ (operand C client (nest k b)) at needed
  change ∃ t, Proper [] t ∧ SystemF [] [] (C.fill (redex client (nest k b))) t
  rw [split] at pos two needed ⊢
  apply Q080DelayedHeads.headOriginal C pre j (Q080NormalClients.asDelayedHead atHead) pos two needed
    (Q078UnaryPackage.generalCaller D (j+(D-us.length)))
  simpa only [Q080DelayedHeads.leadingNest] using @scheme


private theorem asBounded (scope : InScope n u) : Q062PrincipalGraph.RawBounded n u := by
  induction u generalizing n with
  | var => exact .var scope
  | lam u ih => exact .lam (ih scope)
  | app f u ihf ihu => exact .app (ihf scope.1) (ihu scope.2)

private theorem stripPrefix (k : Nat) (scope : InScope n (nest k b)) : InScope (k+n) b := by
  induction k generalizing n with
  | zero => simpa only [nest,Nat.zero_add] using scope
  | succ k ih => simpa only [Nat.succ_add,Nat.add_succ] using ih (n := n+1) scope

/-- Every selected closed supplier in head normal form works in the unchanged
    positive two-head term. Its arguments may capture any leading binder or
    contain arbitrary redexes, and the surrounding client can use it at any arity. -/
theorem headNormalOriginal (C : Context) (k j : Nat) (us : List Term)
    (closed : InScope 0 (nest k (apps (.var j) us)))
    (pos : Positive.HasType [] (C.fill (redex client (nest k (apps (.var j) us)))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (nest k (apps (.var j) us)))))
    (needed : Selected _ (operand C client (nest k (apps (.var j) us)))) :
    ∃ out, Proper [] out ∧ SystemF [] [] (C.fill (redex client (nest k (apps (.var j) us)))) out := by
  classical
  let W := nest k (apps (.var j) us)
  let M := C.fill (redex client W)
  let root := holeOcc (redex client W) C
  have sc : InScope k (apps (.var j) us) := by simpa using stripPrefix k closed
  have lt : j < k := (Q081HeadScopes.scopeArgs us sc).1
  by_cases linked : ∃ i j, Linked M i j
  · obtain ⟨i,j',edge⟩ := linked
    have need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)) := by
      simpa only [root,embedSite,atHole] using needed
    have quiet {z} (p : Occ W (.lam z)) (live : 0 < pending p) :
        ¬ Selected W (vertex (Literal W) (embedSite p .binder)) :=
      Q081InnerQuiet.quietInside pos two edge root need (.here : Occ W W) p live
    apply fromArguments C us lt pos two needed
    intro u part ss d gamma tail inside zero proper env
    have ok : Q081FiniteArguments.Env W ss d gamma (nodes W) tail := by
      intro i s loc
      obtain ⟨a,h,pr,capacity⟩ := env i s loc
      exact ⟨a,h,pr,fun sel => (capacity sel).symm⟩
    have maxPending {v : Term} (p : Occ W v) : pending p ≤ nodes W := by
      have h := Q081InnerQuiet.pendingBudget p
      omega
    obtain ⟨a,pr,typed,_⟩ := Q081FiniteArguments.synthesize (asBounded closed) (@quiet)
      (@maxPending) proper part inside ok [] (by simp [zero]) (by simp)
    exact ⟨a,pr,typed⟩
  · exact Q071Principal.closedNoLinks (Q062PrincipalGraph.rawBoundedOfPositive pos)
      (fun i j h => linked ⟨_,_,h⟩)

end Problem5.Work.Q081HeadNormal
