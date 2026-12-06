import Problem5.Work.Q091CapturedClient
import Problem5.Work.Q091OpenMarked

namespace Problem5.Work.Q094CapturedContext

open Omega Q043ConsumerSets Q048OpenTails Q071Principal Q071ProducerEdges
open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q075Origin (pending)
open Q075RedexSites (redexHead redexClass)
open Q076Contraction (follow lawsAt)
open Q039LinearExpansion (nodes)

def supplier (j : Nat) (U : Term) : Term := .lam (.app (.lam (.var (j+2))) U)

private abbrev bot := packageTy 0

/-- Actual outer declarations with bottom on every selected class. Unselected
    declarations may have different arbitrary proper types. -/
def Captures (M : Term) (ss : List (Site M)) (d : List Kind) (e : List Ty) : Prop :=
  ∀ (k : Nat) s, ss[k]? = some s → ∃ t, e[k]? = some t ∧ Proper d t ∧
    (Selected M (vertex (Literal M) s) → t = bot)

private theorem liftCaptures (ctx : Captures M ss d e) :
    Captures M ss (.star :: d) (e.map (Ty.rename Nat.succ)) := by
  intro k s hit
  obtain ⟨t,atT,pt,kind⟩ := ctx k s hit
  refine ⟨_,by simp [atT],properRen (r := Nat.succ) pt (fun _ h => h),?_⟩
  intro selected
  rw [kind selected]
  exact Q062OneConflict.packageRen _

private abbrev inner {M : Term} (root : Occ M (.app (.lam b) (supplier j U))) :
    Occ M (.app (.lam (.var (j+2))) U) := .body (.arg root)

/-- The internal erasing redex selects its actual external return declaration. -/
theorem selectedReturn (bound : Q062PrincipalGraph.RawBounded 0 M) (root : Occ M (.app (.lam b) (supplier j U)))
    (scope : RawScope M root ss) :
    ∃ s, ss[j]? = some s ∧ Selected M (vertex (Literal M) s) := by
  let p := inner root
  let term := Occ.body (.fn p)
  let env : List (Site M) := embedSite (.fn p) .binder :: embedSite (.arg root) .binder :: ss
  have sc : RawScope M term env := .body (.fn (.body (.arg scope)))
  obtain ⟨s,loc⟩ := Q062PrincipalGraph.rawScopeVarLookup bound sc
  have actual : ss[j]? = some s := loc
  have eq : vertex (Literal M) (embedSite term .result) = vertex (Literal M) s :=
    Quotient.sound (Same.binder ⟨j+2,term,env,sc,loc,rfl⟩)
  have used : Selected M (vertex (Literal M) (embedSite (.fn p) .result)) :=
    Need.call ⟨_,_,p,rfl⟩
  have made : Producer (Literal M) (vertex (Literal M) (embedSite (.fn p) .result)) :=
    ⟨_,⟨_,.fn p,rfl⟩,rfl⟩
  have carried := Need.result used made (.site (Q062PrincipalGraph.liftArrowAt (.fn p) .lam))
  exact ⟨s,actual,eq ▸ carried⟩

private theorem valueAt (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i k) (root : Occ M (.app (.lam b) (supplier j U))) (scope : RawScope M root ss)
    (need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)))
    (ctx : Captures M ss d e) {param r out : Ty} (pp : Proper d param) (pr : Proper d r) (po : Proper d out)
    (cap : Selected M (vertex (Literal M) (embedSite (.arg root) .binder)) →
      param = bot ∨ param = prefixTy (nodes M) r) :
    SystemF d e (supplier j U) (.arr param out) := by
  let atU : Occ (supplier j U) U := .arg (.body .here)
  let atP := embedSite (.arg root) .binder
  have sc : RawScope M (follow (.arg root) atU) (atP :: ss) := .arg (.body (.arg scope))
  have env : Q081FiniteArguments.Env M (atP :: ss) d (param :: e) (nodes M) r := by
    intro index s loc
    cases index with
    | zero => cases loc; exact ⟨param,rfl,pp,cap⟩
    | succ k =>
      obtain ⟨t,found,pt,yes⟩ := ctx k s loc
      exact ⟨t,found,pt,fun h => Or.inl (yes h)⟩
  have budget {m} (p : Occ M m) : pending p ≤ nodes M := by
    have := Q081InnerQuiet.pendingBudget p
    omega
  have quiet {m} (p : Occ (supplier j U) (.lam m)) := Q081InnerQuiet.innerQuiet pos two edge root need p
  obtain ⟨t,pt,typed,_⟩ := Q081FiniteArguments.synthesizeIn (Q062PrincipalGraph.rawBoundedOfPositive pos)
    (.arg root) quiet budget pr atU sc env [] rfl (by simp)
  obtain ⟨s,loc,sel⟩ := selectedReturn (Q062PrincipalGraph.rawBoundedOfPositive pos) root scope
  obtain ⟨y,hit,_,eq⟩ := ctx j s loc
  rw [eq sel] at hit
  exact .lam pp (.app (.lam pt (openPackage (n := 0) (.var hit (properPackage 0)) po)) typed)

/-- The selection status of the supplier's parameter determines a single type
    that can be shared by its client, in the actual open environment. -/
theorem interface (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i k) (root : Occ M (.app (.lam b) (supplier j U))) (scope : RawScope M root ss)
    (need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)))
    (ctx : Captures M ss d e) :
    let sel := Selected M (vertex (Literal M) (embedSite (.arg root) .binder))
    (sel → SystemF d e (supplier j U) (Q078UnaryPackage.callerScheme (nodes M) 0)) ∧
    (¬sel → SystemF d e (supplier j U) (packageTy 1)) := by
  constructor
  · intro _
    apply SystemF.gen
    exact valueAt pos two edge root scope need (liftCaptures ctx)
      (properPrefix _ (Proper.var rfl)) (Proper.var rfl) (Proper.var rfl) (fun _ => Or.inr rfl)
  · intro none
    apply SystemF.gen
    apply SystemF.gen
    exact valueAt pos two edge root scope need (liftCaptures (liftCaptures ctx))
      (Proper.var rfl) (Proper.var (i := 0) rfl) (Proper.var rfl) (fun selected => (none selected).elim)

/-- Once an explicit selected redex accounts for the exceptional supplied
    lambda, every other statically supplied lambda binds an unselected class.
    This includes the enclosing binders that an open operand captures. -/
theorem quietElsewhere (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i k) (root : Occ M (.app (.lam b) W))
    (need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)))
    (p : Occ M (.lam u)) (other : vertex (Literal M) (embedSite p .result) ≠ redexHead root)
    (live : 0 < pending p) : ¬ Selected M (vertex (Literal M) (embedSite p .binder)) := by
  have made : Producer (Literal M) (redexHead root) := ⟨_,⟨_,.fn root,rfl⟩,rfl⟩
  have eq := (deterministic _ made (.site (Q062PrincipalGraph.liftArrowAt (.fn root) .lam))
    (.site (Q062PrincipalGraph.liftArrowAt root .app))).1
  intro sel
  have same := Q077PendingSites.oneSuppliedSite pos two edge p (.fn root) live (Nat.zero_lt_succ _)
    sel (eq.symm ▸ need)
  exact other (congrArg (vertex (Literal M)) same)

open Q039LinearExpansion (Context redex)
open Q076Contraction (holeOcc slot atHole)

private abbrev keep (M : Term) (h : Vertex (Literal M)) :=
  fun v => Producer (Literal M) v ∧ v ≠ h
private abbrev Mark (M : Term) (h : Vertex (Literal M)) :=
  Q091OpenMarked.MarkedBy (Edge (Literal M)) (keep M h) (Selected M) (Selected M)
    (Q091OpenMarked.Rule (Edge (Literal M)) (keep M h) (Selected M))

/-- All chosen entries in the saved syntax context have a protected declaration. -/
private def Covered (M : Term) (ss : List (Site M)) (flags : List Bool) : Prop :=
  ∀ (i : Nat) s, ss[i]? = some s → Selected M (vertex (Literal M) s) → flags[i]? = some true

private theorem coverCons (old : Covered M ss flags)
    (atHead : Selected M (vertex (Literal M) s) → f = true) : Covered M (s :: ss) (f :: flags) := by
  intro i v loc chosen
  cases i with
  | zero => cases loc; simp [atHead chosen]
  | succ i => exact old i v loc chosen

private theorem fromEnv (covers : Covered M ss flags)
    (env : Q091OpenMarked.EnvBy (Q091OpenMarked.Rule (Edge (Literal M)) (keep M h) (Selected M)) (Selected M) flags d
      (ss.map (vertex (Literal M))) e) : Captures M ss d e := by
  intro i s loc
  obtain ⟨t,found,pt,_,guard⟩ := env i (vertex (Literal M) s) (by simp [loc])
  exact ⟨_,found,pt,fun sel => guard (covers i s loc sel) sel⟩

private theorem ordinary {m : Term} (bound : Q062PrincipalGraph.RawBounded 0 M) (p : Occ M m)
    (sc : RawScope M p ss) (flags : List Bool)
    (free : ∀ s, vertex (Literal M) (embedSite p s) ≠ h) :
    Mark M h flags (ss.map (vertex (Literal M))) (pending p) m
      (vertex (Literal M) (embedSite p .result)) := by
  induction m generalizing ss flags with
  | var => exact .var (lawsAt bound p sc)
  | app f u ihf ihu =>
    have laws := lawsAt bound p sc
    exact .app (.call laws.1) laws.2.1
      (ihf (.fn p) (.fn sc) flags (fun s => free (.fn s)))
      (ihu (.arg p) (.arg sc) flags (fun s => free (.arg s)))
  | lam b ih =>
    have laws := lawsAt bound p sc
    have made : keep M h (vertex (Literal M) (embedSite p .result)) := ⟨laws.1,free .result⟩
    cases pe : pending p with
    | zero =>
      apply Q091OpenMarked.MarkedBy.lamZero (prod := keep M h) false made laws.2.1
      simpa only [Mark,pending,pe,List.map_cons,embedSite,Nat.pred_zero,Nat.pred_succ] using ih (.body p) (.body sc) (false :: flags) (fun s => free (.body s))
    | succ k =>
      apply Q091OpenMarked.MarkedBy.lamSucc (prod := keep M h) made laws.2.1
      simpa only [Mark,pending,pe,List.map_cons,embedSite,Nat.pred_zero,Nat.pred_succ] using ih (.body p) (.body sc) (false :: flags) (fun s => free (.body s))

private theorem surround (C : Context) (p : Occ M (C.fill (redex b W)))
    (pos : Positive.HasType [] M ty) (sc : RawScope M p ss) (flags : List Bool)
    (covers : Covered M ss flags)
    (only : ∀ s, vertex (Literal M) (embedSite p s) = h → s = slot C (.fn .result))
    (hole : vertex (Literal M) (embedSite p (slot C (.fn .result))) = h)
    (quiet : ∀ {z} (q : Occ M (.lam z)), vertex (Literal M) (embedSite q .result) ≠ h →
      0 < pending q → ¬Selected M (vertex (Literal M) (embedSite q .binder)))
    (useHole : ∀ (q : Occ M (redex b W)) (scope : List (Site M)) (marks : List Bool),
      RawScope M q scope → Covered M scope marks → redexHead q = h →
      Mark M h marks (scope.map (vertex (Literal M))) (pending q) (redex b W)
        (vertex (Literal M) (embedSite q .result))) :
    Mark M h flags (ss.map (vertex (Literal M))) (pending p) (C.fill (redex b W))
      (vertex (Literal M) (embedSite p .result)) := by
  have bound := Q062PrincipalGraph.rawBoundedOfPositive pos
  induction C generalizing ss flags with
  | hole => exact useHole p ss flags sc covers hole
  | lam C ih =>
    have ls := lawsAt bound p sc
    have ne : vertex (Literal M) (embedSite p .result) ≠ h := by
      intro eq; have clash := only .result eq; cases clash
    have made : keep M h (vertex (Literal M) (embedSite p .result)) := ⟨ls.1,ne⟩
    have inside (s) (eq : vertex (Literal M) (embedSite (.body p) s) = h) :=
      Site.body.inj (only (.body s) eq)
    cases pe : pending p with
    | zero =>
      apply Q091OpenMarked.MarkedBy.lamZero (prod := keep M h) true made ls.2.1
      have sub := ih (.body p) (.body sc) (true :: flags) (coverCons covers (fun _ => rfl)) inside hole
      have pp : pending (.body p) = 0 := congrArg Nat.pred pe
      rw [pp] at sub
      exact sub
    | succ k =>
      apply Q091OpenMarked.MarkedBy.lamSucc (prod := keep M h) made ls.2.1
      have no := quiet p ne (show 0 < pending p from pe.symm ▸ Nat.zero_lt_succ k)
      have sub := ih (.body p) (.body sc) (false :: flags) (coverCons covers (fun h => (no h).elim)) inside hole
      have pp : pending (.body p) = k := congrArg Nat.pred pe
      rw [pp] at sub
      exact sub
  | left C u ih =>
    have ls := lawsAt bound p sc
    apply Q091OpenMarked.MarkedBy.app (.call ls.1) ls.2.1
    · exact ih (.fn p) (.fn sc) flags covers (fun s eq => Site.fn.inj (only (.fn s) eq)) hole
    · apply ordinary bound (.arg p) (.arg sc) flags
      intro s eq; have clash := only (.arg s) eq; cases clash
  | right f C ih =>
    have ls := lawsAt bound p sc
    apply Q091OpenMarked.MarkedBy.app (.call ls.1) ls.2.1
    · apply ordinary bound (.fn p) (.fn sc) flags
      intro s eq; have clash := only (.fn s) eq; cases clash
    · exact ih (.arg p) (.arg sc) flags covers (fun s eq => Site.arg.inj (only (.arg s) eq)) hole

/-- Every selected occurrence with this exceptional head has the same operand
    class. This lets the context traversal recover the original demand at its hole. -/
private theorem sameOperand (first : Occ M (.app (.lam b) W)) (second : Occ M (.app (.lam b) W))
    (eq : redexHead second = redexHead first) :
    vertex (Literal M) (embedSite (.arg second) .result) =
      vertex (Literal M) (embedSite (.arg first) .result) := by
  have made : Producer (Literal M) (redexHead first) := ⟨_,⟨_,.fn first,rfl⟩,rfl⟩
  have other : Edge (Literal M) (redexHead second)
      (vertex (Literal M) (embedSite (.arg second) .result)) (vertex (Literal M) (embedSite second .result)) :=
    .site (Q062PrincipalGraph.liftArrowAt second .app)
  rw [eq] at other
  exact (deterministic _ made other (.site (Q062PrincipalGraph.liftArrowAt first .app))).1

/-- Either a single finite package or a single delayed caller valid in each
    actual ambient environment at this occurrence. -/
def ShareableAt (p : Occ M (.app (.lam b) W)) (ss : List (Site M)) : Prop :=
  (∃ n, ∀ {d e}, Captures M ss d e → SystemF d e W (packageTy n)) ∨
  ∃ k t, Q078PackageInterface.PackageCaller t ∧
    Q080DelayedTyping.Route (Edge (Literal M))
      (fun v => Producer (Literal M) v ∧ v ≠ redexHead p) (Selected M) k
      (vertex (Literal M) (embedSite (.arg p) .result)) ∧
    ∀ {d e}, Captures M ss d e → SystemF d e W (prefixTy k t)

/-- One closed declaration that handles any pending use in the client's actual graph. -/
def RuleAt (q : Occ M (redex b W)) (ss : List (Site M)) : Prop :=
  ∃ t, Q091OpenMarked.Rule (Edge (Literal M)) (keep M (redexHead q)) (Selected M)
      (vertex (Literal M) (embedSite (.arg q) .result)) t ∧
    ∀ {d e}, Captures M ss d e → SystemF d e W t

/-- The actual types of selected captures can always be chosen to be bottom.
    Any supplied declaration reusable at all partial applications in the actual
    environment suffices for the whole original two-head term. -/
theorem originalOfRule (C : Context)
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    (need : Selected _ (Q076Contraction.operand C b W))
    (provide : let M := C.fill (redex b W)
      ∀ {i k}, Linked M i k → ∀ (q : Occ M (redex b W)) (ss : List (Site M)),
        redexHead q = redexHead (holeOcc (redex b W) C) → RawScope M q ss →
        Selected M (vertex (Literal M) (embedSite (.arg q) .result)) → RuleAt q ss) :
    ∃ t, Proper [] t ∧ SystemF [] [] (C.fill (redex b W)) t := by
  classical
  let R := redex b W
  let M := C.fill R
  let root := holeOcc R C
  let h := redexHead root
  let lab := vertex (Literal M)
  have bound := Q062PrincipalGraph.rawBoundedOfPositive pos
  have wanted : Selected M (lab (embedSite (.arg root) .result)) := by
    simpa only [lab,root,R,M,embedSite,atHole,Q076Contraction.operand] using need
  by_cases linked : ∃ i k, Linked M i k
  · obtain ⟨i,k,edge⟩ := linked
    have made : Producer (Literal M) h := ⟨_,⟨_,.fn root,rfl⟩,rfl⟩
    have same := (deterministic _ made (.site (Q062PrincipalGraph.liftArrowAt (.fn root) .lam))
      (.site (Q062PrincipalGraph.liftArrowAt root .app))).1
    have bad := Q075Origin.pendingConflict (.fn root) (Nat.zero_lt_succ _) (same.symm ▸ wanted)
    obtain ⟨low,rules⟩ := Q091CapturedClient.retainedSplit pos two bad
    have single (s : Site M) (eq : lab s = h) : s = slot C (.fn .result) :=
      (redexClass (p := root) eq).trans (atHole C _)
    have start : lab (slot C (.fn .result)) = h := congrArg lab (atHole C _).symm
    have ann := surround C (.here : Occ M M) pos (RawScope.root) []
      (by intro i s loc; simp at loc) single start (quietElsewhere pos two edge root wanted) (by
        intro q ss flags scope covers sameHead
        have reached : Selected M (lab (embedSite (.arg q) .result)) := by
          change Selected M (vertex (Literal M) (embedSite (.arg q) .result))
          rw [sameOperand root q sameHead]
          exact wanted
        have ls := lawsAt bound q scope
        have fn := ls.2.2.1
        have atQ := (deterministic _ fn.1 fn.2.1 ls.2.1).1
        have apart (s : Site b) : lab (embedSite (.body (.fn q)) s) ≠ h := by
          intro eq
          have clash := redexClass (p := q) (eq.trans sameHead.symm)
          have no := Q081InnerQuiet.embedInj q clash
          cases no
        have body := ordinary bound (.body (.fn q)) (.body (.fn scope)) (false :: flags) apart
        change Mark M h (false :: flags) (lab (embedSite (.fn q) .binder) :: ss.map lab)
          (pending q) b (lab (embedSite (.body (.fn q)) .result)) at body
        change lab (embedSite (.fn q) .binder) = lab (embedSite (.arg q) .result) at atQ
        have atOut := (deterministic _ fn.1 fn.2.1 ls.2.1).2
        change lab (embedSite (.body (.fn q)) .result) = lab (embedSite q .result) at atOut
        rw [atQ,atOut] at body
        obtain ⟨t,rule,value⟩ := provide edge q ss sameHead scope reached
        rw [sameHead] at rule
        exact Q091OpenMarked.MarkedBy.supply rule.proper rule (fun env => value (fromEnv covers env)) body)
    exact Q091OpenMarked.closedRules ann (fun keep => deterministic _ keep.1) rules
  · exact closedNoLinks bound (fun i j e => linked ⟨i,j,e⟩)

/-- The actual types of selected captures can always be chosen to be bottom.
    For any selected explicit operand, constructing its package or routed caller
    in these contexts suffices to type the whole original two-head term. -/
theorem originalOfInterface (C : Context)
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    (need : Selected _ (Q076Contraction.operand C b W))
    (provide : let M := C.fill (redex b W)
      ∀ {i k}, Linked M i k → ∀ (q : Occ M (redex b W)) (ss : List (Site M)),
        redexHead q = redexHead (holeOcc (redex b W) C) → RawScope M q ss →
        Selected M (vertex (Literal M) (embedSite (.arg q) .result)) → ShareableAt q ss) :
    ∃ t, Proper [] t ∧ SystemF [] [] (C.fill (redex b W)) t := by
  apply originalOfRule C pos two need
  intro M i k link q ss same sc used
  rcases provide link q ss same sc used with ⟨n,value⟩ | ⟨k,t,scheme,route,value⟩
  · exact ⟨_,Q091OpenMarked.ruleOfAllowed (Or.inl ⟨n,rfl⟩),fun env => value env⟩
  · exact ⟨_,Q091OpenMarked.ruleOfAllowed (Or.inr ⟨k,t,rfl,scheme,route⟩),fun env => value env⟩

/-- In any surrounding context, for every client body and arbitrary unreduced
    side computation, the selected open supplier yields a strict System F
    typing of the whole original two-head term. -/
theorem original (C : Context) (b U : Term) (j : Nat)
    (pos : Positive.HasType [] (C.fill (redex b (supplier j U))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b (supplier j U))))
    (need : Selected _ (Q076Contraction.operand C b (supplier j U))) :
    ∃ t, Proper [] t ∧ SystemF [] [] (C.fill (redex b (supplier j U))) t := by
  apply originalOfInterface C pos two need
  intro M i k edge q ss _ scope reached
  let lab := vertex (Literal M)
  classical
  by_cases selected : Selected M (lab (embedSite (.arg q) .binder))
  · have ls := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) q scope
    have kept : keep M (redexHead q) (lab (embedSite (.arg q) .result)) :=
      ⟨ls.2.2.2.1,(Q075RedexSites.missesRedex q (.site (Q062PrincipalGraph.liftArrowAt q .app))).1⟩
    have det : FunctionalOn (Edge (Literal M)) (keep M (redexHead q)) := fun v => deterministic _ v.1
    have first : Q078PackageInterface.FirstInput (Edge (Literal M)) (keep M (redexHead q)) (Selected M)
        (lab (embedSite (.arg q) .result)) :=
      Q078IdentityTyping.firstInputOfSelected kept ls.2.2.2.2.1 det (fun r _ => r.called selected)
    exact .inr ⟨0,_,Q078UnaryPackage.generalCaller (nodes M) 0,.last first,
      fun ctx => (interface pos two edge q scope reached ctx).1 selected⟩
  · exact .inl ⟨1,fun ctx => (interface pos two edge q scope reached ctx).2 selected⟩

end Problem5.Work.Q094CapturedContext
