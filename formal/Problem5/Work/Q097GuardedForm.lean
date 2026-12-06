import Problem5.Work.Q097GuardedMove
import Problem5.Work.Q085ClosedOriginal
import Problem5.Work.Q077PendingSites
import Problem5.Work.Q097PendingOmega

namespace Problem5.Work.Q097GuardedForm

open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context nodes nodesRen)
open Q062PrincipalGraph (Occ RawBounded embedSite)
open Q071Principal Q071ProducerEdges Q072CanonicalCut
open Q076Contraction (slot holeOcc atHole)
open Q075Origin (capacity pending)
open Q097PermutationSites (old moved)
open Q097PendingSupply (Move Moves)
open Q097GuardedMove (label)
open Q073Reduction (AtMostTwo)

private def Available (e : V → V → V → Prop) (p : V → Prop) : Nat → V → Prop
  | 0, _ => True
  | n+1, h => p h ∧ ∃ a b, e h a b ∧ Available e p n b

private theorem produces (laws : Laws e p k g m l) (det : FunctionalOn e p) :
    Available e p (capacity m) (l .result) := by
  induction m generalizing g with
  | var => trivial
  | lam b ih => exact ⟨laws.1,_,_,laws.2.1,ih laws.2.2⟩
  | app f u hf _ =>
    have path := hf laws.2.2.1
    cases eq : capacity f with
    | zero => simp [capacity,eq,Available]
    | succ n =>
      rw [eq] at path
      obtain ⟨made,a,b,edge,tail⟩ := path
      have out := (det made edge laws.2.1).2
      simpa only [capacity,eq,Nat.pred_succ,out] using tail

private theorem guardedResult (c : Context) (scope : RawBounded 0 (c.fill (old b u v)))
    (yes : 0 < capacity b) : Selected _ (label (m := old b u v) c .result) := by
  let p := Occ.fn (holeOcc (old b u v) c)
  obtain ⟨ss,sc⟩ := scopeAt p
  have avail := produces (Q076Contraction.lawsAt scope p sc) (deterministic _)
  change Available _ _ (capacity b) _ at avail
  cases eq : capacity b with
  | zero => omega
  | succ n =>
    rw [eq] at avail
    apply Q097GuardedMove.guardOfProducer
    simpa only [p,embedSite,atHole,label] using avail.1

/-- The test depends on the raw head alone: b can return a lambda to one more waiting operand. -/
inductive Step : Term → Term → Prop where
  | atHole (c : Context) (b u v : Term) : 0 < capacity b →
      Step (c.fill (old b u v)) (c.fill (moved b u v))

private theorem asMove (step : Step m n) : Move m n := by
  cases step with
  | atHole c b u v _ => exact Q097PendingSupply.inContext c (.root b u [v])

private def depthSum : Term → Nat
  | .var _ => 0
  | .lam b => depthSum b + nodes b
  | .app f u => depthSum f + depthSum u

private theorem renDepth (m : Term) (r) : depthSum (Q013.renameTerm r m) = depthSum m := by
  induction m generalizing r <;> simp [Q013.renameTerm,depthSum,nodesRen, *]

private theorem depthBound (m : Term) : depthSum m ≤ nodes m * nodes m := by
  induction m <;> simp only [depthSum,nodes,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] <;> omega

private theorem measureChange (step : Step m n) : nodes m = nodes n ∧ depthSum m < depthSum n := by
  cases step with
  | atHole c b u v _ =>
    induction c with
    | hole =>
      simp only [Context.fill,old,moved,depthSum,nodes,nodesRen,renDepth]
      omega
    | lam c ih => simp only [Context.fill,nodes,depthSum]; omega
    | left c w ih => simp only [Context.fill,nodes,depthSum]; omega
    | right w c ih => simp only [Context.fill,nodes,depthSum]; omega

private def room (m : Term) := nodes m * nodes m - depthSum m

private theorem less (step : Step m n) : room n < room m := by
  obtain ⟨sz,lt⟩ := measureChange step
  have cap := depthBound n
  simp only [room,sz]
  omega

/-- The context also recovers the exact site, even when the same subterm occurs more than once. -/
private theorem represent (p : Occ M m) (c : Context) (eq : m = c.fill b) (s : Site b) :
    ∃ C : Context, ∃ h : M = C.fill b, h ▸ embedSite p (eq.symm ▸ slot c s) = slot C s := by
  induction p generalizing c with
  | here => exact ⟨c,eq,by cases eq; rfl⟩
  | body p ih =>
    cases eq
    exact ih (.lam c) rfl
  | @fn f u p ih =>
    cases eq
    exact ih (.left c u) rfl
  | @arg f u p ih =>
    cases eq
    exact ih (.right f c) rfl

def Settled (m : Term) : Prop := ∀ n, ¬ Step m n

private theorem absent (done : Settled M) (p : Occ M (old b u v)) (live : 0 < capacity b) : False := by
  obtain ⟨c,h,_⟩ := represent p .hole rfl .result
  cases h
  exact done _ (.atHole c _ _ _ live)

private theorem calledLambda (done : Settled M) (p : Occ M (.app f u)) (avail : 0 < capacity f) :
    ∃ b, f = .lam b := by
  induction f generalizing u with
  | var => contradiction
  | lam b => exact ⟨b,rfl⟩
  | app f a hf _ =>
    simp only [capacity,Nat.pred_eq_sub_one] at avail
    obtain ⟨b,rfl⟩ := hf (.fn p) (by omega)
    exact (absent done p (by simpa [capacity] using avail)).elim

private theorem pendingForm (done : Settled M) (p : Occ M m) :
    0 < pending p → 0 < capacity m →
      (∃ b, m = .lam b) ∧ (pending p ≤ 1 ∨ capacity m ≤ 1) := by
  induction p with
  | here | arg => simp [pending]
  | body p ih =>
    intro live avail
    have prev : 1 < pending p := by simp only [pending,Nat.pred_eq_sub_one] at live; omega
    have bounds := (ih (by omega) (Nat.zero_lt_succ _)).2
    simp only [capacity] at bounds
    omega
  | @fn f u p ih =>
    intro _ cap
    refine ⟨calledLambda done p cap,?_⟩
    by_cases longer : 1 < capacity f
    · left
      have no : pending p = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro prev
        obtain ⟨⟨_,bad⟩,_⟩ := ih prev (by simp only [capacity,Nat.pred_eq_sub_one]; omega)
        cases bad
      simp [pending,no]
    · exact Or.inr (by omega)

/-- In a guarded normal form every lambda with a waiting operand is literally applied. -/
theorem immediate (done : Settled M) (p : Occ M (.lam b)) (live : 0 < pending p) :
    ∃ (u : Term) (q : Occ M (.app (.lam b) u)), p = .fn q := by
  cases p with
  | here | arg => contradiction
  | fn p => exact ⟨_,p,rfl⟩
  | body p =>
    have prev : 1 < pending p := by simp only [pending,Nat.pred_eq_sub_one] at live; omega
    have h := (pendingForm done p (by omega) (Nat.zero_lt_succ _)).2
    simp only [capacity] at h
    omega

/-- Starting from any closed positive term with at most two conflicting heads,
    reach a form with only immediate supplies while preserving both hypotheses. -/
theorem normalize (pos : Positive.HasType [] m t) (two : AtMostTwo m) :
    ∃ n, Moves m n ∧ Positive.HasType [] n t ∧ AtMostTwo n ∧ Settled n := by
  classical
  by_cases yes : ∃ n, Step m n
  · obtain ⟨n,step⟩ := yes
    have mv := asMove step
    have pn := Q097PendingSource.sourceForward (.next mv .refl) pos
    have tn : AtMostTwo n := by
      cases step with
      | atHole c b u v live =>
        have oldScope := Q062PrincipalGraph.rawBoundedOfPositive pos
        exact Q097GuardedMove.guardedTwo c oldScope (Q062PrincipalGraph.rawBoundedOfPositive pn)
          (guardedResult c oldScope live) two
    obtain ⟨k,rest,hp,ht,hn⟩ := normalize pn tn
    exact ⟨k,.next mv rest,hp,ht,hn⟩
  · exact ⟨m,.refl,pos,two,fun n step => yes ⟨n,step⟩⟩
termination_by room m
decreasing_by exact less step


private theorem selectedHole (done : Settled m) (pos : Positive.HasType [] m t) (two : AtMostTwo m)
    (no : ¬ ∃ z, Q043ConsumerSets.Proper [] z ∧ Q043ConsumerSets.SystemF [] [] m z) :
    ∃ C b W, ∃ _eq : m = C.fill (Q039LinearExpansion.redex b W),
      Selected _ (Q076Contraction.operand C b W) := by
  obtain ⟨_,⟨b,p,rfl,live,yes⟩,_⟩ := Q077PendingSites.uniqueSiteOfNoSystemF pos two no
  obtain ⟨W,q,rfl⟩ := immediate done p live
  have mark : Producer (Literal m) (Q075RedexSites.redexHead q) := ⟨_,⟨_,.fn q,rfl⟩,rfl⟩
  have eq := (deterministic _ mark (.site (Q062PrincipalGraph.liftArrowAt (.fn q) .lam))
    (.site (Q062PrincipalGraph.liftArrowAt q .app))).1
  have chosen : Selected m (vertex _ (embedSite q (.arg .result))) := eq ▸ yes
  obtain ⟨C,h,same⟩ := represent q .hole (b := Q039LinearExpansion.redex b W) rfl (.arg .result)
  refine ⟨C,b,W,h,?_⟩
  cases h
  change embedSite q (.arg .result) = slot C (.arg .result) at same
  simpa only [Q076Contraction.operand,←same] using chosen

/-- Every failure of #69 yields a closed witness at the original positive
    result type with an explicitly supplied, selected, open operand. Any Fω
    typing of the new witness would also type the original raw subject. -/
theorem explicitOfExclusion (pos : Positive.HasType [] m t) (two : AtMostTwo m)
    (excluded : ¬ Omega.Typable m) :
    ∃ C b W, let n := C.fill (Q039LinearExpansion.redex b W)
      Moves m n ∧ Positive.HasType [] n t ∧ AtMostTwo n ∧ Settled n ∧
      Selected _ (Q076Contraction.operand C b W) ∧ ¬ Q001Basis.InScope 0 W ∧ ¬ Omega.Typable n := by
  obtain ⟨n,steps,pn,tn,done⟩ := normalize pos two
  have no : ¬ Omega.Typable n := fun h => excluded (Q097PendingOmega.typableOriginal steps h)
  have ns : ¬ ∃ z, Q043ConsumerSets.Proper [] z ∧ Q043ConsumerSets.SystemF [] [] n z := by
    rintro ⟨z,_,hz⟩
    exact no ⟨[],[],z,by simp,Q043ConsumerSets.embed hz⟩
  obtain ⟨C,b,W,rfl,sel⟩ := selectedHole done pn tn ns
  exact ⟨C,b,W,steps,pn,tn,done,sel,Q085ClosedOriginal.mustCapture C pn tn sel no,no⟩

/-- For #69 it suffices to solve the explicit selected open-operand problem.
    The reverse implication holds for the same two-conflict fragment. -/
theorem twoHeadIffExplicit :
    (∀ {m t}, Positive.HasType [] m t → AtMostTwo m → Omega.Typable m) ↔
    (∀ (C : Context) (b W : Term) (t : Positive.Ty),
      let n := C.fill (Q039LinearExpansion.redex b W)
      Positive.HasType [] n t → AtMostTwo n → Settled n →
      Selected _ (Q076Contraction.operand C b W) → ¬ Q001Basis.InScope 0 W → Omega.Typable n) := by
  constructor
  · intro all C b W t
    dsimp only
    intro pos two _ _ _
    exact all pos two
  · intro explicit m t pos two
    apply Classical.byContradiction
    intro excluded
    obtain ⟨C,b,W,_,pn,tn,settled,sel,openW,no⟩ := explicitOfExclusion pos two excluded
    exact no (explicit C b W t pn tn settled sel openW)


/-- The same reduction preserves the stronger strict System F question. -/
theorem strictOfExplicit
    (explicit : ∀ (C : Context) (b W : Term) (t : Positive.Ty),
      let n := C.fill (Q039LinearExpansion.redex b W)
      Positive.HasType [] n t → AtMostTwo n → Settled n →
      Selected _ (Q076Contraction.operand C b W) → ¬ Q001Basis.InScope 0 W →
      ∃ z, Q043ConsumerSets.Proper [] z ∧ Q043ConsumerSets.SystemF [] [] n z)
    (pos : Positive.HasType [] m t) (two : AtMostTwo m) :
    ∃ z, Q043ConsumerSets.Proper [] z ∧ Q043ConsumerSets.SystemF [] [] m z := by
  obtain ⟨n,steps,pn,tn,done⟩ := normalize pos two
  suffices typed : ∃ z, Q043ConsumerSets.Proper [] z ∧ Q043ConsumerSets.SystemF [] [] n z by
    obtain ⟨z,proper,h⟩ := typed
    exact ⟨z,proper,Q097PendingSupply.strictOriginal steps h⟩
  apply Classical.byContradiction
  intro ns
  obtain ⟨C,b,W,rfl,sel⟩ := selectedHole done pn tn ns
  have openW : ¬ Q001Basis.InScope 0 W := fun cl => ns (Q085ClosedOriginal.original C cl pn tn sel)
  exact ns (explicit C b W t pn tn done sel openW)

end Problem5.Work.Q097GuardedForm
