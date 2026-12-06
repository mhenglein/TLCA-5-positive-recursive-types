import Problem5.Work.Q100ExternalSpine
import Problem5.Work.Q099ClientProtocol

namespace Problem5.Work.Q100SupplierProtocol

open Omega Q043ConsumerSets Q048OpenTails Q084SupplierSpine
open Q038SourceSemantics (Site)
open Q039LinearExpansion (nodes)
open Q062PrincipalGraph (Occ RawScope)
open Q071Principal
open Q075Origin (pending)
open Q076Contraction (follow)
open Q098FramePaths (lab Facts NoneAt)
open Q100ExternalTerminal (outsideBody liftLookup)
open Q100Heterogeneous (Env extend)
open Q099ClientProtocol (Protocol)

noncomputable section
open Classical

/-- Keep the actual selected positions in order. All ordinary frames after
    the last constraint share one package with a universally quantified tail. -/
def plan {V : Type} (D : Nat) (S : V → Prop) : List (Frame V) → Protocol
  | [] => .package 0
  | t :: ts =>
    if S t.input then .constrained D (plan D S ts)
    else if ∃ u ∈ ts, S u.input then .skip (plan D S ts) else .package (ts.length+1)

/-- A later selected frame gives precisely the evidence needed to skip an
    ordinary input during partial application. -/
theorem hasConstraint {V : Type} (D : Nat) {S : V → Prop} {fs : List (Frame V)}
    (marked : ∃ t ∈ fs, S t.input) : Q099ClientProtocol.HasConstraint (plan D S fs) := by
  induction fs with
  | nil => simp at marked
  | cons f fs ih =>
    by_cases head : S f.input
    · rw [plan,if_pos head]
      exact .here _ _
    · have tail : ∃ t ∈ fs, S t.input := by
        obtain ⟨t,inFs,sel⟩ := marked
        rcases List.mem_cons.mp inFs with rfl | yes
        · exact (head sel).elim
        · exact ⟨t,yes,sel⟩
      rw [plan,if_neg head,if_pos tail]
      exact .skip (ih tail)

private theorem noInput {root : Occ M W} (p : Occ W m) (k : Nat)
    (no : ¬ ∃ u ∈ frames k (lab root p), Selected M u.input) : NoneAt root p k := by
  intro i t loc yes
  exact no ⟨t,List.mem_of_getElem? loc,yes⟩

/-- One typing for every selected frame on the unreduced function/body path.
    Each constrained argument receives a fresh type variable of its own. -/
theorem value {M W : Term} {root : Occ M W} {ss : List (Site M)} (facts : Facts root) (p : Occ W m)
    (sc : RawScope M (follow root p) ss) (ctx : Env M ss d e) (waiting : k = pending (follow root p))
    (ext : binding m k = .outside i) (atY : e[i]? = some (packageTy 0)) :
    SystemF d e m (prefixTy k (plan (nodes M) (Selected M) (frames k (lab root p))).ty) := by
  induction m generalizing ss d e i k with
  | var j =>
    cases ext
    exact openPackage (n := 0) (.var atY (properPackage 0)) (properPrefix _ (Protocol.proper _))
  | app f u hf _ =>
    obtain ⟨a,pa,arg⟩ := Q100ExternalSpine.side facts p sc ctx
    exact Q100ExternalSpine.consume (hf (.fn p) (.fn sc) ctx (congrArg (·+1) waiting) ext atY) arg pa
  | lam b ih =>
    have body := outsideBody ext
    let ts := frames k.pred (lab root (.body p))
    let rest := plan (nodes M) (Selected M) ts
    have atB (t : Ty) : (t :: e.map (Ty.rename Nat.succ))[i+1]? = some (packageTy 0) := liftLookup atY
    cases k with
    | succ k =>
      have no := facts.quiet p (waiting ▸ Nat.zero_lt_succ _)
      have typed := ih (.body p) (.body sc)
        (extend (Q100Heterogeneous.lift ctx) (Proper.var (i := 0) rfl) (fun yes => (no yes).elim))
        (congrArg Nat.pred waiting) body (atB _)
      change SystemF d e (.lam b) (prefixTy (k+1) rest.ty)
      apply SystemF.gen
      apply SystemF.lam (Proper.var rfl)
      rw [prefixRen,Protocol.tyRenameClosed]
      exact typed
    | zero =>
      change SystemF d e (.lam b) (plan (nodes M) (Selected M) (_ :: ts)).ty
      by_cases here : Selected M (lab root p .binder)
      · rw [plan,if_pos here]
        have pp : Proper (.star :: d) (prefixTy (nodes M) (.var 0)) := properPrefix _ (.var rfl)
        have typed := ih (.body p) (.body sc)
          (extend (Q100Heterogeneous.lift ctx) pp (fun _ => .inr ⟨.var 0,.var rfl,rfl⟩))
          (congrArg Nat.pred waiting) body (atB _)
        apply SystemF.gen
        apply SystemF.lam pp
        rw [Protocol.tyRenameClosed]
        exact typed
      · rw [plan,if_neg here]
        by_cases more : ∃ t ∈ ts, Selected M t.input
        · rw [if_pos more]
          have typed := ih (.body p) (.body sc)
            (extend (Q100Heterogeneous.lift ctx) (Proper.var (i := 0) rfl) (fun yes => (here yes).elim))
            (congrArg Nat.pred waiting) body (atB _)
          apply SystemF.gen
          apply SystemF.lam (Proper.var rfl)
          change SystemF _ _ b (rest.ty.rename Nat.succ)
          rw [Protocol.tyRenameClosed]
          exact typed
        · rw [if_neg more]
          apply SystemF.gen
          have none : NoneAt root p 0 := by
            apply noInput
            rintro ⟨t,loc,chosen⟩
            rcases List.mem_cons.mp loc with rfl | mem
            · exact here chosen
            · exact more ⟨_,mem,chosen⟩
          have typed := Q100ExternalSpine.tail facts p sc (Q100Heterogeneous.lift ctx) waiting none
            ext (liftLookup atY) (Proper.var (i := 0) rfl)
          change SystemF _ _ (.lam b) (prefixTy (0+(ts.length+1)) (.var 0)) at typed
          rw [Nat.zero_add] at typed
          exact typed

/-- At the actual supplier root, C117's captured context supplies the external
    terminal variable and fixes the type of the whole operand. -/
theorem atRoot {M W : Term} {root : Occ M W} {ss : List (Site M)} (facts : Facts root)
    (sc : RawScope M root ss) (zero : pending root = 0)
    (sel : Selected M (lab root (.here : Occ W W) .result)) (ext : binding W 0 = .outside i)
    (cap : Q094CapturedContext.Captures M ss d e) :
    SystemF d e W (plan (nodes M) (Selected M) (frames 0 (lab root (.here : Occ W W)))).ty := by
  have ext' : binding W (pending (follow root (.here : Occ W W))) = .outside i := by simpa [follow,zero] using ext
  have lookup := Q100ExternalTerminal.outsideLookup facts (.here : Occ W W) sc sel ext' cap
  have ctx : Env M ss d e := by
    intro j s loc
    obtain ⟨t,atT,pt,cond⟩ := cap j s loc
    exact ⟨t,atT,pt,fun sel => .inl (cond sel)⟩
  exact value facts (.here : Occ W W) sc ctx zero.symm ext lookup

end
end Problem5.Work.Q100SupplierProtocol
