import Problem5.Work.Q100ExternalTerminal

namespace Problem5.Work.Q100ExternalSpine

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

theorem consume (fn : SystemF d e m (prefixTy (n+1) r))
    (arg : SystemF d e u a) (pr : Proper d a) : SystemF d e (.app m u) (prefixTy n r) := by
  simpa [prefixTy,instantiate,Ty.subst,Q006Confluence.tySR,Q006Confluence.tyIdentity] using (fn.inst pr).app arg

theorem side {root : Occ M W} (facts : Facts root) (p : Occ W (.app f u))
    (sc : RawScope M (follow root p) ss) (ctx : Env M ss d e) :
    ∃ a, Proper d a ∧ SystemF d e u a := by
  obtain ⟨a,pa,typed,_⟩ := Q100Heterogeneous.synthesize facts (.arg p) (.arg sc) ctx [] rfl (by simp)
  exact ⟨a,pa,typed⟩

/-- Any suffix consisting of ordinary frames can return any proper type.
    The tail may mention variables bound in the actual kind context. -/
theorem tail {M W : Term} {root : Occ M W} {ss : List (Site M)} (facts : Facts root) (p : Occ W m)
    (sc : RawScope M (follow root p) ss) (ctx : Env M ss d e)
    (waiting : k = pending (follow root p)) (none : NoneAt root p k)
    (ext : binding m k = .outside i) (atY : e[i]? = some (packageTy 0)) (pr : Proper d r) :
    SystemF d e m (prefixTy (k+(frames k (lab root p)).length) r) := by
  induction m generalizing k ss i d e r with
  | var j =>
    cases ext
    exact openPackage (n := 0) (.var atY (properPackage 0)) (properPrefix _ pr)
  | app f u hf _ =>
    obtain ⟨a,pa,arg⟩ := side facts p sc ctx
    have fn := hf (.fn p) (.fn sc) ctx (congrArg (·+1) waiting) none ext atY pr
    apply consume (u := u) (a := a) _ arg pa
    change SystemF d e f (prefixTy (k+(frames (k+1) (lab root (.fn p))).length+1) r)
    simpa only [Nat.add_right_comm k 1] using fn
  | lam b ih =>
    have body := outsideBody ext
    have atB : (Ty.var 0 :: e.map (Ty.rename Nat.succ))[i+1]? = some (packageTy 0) := liftLookup atY
    have pr' : Proper (.star :: d) (r.rename Nat.succ) := properRen pr (fun _ h => h)
    cases k with
    | zero =>
      have no := none 0 _ rfl
      have next : NoneAt root (.body p) 0 := fun i t h => none (i+1) t h
      have t := ih (.body p) (.body sc)
        (extend (Q100Heterogeneous.lift ctx) (Proper.var (i := 0) rfl) (fun yes => (no yes).elim))
        (congrArg Nat.pred waiting) next body atB pr'
      apply SystemF.gen
      apply SystemF.lam (Proper.var rfl)
      change SystemF _ _ b ((prefixTy (0+(frames 0 (lab root (.body p))).length) r).rename Nat.succ)
      rw [prefixRen]
      exact t
    | succ k =>
      have no := facts.quiet p (waiting ▸ Nat.zero_lt_succ _)
      have t := ih (.body p) (.body sc)
        (extend (Q100Heterogeneous.lift ctx) (Proper.var (i := 0) rfl) (fun yes => (no yes).elim))
        (congrArg Nat.pred waiting) none body atB pr'
      rw [Nat.succ_add]
      apply SystemF.gen
      apply SystemF.lam (Proper.var rfl)
      change SystemF _ _ b ((prefixTy (k+(frames k (lab root (.body p))).length) r).rename Nat.succ)
      rw [prefixRen]
      exact t

end Problem5.Work.Q100ExternalSpine
