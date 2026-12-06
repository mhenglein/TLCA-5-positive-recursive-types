import Problem5.Work.Q098FramePaths

namespace Problem5.Work.Q100Heterogeneous

open Omega Q043ConsumerSets Q048OpenTails
open Q038SourceSemantics (Site)
open Q039LinearExpansion (nodes)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal
open Q075Origin (pending)
open Q076Contraction (follow)
open Q081FiniteArguments (Accepts)
open Q098FramePaths (Facts)

/-- Every selected entry carries bottom or its own finite prefix and proper
    residual type. Different entries can use unrelated residuals. -/
def Env (M : Term) (ss : List (Site M)) (d : List Kind) (e : List Ty) : Prop :=
  ∀ (i : Nat) (s : Site M), ss[i]? = some s → ∃ t, e[i]? = some t ∧ Proper d t ∧
    (Selected M (vertex (Literal M) s) →
      t = packageTy 0 ∨ ∃ r, Proper d r ∧ t = prefixTy (nodes M) r)

theorem extend (ctx : Env M ss d e) (pt : Proper d t)
    (cap : Selected M (vertex (Literal M) s) →
      t = packageTy 0 ∨ ∃ r, Proper d r ∧ t = prefixTy (nodes M) r) : Env M (s :: ss) d (t :: e) := by
  intro i v loc
  cases i with
  | zero => cases loc; exact ⟨t,rfl,pt,cap⟩
  | succ i => exact ctx i v loc

theorem lift (ctx : Env M ss d e) : Env M ss (.star :: d) (e.map (Ty.rename Nat.succ)) := by
  intro i s loc
  obtain ⟨t,hit,pt,cap⟩ := ctx i s loc
  refine ⟨_,by simp [hit],properRen pt (r := Nat.succ) (fun _ h => h),?_⟩
  intro yes
  rcases cap yes with rfl|⟨r,pr,rfl⟩
  · exact Or.inl (Q062OneConflict.packageRen 0)
  · exact Or.inr ⟨_,properRen pr (r := Nat.succ) (fun _ h => h),prefixRen _ _ _⟩

/-- The result carries whichever residual witnesses its function's pending
    stack. Its argument may be typed with a different witness. -/
theorem synthesize {M W : Term} {root : Occ M W} {ss : List (Site M)} (facts : Facts root)
    (p : Occ W m) (sc : RawScope M (follow root p) ss) (ctx : Env M ss d e)
    (xs : List Ty) (count : xs.length = pending (follow root p)) (good : ∀ a ∈ xs, Proper d a) :
    ∃ t, Proper d t ∧ SystemF d e m t ∧ ∃ r, Proper d r ∧ Accepts r t xs := by
  induction m generalizing ss e xs with
  | var i =>
    obtain ⟨s,atS⟩ := Q062PrincipalGraph.rawScopeVarLookup facts.bound sc
    obtain ⟨t,atT,pt,cap⟩ := ctx i s atS
    refine ⟨t,pt,.var atT pt,?_⟩
    cases xs with
    | nil => exact ⟨_,properPackage 0,.nil⟩
    | cons a xs =>
      have sel := Q075Origin.pendingSelected (follow root p) (by rw [←count]; simp)
      have eq : vertex (Literal M) (embedSite (follow root p) .result) = vertex (Literal M) s :=
        Quotient.sound (Same.binder ⟨i,follow root p,ss,sc,atS,rfl⟩)
      rcases cap (eq ▸ sel) with rfl|⟨r,pr,rfl⟩
      · exact ⟨_,properPackage 0,Q081FiniteArguments.bottomAccepts _ _⟩
      · refine ⟨r,pr,Q081FiniteArguments.prefixAccepts _ _ _ ?_⟩
        have := Q081InnerQuiet.pendingBudget (follow root p)
        omega
  | app f u hf hu =>
    obtain ⟨a,pa,arg,_⟩ := hu (.arg p) (.arg sc) ctx [] rfl (by simp)
    obtain ⟨t,pt,fn,r,pr,ok⟩ := hf (.fn p) (.fn sc) ctx (a :: xs)
      (by simp [follow,pending,count]) (fun z hz => (List.mem_cons.mp hz).elim (fun eq => eq ▸ pa) (good z))
    cases ok with
    | more step tail =>
      obtain ⟨pv,applied⟩ := Q081FiniteArguments.applyStep pr step pt pa fn arg
      exact ⟨_,pv,applied,r,pr,tail⟩
  | lam b ih =>
    cases xs with
    | nil =>
      obtain ⟨t,pt,h,_⟩ := ih (.body p) (.body sc) (extend ctx (properPackage 0) (fun _ => Or.inl rfl))
        [] (by simp [follow,pending,←count]) (by simp)
      exact ⟨_,.arr (properPackage 0) pt,.lam (properPackage 0) h,_,properPackage 0,.nil⟩
    | cons a xs =>
      have pa := good a (.head _)
      have no := facts.quiet p (by rw [←count]; simp)
      obtain ⟨t,pt,h,r,pr,tail⟩ := ih (.body p) (.body sc) (extend ctx pa (fun yes => (no yes).elim))
        xs (by simp [follow,pending,←count]) (fun z hz => good z (.tail _ hz))
      exact ⟨_,.arr pa pt,.lam pa h,r,pr,.more .arr tail⟩

end Problem5.Work.Q100Heterogeneous
