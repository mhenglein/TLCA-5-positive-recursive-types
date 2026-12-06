import Problem5.Work.Q081InnerQuiet
import Problem5.Work.Q078UnaryPackage

namespace Problem5.Work.Q081FiniteArguments
open Omega Q043ConsumerSets Q048OpenTails
open Q062PrincipalGraph (Occ RawBounded RawScope embedSite)
open Q071Principal (Selected Literal vertex)
open Q075Origin (pending)
open Q038SourceSemantics (Site)

/-- A head accepts one argument by an arrow, a bottom instance, or a finite prefix slot. -/
inductive ApplyTy (r : Ty) : Ty → Ty → Ty → Prop where
  | arr : ApplyTy r (.arr a b) a b
  | any : ApplyTy r (packageTy 0) a (packageTy 0)
  | pre : ApplyTy r (prefixTy (n+1) r) a (prefixTy n r)

/-- Each step stores the residual type after the next pending application. -/
inductive Accepts (r : Ty) : Ty → List Ty → Prop where
  | nil : Accepts r t []
  | more : ApplyTy r t a v → Accepts r v xs → Accepts r t (a::xs)

theorem applyStep (pr : Proper d r) (edge : ApplyTy r t a v) (pt : Proper d t)
    (pa : Proper d a) (hf : SystemF d g f t) (hu : SystemF d g u a) :
    Proper d v ∧ SystemF d g (.app f u) v := by
  cases edge with
  | arr => cases pt with | arr l h => exact ⟨h,hf.app hu⟩
  | any => exact ⟨properPackage 0,(openPackage (n := 0) hf (.arr pa (properPackage 0))).app hu⟩
  | pre => exact ⟨properPrefix _ pr,by
      simpa [prefixTy,instantiate,Ty.subst,Q006Confluence.tySR,Q006Confluence.tyIdentity] using
        (SystemF.inst hf pa).app hu⟩

theorem bottomAccepts (r : Ty) (xs : List Ty) : Accepts r (packageTy 0) xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .more .any ih

theorem prefixAccepts (r : Ty) (D : Nat) (xs : List Ty) (h : xs.length ≤ D) : Accepts r (prefixTy D r) xs := by
  induction xs generalizing D with
  | nil => exact .nil
  | cons _ xs ih =>
    cases D with
    | zero => simp at h
    | succ n => exact .more .pre (ih n (by simpa using h))

abbrev Env (M : Term) (ss : List (Site M)) (d : List Kind) (g : List Ty) (D : Nat) (r : Ty) :=
  ∀ (i : Nat) s, ss[i]? = some s → ∃a, g[i]? = some a ∧ Proper d a ∧
    (Selected M (vertex (Literal M) s) → a = packageTy 0 ∨ a = prefixTy D r)

private theorem extend (env : Env M ss d g D r) (pa : Proper d a)
    (cap : Selected M (vertex (Literal M) s) → a = packageTy 0 ∨ a = prefixTy D r) :
    Env M (s::ss) d (a::g) D r := by
  intro i w loc
  cases i with
  | zero => cases loc; exact ⟨_,rfl,pa,cap⟩
  | succ i => exact env i w loc

open Q076Contraction (follow)

/-- Synthesis only needs unselected supplied binders below the chosen occurrence.
    Free variables use their actual declarations in the whole closed graph. -/
theorem synthesizeIn (bound : RawBounded 0 M) (root : Occ M W)
    (quiet : ∀ {b} (q : Occ W (.lam b)), 0 < pending (follow root q) →
      ¬ Selected M (vertex (Literal M) (embedSite (follow root q) .binder)))
    (budget : ∀ {u} (q : Occ M u), pending q ≤ D)
    (pr : Proper d r) (p : Occ W m) (sc : RawScope M (follow root p) ss) (env : Env M ss d g D r)
    (xs : List Ty) (count : xs.length = pending (follow root p)) (good : ∀ a ∈ xs, Proper d a) :
    ∃ t, Proper d t ∧ SystemF d g m t ∧ Accepts r t xs := by
  induction m generalizing ss g xs with
  | var i =>
    obtain ⟨s,loc⟩ := Q062PrincipalGraph.rawScopeVarLookup bound sc
    obtain ⟨t,atI,pt,can⟩ := env i s loc
    refine ⟨t,pt,.var atI pt,?_⟩
    cases xs with
    | nil => exact .nil
    | cons a rest =>
      have selected := Q075Origin.pendingSelected (follow root p) (by rw [←count]; simp)
      have eq : vertex (Literal M) (embedSite (follow root p) .result) = vertex (Literal M) s :=
        Quotient.sound (Q071Principal.Same.binder ⟨i,follow root p,ss,sc,loc,rfl⟩)
      rcases can (eq ▸ selected) with h|h
      · exact h ▸ bottomAccepts _ _
      · exact h ▸ prefixAccepts _ _ _ (count ▸ budget (follow root p))
  | app f u ihf ihu =>
    obtain ⟨a,pa,ha,_⟩ := ihu (.arg p) (.arg sc) env [] rfl (by simp)
    obtain ⟨t,pt,hf,steps⟩ := ihf (.fn p) (.fn sc) env (a::xs) (by simp [follow,pending,count])
      (fun v hv => (List.mem_cons.mp hv).elim (fun eq => eq ▸ pa) (good v))
    cases steps with
    | more step tail =>
      obtain ⟨pv,hv⟩ := applyStep pr step pt pa hf ha
      exact ⟨_,pv,hv,tail⟩
  | lam b ih =>
    cases xs with
    | nil =>
      obtain ⟨a,pa,body,_⟩ := ih (.body p) (.body sc)
        (extend env (properPackage 0) (fun _ => Or.inl rfl)) [] (by simp [follow,pending,←count]) (by simp)
      exact ⟨_,.arr (properPackage 0) pa,.lam (properPackage 0) body,.nil⟩
    | cons a xs =>
      have pa := good a (by simp)
      have no := quiet p (by rw [←count];simp)
      obtain ⟨z,pz,body,tail⟩ := ih (.body p) (.body sc) (extend env pa (fun h => (no h).elim)) xs
        (by simp [follow,pending,←count]) (fun v mem => good _ (by simp [mem]))
      exact ⟨_,.arr pa pz,.lam pa body,.more .arr tail⟩

private theorem fromHere {m : Term} (p : Occ M m) : follow .here p = p := by
  induction p <;> simp [follow, *]

/-- Type an arbitrary subterm in a quiet closed graph. Each supplied binder may take
    its actual argument type, while selected variables can accept their whole pending stack. -/
theorem synthesize (bound : RawBounded 0 M)
    (quiet : ∀ {b} (q : Occ M (.lam b)), 0 < pending q → ¬ Selected M (vertex (Literal M) (embedSite q .binder)))
    (budget : ∀ {u} (q : Occ M u), pending q ≤ D)
    (pr : Proper d r) (p : Occ M m) (sc : RawScope M p ss) (env : Env M ss d g D r)
    (xs : List Ty) (count : xs.length = pending p) (good : ∀ a ∈ xs, Proper d a) :
    ∃ t, Proper d t ∧ SystemF d g m t ∧ Accepts r t xs := by
  have h := synthesizeIn bound (.here : Occ M M)
    (fun q => by simpa only [fromHere] using quiet q) budget pr p
    (by simpa only [fromHere] using sc) env xs (by simpa only [fromHere] using count) good
  exact h

end Problem5.Work.Q081FiniteArguments
