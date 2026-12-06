import Problem5.Work.Q094CapturedContext
import Problem5.Work.Q085MixedScheme

namespace Problem5.Work.Q098FramePaths

open Omega Q043ConsumerSets Q048OpenTails Q085MixedScheme Q084SupplierSpine
open Q038SourceSemantics (Site)
open Q039LinearExpansion (nodes)
open Q062PrincipalGraph (Occ RawScope RawBounded embedSite)
open Q071Principal Q071ProducerEdges
open Q075Origin (pending)
open Q076Contraction (follow lawsAt)
open Q081FiniteArguments (Env)

abbrev lab (root : Occ M W) (p : Occ W m) (s : Site m) := vertex (Literal M) (embedSite (follow root p) s)

/-- Static budget and the condition on syntactically supplied binders inside W. -/
structure Facts (root : Occ M W) : Prop where
  bound : RawBounded 0 M
  quiet : ∀ {b} (p : Occ W (.lam b)), 0 < pending (follow root p) →
    ¬ Selected M (lab root p .binder)

def NoneAt (root : Occ M W) (p : Occ W m) (k : Nat) :=
  ∀ (i : Nat) t, (frames k (lab root p))[i]? = some t → ¬ Selected M t.input

def SingleAt (root : Occ M W) (p : Occ W m) (k j : Nat) :=
  ∀ (i : Nat) t, (frames k (lab root p))[i]? = some t → (Selected M t.input ↔ i = j)

variable {M W : Term} {root : Occ M W}

private theorem sideType (facts : Facts root) (p : Occ W (.app f u)) (sc : RawScope M (follow root p) ss)
    (pr : Proper d r) (ctx : Env M ss d g (nodes M) r) : ∃ a, Proper d a ∧ SystemF d g u a := by
  have budget {m} (q : Occ M m) : pending q ≤ nodes M := by have := Q081InnerQuiet.pendingBudget q; omega
  obtain ⟨t,pt,h,_⟩ := Q081FiniteArguments.synthesizeIn facts.bound root facts.quiet budget pr
    (.arg p) (.arg sc) ctx [] rfl (by simp)
  exact ⟨t,pt,h⟩

private theorem sideBefore (facts : Facts root) (p : Occ W (.app f u)) (sc : RawScope M (follow root p) ss) :
    SideBefore (Selected M) (ss.map (vertex (Literal M))) u := by
  intro d g env
  apply sideType facts p sc (properPackage (d := d) 0)
  intro i s loc
  obtain ⟨t,hit,pt,cap⟩ := env i (vertex (Literal M) s) (by simp [loc])
  exact ⟨t,hit,pt,fun yes => Or.inl (cap yes)⟩

private theorem sideAfter (facts : Facts root) (p : Occ W (.app f u)) (sc : RawScope M (follow root p) ss) :
    SideAfter (nodes M) (Selected M) (ss.map (vertex (Literal M))) u := by
  intro r special d g env pr
  apply sideType facts p sc pr
  intro i s loc
  obtain ⟨t,hit,pt,atSpec,other⟩ := env i (vertex (Literal M) s) (by simp [loc])
  refine ⟨t,hit,pt,fun yes => ?_⟩
  by_cases eq : i = special
  · exact Or.inr (atSpec eq)
  · exact Or.inl (other eq yes)

/-- Once no selected unmatched input remains, the terminal may use any actual
    declaration allowed by the saved environment, including an external one. -/
theorem afterPath (facts : Facts root) (p : Occ W m) (sc : RawScope M (follow root p) ss)
    (selected : Selected M (lab root p .result)) (waiting : k = pending (follow root p))
    (quiet : NoneAt root p k) (fin : (finish k (lab root p)).2 = P) :
    AfterPath (Selected M) P (nodes M) (frames k (lab root p)).length k (ss.map (vertex (Literal M))) m
      (lab root p .result) := by
  induction m generalizing ss k with
  | var i =>
    have loc := lawsAt facts.bound (follow root p) sc
    have eq : k = P := fin
    rw [←eq]
    exact .var selected loc
  | app f u hf _ =>
    have lp := lawsAt facts.bound (follow root p) sc
    exact .app (sideAfter facts p sc) (.call lp.1)
      (hf (.fn p) (.fn sc) (.call lp.1) (congrArg (· + 1) waiting) quiet fin)
  | lam b ih =>
    have ls := lawsAt facts.bound (follow root p) sc
    have hit := Need.result selected ls.1 ls.2.1
    cases k with
    | zero =>
      have no := quiet 0 _ rfl
      have rest : NoneAt root (.body p) 0 := fun i t atI => quiet (i+1) t atI
      have child := ih (.body p) (.body sc) hit (congrArg Nat.pred waiting) rest fin
      exact .lamFrame (Nat.zero_lt_succ _) selected no hit child
    | succ k =>
      have no := facts.quiet p (waiting ▸ Nat.zero_lt_succ _)
      have child := ih (.body p) (.body sc) hit (congrArg Nat.pred waiting) quiet fin
      exact .lamMatched (Nat.zero_lt_succ _) selected no hit child

/-- Select the caller at the given position. The chosen frame's variable
    need not be the terminal variable of the raw function/body path. -/
theorem beforePath (facts : Facts root) (p : Occ W m) (sc : RawScope M (follow root p) ss)
    (selected : Selected M (lab root p .result)) (waiting : k = pending (follow root p))
    (atJ : (frames k (lab root p))[j]? = some fr) (unique : SingleAt root p k j)
    (fin : (finish k (lab root p)).2 = P)
    (rank : H = (frames k (lab root p)).length - 1 - j + (nodes M - P)) :
    BeforePath (Selected M) P (nodes M) H j k (ss.map (vertex (Literal M))) m (lab root p .result) := by
  induction m generalizing ss k j with
  | var i => simp [frames] at atJ
  | app f u hf _ =>
    have lp := lawsAt facts.bound (follow root p) sc
    exact .app (sideBefore facts p sc) (.call lp.1)
      (hf (.fn p) (.fn sc) (.call lp.1) (congrArg (· + 1) waiting) atJ unique fin rank)
  | lam b ih =>
    have ls := lawsAt facts.bound (follow root p) sc
    have hit := Need.result selected ls.1 ls.2.1
    cases k with
    | succ k =>
      have no := facts.quiet p (waiting ▸ Nat.zero_lt_succ _)
      exact .lamMatched (Nat.zero_lt_succ _) selected no hit
        (ih (.body p) (.body sc) hit (congrArg Nat.pred waiting) atJ unique fin rank)
    | zero =>
      cases j with
      | zero =>
        have rest : NoneAt root (.body p) 0 := by
          intro i t atI yes
          have n := (unique (i+1) t atI).mp yes
          omega
        have child := afterPath facts (.body p) (.body sc) hit (congrArg Nat.pred waiting) rest fin
        have out : H = (frames 0 (lab root (.body p))).length + (nodes M-P) := by
          change H = (frames 0 (fun s => lab root p (.body s))).length + (nodes M-P)
          simpa only [frames,List.length_cons,Nat.add_one_sub_one,Nat.sub_zero] using rank
        exact .special selected hit out child
      | succ j =>
        have no : ¬ Selected M (lab root p .binder) := fun yes =>
          Nat.noConfusion ((unique 0 _ rfl).mp yes)
        have rest : SingleAt root (.body p) 0 j := by
          intro i t atI
          exact (unique (i+1) t atI).trans Nat.succ_inj
        have newRank : H = (frames 0 (lab root (.body p))).length - 1 - j + (nodes M-P) := by
          simp only [frames,List.length_cons] at rank
          change H = (frames 0 (fun s => lab root p (.body s))).length - 1 - j + (nodes M-P)
          omega
        exact .lamFrame (Nat.zero_lt_succ _) selected no hit
          (ih (.body p) (.body sc) hit (congrArg Nat.pred waiting) atJ rest fin newRank)

end Problem5.Work.Q098FramePaths
