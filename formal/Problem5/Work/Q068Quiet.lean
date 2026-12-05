import Problem5.Work.Q075Origin
import Problem5.Work.Q071ProducerEdges
import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q068Quiet

open Problem5
open Omega
open Q038SourceSemantics (Site)
open Q042SingleConsumer (spine)
open Q043ConsumerSets
open Q062PrincipalGraph (Occ embedSite RawScope RawBounded liftArrowAt)
open Q071Principal (Vertex Literal vertex Producer Edge Selected)
open Q071ProducerEdges (Annotations FunctionalOn Through ConflictAt Link)
open Q075Origin (pending)

private inductive Tree where
  | neutral
  | arr (input output : Tree)

private inductive Arrow : Tree → Tree → Tree → Prop where
  | neutral (a) : Arrow .neutral a .neutral
  | arr (a b) : Arrow (.arr a b) a b

private def made : Tree → Prop
  | .neutral => False
  | .arr .. => True

private theorem determ : FunctionalOn Arrow made := by
  intro v a b x y _ first second
  cases first <;> cases second <;> simp_all [made]

private inductive Accepts : Tree → List Tree → Prop where
  | done : Accepts t []
  | more : Arrow t a b → Accepts b rest → Accepts t (a :: rest)

private theorem neutralAccepts (args : List Tree) : Accepts .neutral args := by
  induction args with
  | nil => exact .done
  | cons _ _ ih => exact .more (.neutral _) ih

private abbrev V (M : Term) := Vertex (Literal M)
private abbrev atSite (p : Occ M m) (s : Site m) := vertex (Literal M) (embedSite p s)

private inductive Calls (M : Term) : V M → List (V M × Tree) → Prop where
  | done : Calls M v []
  | more : Selected M v → Edge (Literal M) v a b → Calls M b rest →
      Calls M v ((a,t) :: rest)

private def contextOK (M : Term) (ss : List (Site M)) (ctx : List Tree) :=
  ∀ (i : Nat) (s : Site M), ss[i]? = some s →
    ∃ t : Tree, ctx[i]? = some t ∧
      (Selected M (vertex (Literal M) s) → t = .neutral)

private theorem extend (ok : contextOK M ss ctx)
    (localOK : Selected M (vertex (Literal M) s) → t = .neutral) :
    contextOK M (s::ss) (t::ctx) := by
  intro i a loc
  cases i with
  | zero => cases loc; exact ⟨_,rfl,localOK⟩
  | succ i => exact ok i a loc

private theorem buildTrees (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (p : Occ M (.lam b)), 0 < pending p →
      ¬ Selected M (atSite p .binder))
    (p : Occ M m) (scope : RawScope M p ss) (ok : contextOK M ss ctx)
    (args : List (V M × Tree)) (count : args.length = pending p)
    (calls : Calls M (atSite p .result) args) :
    ∃ t, Annotations Arrow made (fun _ => True) ctx m t ∧
      Accepts t (args.map Prod.snd) := by
  induction m generalizing ss ctx args with
  | var i =>
    obtain ⟨s,loc⟩ := Q062PrincipalGraph.rawScopeVarLookup bounded scope
    obtain ⟨t,atI,neutral⟩ := ok i s loc
    refine ⟨t,.var atI,?_⟩
    cases calls with
    | done => exact .done
    | more sel _ _ =>
      have same : atSite p .result = vertex (Literal M) s :=
        Quotient.sound (Q071Principal.Same.binder ⟨i,p,ss,scope,loc,rfl⟩)
      obtain rfl := neutral (same ▸ sel)
      exact neutralAccepts _
  | app f u ihf ihu =>
    obtain ⟨a,typedArg,_⟩ := ihu (.arg p) (.arg scope) ok [] rfl .done
    have hit := Edge.site (L := Literal M) (liftArrowAt p Q062PrincipalGraph.ArrowAt.app)
    have called : Selected M (atSite (.fn p) .result) := .call ⟨_,_,p,rfl⟩
    obtain ⟨t,typedFn,applyAll⟩ := ihf (.fn p) (.fn scope) ok
      ((atSite (.arg p) .result,a)::args) (by simp [pending,count])
      (.more called hit calls)
    cases applyAll with
    | more step tail => exact ⟨_,.app trivial step typedFn typedArg,tail⟩
  | lam b ih =>
    have hit := Edge.site (L := Literal M) (liftArrowAt p Q062PrincipalGraph.ArrowAt.lam)
    have prod : Producer (Literal M) (atSite p .result) :=
      ⟨_,⟨_,p,rfl⟩,rfl⟩
    cases calls with
    | done =>
      obtain ⟨t,body,_⟩ := ih (.body p) (.body scope)
        (extend ok (t := .neutral) (fun _ => rfl)) []
        (by simp [pending, ←count]) .done
      exact ⟨Tree.arr .neutral t,.lam trivial (.arr _ _) body,.done⟩
    | @more _ a v tail x _ head rest =>
      obtain ⟨sameA,sameB⟩ := Q071Principal.deterministic _ prod hit head
      have cold := quiet p (by rw [←count]; simp)
      obtain ⟨t,body,remaining⟩ := ih (.body p) (.body scope)
        (extend ok (t := x) (fun sel => (cold sel).elim)) tail
        (by simp [pending, ←count])
        (by
          change Calls M (vertex (Literal M) (embedSite p (.body .result))) tail
          rw [sameB]
          exact rest)
      exact ⟨Tree.arr x t,.lam trivial (.arr _ _) body,
        .more (.arr _ _) remaining⟩

private def treeTy : Tree → Ty
  | .neutral => spine 0
  | .arr a b => .arr (treeTy a) (treeTy b)

private theorem treeProper (d : List Kind) (t : Tree) : Proper d (treeTy t) := by
  induction t with
  | neutral => exact pureSpine 0
  | arr a b iha ihb => exact .arr iha ihb

private theorem treeTyping {d : List Kind} {g : List Tree} {m : Term} {v : Tree}
    (ann : Annotations Arrow made (fun _ => True) g m v) :
    SystemF d (g.map treeTy) m (treeTy v) := by
  induction ann with
  | var loc =>
      refine SystemF.var ?_ (treeProper d _)
      simp only [List.getElem?_map, Option.map_eq_some_iff]
      exact ⟨_, loc, rfl⟩
  | @lam v a b g m _ edge _ ih =>
      cases edge with
      | neutral => contradiction
      | arr a b => exact .lam (treeProper d a) ih
  | @app v a b g f u _ edge _ _ ihf ihu =>
      cases edge with
      | neutral a =>
          have fn : SystemF d (g.map treeTy) f
              (.arr (treeTy a) (treeTy .neutral)) := by
            simpa [treeTy, instantiate, Ty.subst] using
              (SystemF.inst ihf
                (treeProper d (.arr a .neutral)))
          exact .app fn ihu
      | arr a b => exact .app ihf ihu

/-- A finite-tree annotation from `rankedIfQuiet` directly yields an ordinary
    strict System F derivation. Neutral classes use `∀X.X`, which can be
    instantiated as any finite arrow input and returns the same neutral output.
    Supplied lambdas with live selected binders remain excluded by `quiet`. -/
theorem quietSystemF (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (p : Occ M (.lam b)), 0 < pending p →
      ¬ Selected M (atSite p .binder)) :
    ∃ t, Proper [] t ∧ SystemF [] [] M t := by
  obtain ⟨t,ann,_⟩ := buildTrees bounded quiet (.here : Occ M M) .root
    (ctx := []) (by intro i s h; simp at h) [] rfl .done
  exact ⟨treeTy t, treeProper [] t, by simpa using treeTyping ann⟩

end Problem5.Work.Q068Quiet
