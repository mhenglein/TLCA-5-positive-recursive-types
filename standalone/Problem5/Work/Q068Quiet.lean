import Problem5.Work.Q075OriginTrees

namespace Problem5.Work.Q068Quiet

open Omega Q043ConsumerSets
open Q042SingleConsumer (spine)
open Q062PrincipalGraph (Occ embedSite RawBounded)
open Q071Principal (Literal vertex Selected)
open Q071ProducerEdges (Annotations)
open Q075Origin (pending)
open Q075OriginTrees (Tree Arrow made quietAnnotation)

private def treeTy : Tree → Ty
  | .neutral => spine 0
  | .arr a b => .arr (treeTy a) (treeTy b)

private theorem treeProper (d : List Kind) (t : Tree) : Proper d (treeTy t) := by
  induction t with
  | neutral => exact pureSpine 0
  | arr a b iha ihb => exact .arr iha ihb

private theorem treeTyping {d : List Kind} {g : List Tree} {m : Term} {v : Tree}
    (ann : Annotations Arrow made (fun _ => True) g m v) (tail : List Ty) :
    SystemF d (g.map treeTy ++ tail) m (treeTy v) := by
  induction ann with
  | var loc =>
      refine SystemF.var ?_ (treeProper d _)
      obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp loc
      rw [List.getElem?_append_left (by simpa using bound)]
      simp only [List.getElem?_map, Option.map_eq_some_iff]
      exact ⟨_, loc, rfl⟩
  | @lam v a b g m _ edge _ ih =>
      cases edge with
      | neutral => contradiction
      | arr a b => exact .lam (treeProper d a) ih
  | @app v a b g f u _ edge _ _ ihf ihu =>
      cases edge with
      | neutral a =>
          have fn : SystemF d (g.map treeTy ++ tail) f
              (.arr (treeTy a) (treeTy .neutral)) := by
            simpa [treeTy, instantiate, Ty.subst] using
              (SystemF.inst ihf
                (treeProper d (.arr a .neutral)))
          exact .app fn ihu
      | arr a b => exact .app ihf ihu

/-- The same finite-tree type works in every ambient kind and term context. -/
theorem quietUniform (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (p : Occ M (.lam b)), 0 < pending p →
      ¬ Selected M (vertex (Literal M) (embedSite p .binder))) :
    ∃ t, (∀ d, Proper d t) ∧ ∀ {d g}, SystemF d g M t := by
  obtain ⟨v,ann⟩ := quietAnnotation bounded quiet
  exact ⟨treeTy v, fun d => treeProper d v, fun {d g} => by simpa using treeTyping (d := d) ann g⟩

/-- A finite-tree annotation from `rankedIfQuiet` directly yields an ordinary
    strict System F derivation. Neutral classes use `∀X.X`, which can be
    instantiated as any finite arrow input and returns the same neutral output.
    Supplied lambdas with live selected binders remain excluded by `quiet`. -/
theorem quietSystemF (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (p : Occ M (.lam b)), 0 < pending p →
      ¬ Selected M (vertex (Literal M) (embedSite p .binder))) :
    ∃ t, Proper [] t ∧ SystemF [] [] M t := by
  obtain ⟨t,proper,typed⟩ := quietUniform bounded quiet
  exact ⟨t,proper [],typed⟩

end Problem5.Work.Q068Quiet
