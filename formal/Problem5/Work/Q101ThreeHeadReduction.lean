import Problem5.Work.Q097PendingSupply
import Problem5.Work.Q091OpenMarked

namespace Problem5.Work.Q101ThreeHeadReduction

open Omega Q043ConsumerSets
open Q013 (Beta substTerm renameTerm)
open Q001Basis (Steps)

def Good (d : List Kind) (g : List Ty) := ∀ (i : Nat) t, g[i]? = some t → Proper d t

private theorem substitute (h : SystemF d old m t)
    (decl : ∀ (i : Nat) a, old[i]? = some a → SystemF d g (s i) a) :
    SystemF d g (substTerm s m) t := by
  induction h generalizing g s with
  | var hit _ => exact decl _ _ hit
  | lam pa _ ih =>
    apply SystemF.lam pa
    apply ih
    intro i a loc
    cases i with
    | zero => cases loc; exact .var rfl pa
    | succ i => exact Q091OpenMarked.envTermRen (decl i a loc) (fun _ _ loc => loc)
  | app _ _ hf hu => exact .app (hf decl) (hu decl)
  | gen _ ih =>
    apply SystemF.gen
    apply ih
    intro i a loc
    obtain ⟨b,old,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ loc)
    exact Q062SpineReplay.liftGen (decl i b old)
  | inst _ pa ih => exact .inst (ih decl) pa

/-- Strict Curry System F preserves the actual context and result type
    under each full beta step, including under lambda and type generalization. -/
theorem step (h : SystemF d g m t) (good : Good d g) (red : Beta m n) : SystemF d g n t := by
  induction h generalizing n with
  | var => cases red
  | lam pa _ ih =>
    cases red with
    | lam rb =>
      apply SystemF.lam pa
      apply ih _ rb
      intro i a hit
      cases i with
      | zero => cases hit; exact pa
      | succ i => exact good i a hit
  | app fn arg hf hu =>
    cases red with
    | root =>
      apply substitute (Q097PendingSupply.strictLambdaBody fn)
      intro i a hit
      cases i with
      | zero => cases hit; exact arg
      | succ i => exact .var hit (good i a hit)
    | left rb => exact .app (hf good rb) arg
    | right rb => exact .app fn (hu good rb)
  | gen _ ih =>
    apply SystemF.gen
    apply ih _ red
    intro i a loc
    obtain ⟨b,old,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ loc)
    exact properRen (good i b old) (fun _ k => k)
  | inst _ pa ih => exact .inst (ih good red) pa

theorem steps (path : Steps m n) (typed : SystemF d g m t) (good : Good d g) : SystemF d g n t := by
  induction path with
  | refl => exact typed
  | next red _ ih => exact ih (step typed good red)

/-- A strict F exclusion at a published closed endpoint transfers to every
    beta-ancestor, without a bound on reduction length or conflict count. -/
theorem excludedAncestor (path : Steps m n) (excluded : ¬ ∃ t, Proper [] t ∧ SystemF [] [] n t) :
    ¬ ∃ t, Proper [] t ∧ SystemF [] [] m t := by
  rintro ⟨t,pt,h⟩
  exact excluded ⟨t,pt,steps path h (by intro i a loc; simp at loc)⟩

end Problem5.Work.Q101ThreeHeadReduction
