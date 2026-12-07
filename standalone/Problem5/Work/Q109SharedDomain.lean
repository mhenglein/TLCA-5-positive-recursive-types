import Problem5.Work.Q024OrderedInstances
import Problem5.Work.Q015Reduction
import Problem5.Omega
import Problem5.Work.Q001Basis
import Problem5.Work.Q006Confluence
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q109SharedDomain
open Omega
open Q015Reduction (LambdaView Good)
open Q024OrderedInstances (Elim Ordered)
open Q006Confluence (allNotArr arrNotAll allBinderKind arrInjective tyIdentity tySS)
abbrev WellSub (d e : List Kind) (σ : Nat → Ty) :=
  ∀ i k, d[i]? = some k → HasKind e (σ i) k
/-- The final arrow of this telescope comes from one fixed generic parameter A.
Only its specialization and the unused output may vary. -/
inductive Core (d : List Kind) (a : Ty) : List Kind → Ty → Prop where
  | arrow : WellSub d e σ → Conv (a.subst σ) u → Core d a e (.arr u v)
  | all : Core d a (k::e) b → Core d a e (.all k b)
def Origin (d : List Kind) (a : Ty) (e : List Kind) (t : Ty) :=
  ∃ u, Conv t u ∧ Core d a e u
private theorem coreSub (h : Core d a e t) (hs : WellSub e e' τ) :
    Core d a e' (t.subst τ) := by
  induction h generalizing e' τ with
  | @arrow e σ u v hσ eq =>
    apply Core.arrow (σ := fun i => (σ i).subst τ)
    · intro i k hi
      exact Q001Basis.kindSub (hσ i k hi) hs
    · simpa only [tySS] using Q001Basis.convSub eq τ
  | all _ ih =>
    apply Core.all
    apply ih
    intro i k hi
    cases i with
    | zero => exact .var hi
    | succ i => exact Q001Basis.kindRen (hs i k hi) (fun _ _ e => e)
private theorem originSub (h : Origin d a e t) (hs : WellSub e e' τ) :
    Origin d a e' (t.subst τ) := by
  obtain ⟨u,eq,shape⟩ := h
  exact ⟨_,Q001Basis.convSub eq τ,coreSub shape hs⟩
private theorem originConv (h : Origin d a e s) (cv : Conv s t) : Origin d a e t := by
  obtain ⟨u,eq,shape⟩ := h
  exact ⟨u,cv.sym.trans eq,shape⟩
private theorem originInst (h : Origin d a e (.all k t)) (ks : HasKind e s k) :
    Origin d a e (instantiate t s) := by
  obtain ⟨u,eq,shape⟩ := h
  cases shape with
  | arrow => exact (allNotArr eq).elim
  | all inner =>
    obtain ⟨same,bodyEq⟩ := allBinderKind eq
    cases same
    let τ : Nat → Ty := fun | 0 => s | i+1 => .var i
    have keep : WellSub (k::e) e τ := by
      intro i j hi
      cases i with
      | zero => cases Option.some.inj hi; exact ks
      | succ i => exact .var hi
    exact ⟨_,Q001Basis.convSub bodyEq τ,coreSub inner keep⟩
private theorem originElim (h : Elim e s t) (start : Origin d a e s) : Origin d a e t := by
  induction h with
  | base => exact start
  | conv _ eq _ ih => exact originConv ih eq
  | inst _ k ih => exact originInst ih k
private theorem fromView (h : LambdaView e ctx m t) (good : Good e ctx) :
    ∃ d a g b, HasKind d a .star ∧ Good d (a::g) ∧ HasType d (a::g) m b ∧ Origin d a e t := by
  induction h with
  | @arrow d a g m b ka hb =>
    refine ⟨d,a,g,b,ka,Q015Reduction.goodConsFull ka good,hb,_,.refl,?_⟩
    apply Core.arrow (σ := Ty.var) (fun _ _ hi => .var hi)
    rw [tyIdentity]
    exact .refl
  | @all k e m t ctx _ ih =>
    obtain ⟨d,a,g,b,ka,ga,hb,u,eq,inner⟩ := ih (Q015Reduction.genGoodFull good k)
    exact ⟨d,a,g,b,ka,ga,hb,_,.all eq,.all inner⟩
/-- Expose one generic parameter for a given derivation of the shared lambda. -/
theorem generic (h : HasType e ctx (.lam m) t) (good : Good e ctx) :
    ∃ d a g b, HasKind d a .star ∧ Good d (a::g) ∧ HasType d (a::g) m b ∧ Origin d a e t := by
  obtain ⟨v,eq,view⟩ := Q015Reduction.lambdaView h
  obtain ⟨d,a,g,b,ka,ga,hb,origin⟩ := fromView view good
  exact ⟨d,a,g,b,ka,ga,hb,originConv origin eq.sym⟩
private theorem orderedArrow (h : Ordered e v t) (ht : t = .arr u z) : Elim e v (.arr u z) := by
  cases h with
  | elim h => cases ht; exact h
  | gen _ eq _ => cases ht; exact (allNotArr eq).elim
/-- Every arrow seen at any use of that shared declaration has an input which
is a well-kinded substitution of the same generic parameter. -/
theorem domainAt (origin : Origin d a e t) (hs : WellSub e e' τ)
    (path : Elim e' (t.subst τ) v) (useAt : Ordered e' v (.arr u z)) :
    ∃ σ, WellSub d e' σ ∧ Conv u (a.subst σ) := by
  obtain ⟨_,eq,shape⟩ := originElim (orderedArrow useAt rfl)
    (originElim path (originSub origin hs))
  cases shape with
  | arrow keep eq' => exact ⟨_,keep,(arrInjective eq).1.trans eq'.sym⟩
  | all => exact (arrNotAll eq).elim
end Problem5.Work.Q109SharedDomain
