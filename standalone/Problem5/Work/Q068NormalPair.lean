import Problem5.Work.Q080NormalClients
import Problem5.Work.Q054KCompleteness
import Problem5.Work.Q068Quiet

namespace Problem5.Work.Q068NormalPair

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite)
open Q029NormalSpine (Normal)
open Q075Origin (pending)
open Q071Principal (vertex Literal Selected)
open Q043ConsumerSets (SystemF Proper)
open Q039LinearExpansion (redex)
open Q073Reduction (AtMostTwo)

/-- Test the binders at lambdas which actually receive a pending argument. -/
private def Permits (ok : V → Prop) : (m : Term) → (Site m → V) → Nat → Prop
  | .var _, _, _ => True
  | .lam b, l, n => (0 < n → ok (l .binder)) ∧ Permits ok b (fun s => l (.body s)) n.pred
  | .app f u, l, n => Permits ok f (fun s => l (.fn s)) (n+1) ∧ Permits ok u (fun s => l (.arg s)) 0

private theorem normalPermits (hn : Normal m) (l : Site m → V) (k : Nat)
    (head : 0 < k → ∀ b, m ≠ .lam b) : Permits ok m l k := by
  induction m generalizing k with
  | var => trivial
  | lam b ih =>
    have zero : k = 0 := by
      by_cases h : k = 0
      · exact h
      · exact (head (by omega) b rfl).elim
    subst k
    exact ⟨by simp,ih hn _ 0 (by simp)⟩
  | app f u ihf ihu => exact ⟨ihf hn.1 _ _ (fun _ => hn.2.2),ihu hn.2.1 _ 0 (by simp)⟩

private theorem permitAt (p : Occ M m) (yes : Permits ok M id 0) :
    Permits ok m (embedSite p) (pending p) := by
  induction p with
  | here => exact yes
  | body _ ih => exact ih.2
  | fn _ ih => exact ih.1
  | arg _ ih => exact ih.2

/-- A closed positive application of two beta-normal terms has a strict System F
    typing whenever the original literal graph has at most two conflicting heads. -/
theorem normalPair (nf : Normal f) (nu : Normal u) (pos : Positive.HasType [] (.app f u) ty)
    (two : AtMostTwo (.app f u)) : ∃ t, Proper [] t ∧ SystemF [] [] (.app f u) t := by
  have sourceScope := Q001Basis.scopeOfPositive pos
  obtain ⟨b,rfl⟩ := Q066NormalProjection.closedNormalLam f sourceScope.1 nf
  let M := redex b u
  let L := Literal M
  by_cases yes : Selected M (vertex L (.arg .result))
  · exact Q080NormalClients.closedNormalOriginal .hole nu sourceScope.2 pos two yes
  · have bound := Q062PrincipalGraph.rawBoundedOfPositive pos
    have laws := Q076Contraction.lawsAt bound .here .root
    have fn := laws.2.2.1
    have alias : vertex L (.fn .binder) = vertex L (.arg .result) := (Q071Principal.deterministic L fn.1 fn.2.1 laws.2.1).1
    let ok : Site M → Prop := fun s => ¬ Selected M (vertex L s)
    have allSites : Permits ok M id 0 := by
      refine ⟨⟨?_,normalPermits (m := b) nf _ 0 (by simp)⟩,normalPermits nu _ 0 (by simp)⟩
      intro _ selected
      apply yes
      rw [← alias]
      exact selected
    apply Q068Quiet.quietSystemF bound
    intro z p live
    exact (permitAt p allSites).1 live

/-- A normal-operator application separating the calculi requires at least three heads. -/
theorem needsThree (nf : Normal f) (nu : Normal u) (pos : Positive.HasType [] (.app f u) ty)
    (excluded : ¬ Omega.Typable (.app f u)) : ¬ AtMostTwo (.app f u) := by
  intro two
  obtain ⟨t,_,typed⟩ := normalPair nf nu pos two
  exact excluded ⟨[],[],t,by simp,Q043ConsumerSets.embed typed⟩

private theorem structural (h : Q027NormalTest.Normal m) : Normal m := by
  induction m with
  | var => trivial
  | lam b ih => exact ih (fun _ step => h _ (.lam step))
  | app f u ihf ihu =>
    exact ⟨ihf (fun _ step => h _ (.left step)),ihu (fun _ step => h _ (.right step)),
      fun b eq => by subst f; exact h _ .root⟩

/-- The published separation target is equivalent to a three-or-more-head K
    witness with normal operator, in the canonical representation from C062. -/
theorem separationIffNormalKThree : Target.Separation ↔
    ∃ (h : Term) (a : Positive.Ty), Normal h ∧ Positive.HasType [] (.app h Term.kestrel) a ∧
      ¬ AtMostTwo (.app h Term.kestrel) ∧ ¬ Omega.Typable (.app h Term.kestrel) := by
  constructor
  · intro sep
    obtain ⟨lib,a,h,j,_,_,normal,_,_,_,pos,excluded⟩ := Q054KCompleteness.complete.mp sep
    exact ⟨_,a,structural normal,pos,needsThree (structural normal) (by trivial) pos excluded,excluded⟩
  · rintro ⟨h,a,_,pos,_,excluded⟩
    exact ⟨_,⟨[],a,by simp,pos⟩,excluded⟩

end Problem5.Work.Q068NormalPair
