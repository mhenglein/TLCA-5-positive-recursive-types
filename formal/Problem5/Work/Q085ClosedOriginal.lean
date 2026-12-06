import Problem5.Work.Q085MixedRoute
import Problem5.Work.Q085Extract
import Problem5.Work.Q085SideArguments

namespace Problem5.Work.Q085ClosedOriginal

open Omega Q043ConsumerSets Q048OpenTails
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex nodes)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal (Selected Linked Literal vertex)
open Q072CanonicalCut (Laws)
open Q075Origin (pending)
open Q076Contraction (operand atHole holeOcc)
open Q084SupplierSpine (frames finish binding labels)
open Q085Extract

private theorem spineSelected {V : Type} {e : V → V → V → Prop} {p u S : V → Prop}
    {W : Term} {l : Site W → V} {env : List V} (laws : Laws e p u env W l) (root : S (l .result))
    (called : ∀ v, u v → S v) (body : ∀ h a b, S h → p h → e h a b → S b) : SelectedAt S l := by
  intro m occ sp
  induction sp with
  | here => exact root
  | @fn f u q _ _ =>
    obtain ⟨ss,sc⟩ := Q072CanonicalCut.scopeAt q
    have here := Q072CanonicalCut.occurrenceLaws laws sc
    exact called _ here.1
  | @body b q _ ih =>
    obtain ⟨ss,sc⟩ := Q072CanonicalCut.scopeAt q
    have here := Q072CanonicalCut.occurrenceLaws laws sc
    exact body _ _ _ ih here.1 here.2.1

private theorem finishBudget {V : Type} (m : Term) (k : Nat) (l : Site m → V) :
    (finish k l).2 ≤ k + nodes m := by
  induction m generalizing k with
  | var => simp [finish,nodes]
  | app f u ih _ =>
    have h := ih (k+1) (fun s => l (.fn s))
    simp only [finish,nodes]; omega
  | lam m ih =>
    have h := ih k.pred (fun s => l (.body s))
    have le := Nat.pred_le k
    simp only [finish,nodes]; omega

/-- A selected closed operand of an actual redex can always be shared by its
    original closed positive two-head client. The operand may have head redexes
    and open side arguments depending on any of its enclosing binders. -/
theorem original (C : Context) (closed : Q001Basis.InScope 0 W)
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    (needed : Selected _ (operand C b W)) :
    ∃ out, Proper [] out ∧ SystemF [] [] (C.fill (redex b W)) out := by
  apply Q085MixedRoute.originalOfScheme C closed pos two needed
  rintro ⟨v,w,edge⟩ j bind
  let M := C.fill (redex b W)
  let root := holeOcc (redex b W) C
  let S := Selected M
  let lab := labels C b W
  let D := nodes W
  let P := (finish 0 lab).2
  let F := (frames 0 lab).length
  let H := F - 1 - j + (D-P)
  have bounded := Q081HeadNormal.asBounded closed
  have need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)) := by
    simpa only [root,embedSite,atHole] using needed
  have outer (s : Site W) : vertex (Literal M) (embedSite (.arg root) s) = lab s := by
    simp only [root,embedSite,atHole,lab,labels,M]
  obtain ⟨g,laws⟩ := Q080DelayedOriginal.supplierLaws C pos
  have along : SelectedAt S lab := spineSelected laws needed
    (fun _ => Q071ProducerEdges.Need.call)
    (fun _ _ _ h p e => Q071ProducerEdges.Need.result h p.1 e)
  have quiet : PendingQuietAt S lab := by
    intro z p ss _ _ live used
    have q := Q081InnerQuiet.innerQuiet pos two edge root need p
      (Nat.lt_of_lt_of_le live (Q081InnerQuiet.pendingLe (.arg root) p))
    apply q
    change Selected M (vertex (Literal M) (embedSite (Q076Contraction.follow (.arg root) p) .binder))
    rw [Q076Contraction.atFollow,outer]; exact used
  have varAt : VarAt lab := by
    intro i p ss _ sc
    exact Q085SideArguments.lookup laws bounded p sc
  have before : SideBeforeAt S lab := by
    intro f u p ss _ sc d e env
    apply Q085SideArguments.side pos two edge root need bounded p sc (properPackage (d := d) 0) (Nat.le_refl D)
    intro k v loc
    rw [show (fun s => vertex (Literal M) (embedSite (.arg root) s)) = lab from funext outer] at loc
    obtain ⟨t,hit,pt,cap⟩ := env k v loc
    exact ⟨t,hit,pt,fun yes => Or.inl (cap yes)⟩
  have after : SideAfterAt D S lab := by
    intro f u p ss _ sc r special d e env proper
    apply Q085SideArguments.side pos two edge root need bounded p sc proper (Nat.le_refl D)
    intro k v loc
    rw [show (fun s => vertex (Literal M) (embedSite (.arg root) s)) = lab from funext outer] at loc
    obtain ⟨t,hit,pt,atSpecial,other⟩ := env k v loc
    refine ⟨t,hit,pt,fun yes => ?_⟩
    by_cases h : k = special
    · exact .inr (atSpecial h)
    · exact .inl (other h yes)
  obtain ⟨idx,t,raw,atJ,_,unique⟩ := Q084SupplierSpine.selectedBinder C closed pos two edge needed
  have same : idx = j := Q084SupplierSpine.Binding.frame.inj (raw.symm.trans bind)
  subst idx
  have path := Q085Extract.beforeExtractAt P D H lab along before after quiet varAt
    (p := (.here : Occ W W)) .here .root (q := j) (k := 0) (t := t)
    rfl atJ unique rfl bind rfl
  refine ⟨Q078UnaryPackage.callerScheme D H,Q078UnaryPackage.generalCaller _ _,?_⟩
  apply Q085MixedScheme.mixedSchemeOfPath F j P D path
  simpa [P,D] using finishBudget W 0 lab

/-- Every selected explicit operand in a two-head separator must capture a
    variable outside the operand. -/
theorem mustCapture (C : Context) (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    (needed : Selected _ (operand C b W))
    (outside : ¬ Omega.Typable (C.fill (redex b W))) : ¬ Q001Basis.InScope 0 W := by
  intro closed
  obtain ⟨out, _, deriv⟩ := original C closed pos two needed
  exact outside ⟨[], [], out, by simp, Q043ConsumerSets.embed deriv⟩

end Problem5.Work.Q085ClosedOriginal
