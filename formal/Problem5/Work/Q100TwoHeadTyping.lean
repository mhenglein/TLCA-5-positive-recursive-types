import Problem5.Work.Q100ProtocolPending
import Problem5.Work.Q100TwoHead

namespace Problem5.Work.Q100TwoHeadTyping

open Omega Q043ConsumerSets Q071Principal Q071ProducerEdges
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex)
open Q062PrincipalGraph (Occ RawScope)
open Q073Reduction (AtMostTwo)
open Q076Contraction (operand)
open Q084SupplierSpine (binding)
open Q098FramePaths (Facts)
open Q099ClientProtocol (Protocol)
open Q100ProtocolPending (Routed)

/-- Each finite protocol is one declaration in the general client induction. -/
theorem rule (path : Routed e p u protocol v) : Q091OpenMarked.Rule e p u v protocol.ty :=
  ⟨Protocol.tyRenameClosed _ _,Protocol.proper _,fun rules det tail hf =>
    Q100ProtocolPending.consume path rules det tail hf⟩

/-- Every explicitly selected supplier that returns an external variable
    supports all of its client's uses in the actual enclosing context. -/
theorem external (C : Context) {b W : Term} (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : AtMostTwo (C.fill (redex b W))) (need : Selected _ (operand C b W))
    (ret : binding W 0 = .outside i) :
    ∃ z, Proper [] z ∧ SystemF [] [] (C.fill (redex b W)) z := by
  apply Q094CapturedContext.originalOfRule C pos two need
  intro M a k edge q ss _ sc sel
  have facts : Facts (.arg q) := ⟨Q062PrincipalGraph.rawBoundedOfPositive pos,
    fun p live => Q081InnerQuiet.innerQuiet pos two edge q sel p live⟩
  exact ⟨_,rule (Q100ProtocolPending.atSupplier pos q sc),fun ctx =>
    Q100SupplierProtocol.atRoot facts (.arg sc) rfl sel ret ctx⟩

/-- All closed positive terms with at most two conflicting heads, including
    every one-way link, type in strict Curry System F on the same raw term. -/
theorem strict (pos : Positive.HasType [] M ty) (two : AtMostTwo M) :
    ∃ z, Proper [] z ∧ SystemF [] [] M z := by
  exact Q100TwoHead.ofExternal (fun C _ _ _ _ src small need ret => external C src small need ret) pos two

theorem omegaTyping (pos : Positive.HasType [] M ty) (two : AtMostTwo M) : Omega.Typable M := by
  obtain ⟨z,_,h⟩ := strict pos two
  exact ⟨[],[],z,by simp,embed h⟩

def Conflicts (M : Term) (h : Vertex (Literal M)) :=
  ∃ a b, ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) h a b

/-- A failed strict F typing already forces three different conflicting
    heads in the closed subject's own least producer graph. -/
theorem three (pos : Positive.HasType [] M ty) (failed : ¬ ∃ z, Proper [] z ∧ SystemF [] [] M z) :
    ∃ a b c, Conflicts M a ∧ Conflicts M b ∧ Conflicts M c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  classical
  apply Classical.byContradiction
  intro no
  apply failed (strict pos ?_)
  by_cases any : ∃ a, Conflicts M a
  · obtain ⟨a,ha⟩ := any
    by_cases second : ∃ b, Conflicts M b ∧ a ≠ b
    · obtain ⟨b,hb,ab⟩ := second
      refine ⟨a,b,?_⟩
      intro c x y hc
      by_cases ac : a = c
      · exact Or.inl ac.symm
      · by_cases bc : b = c
        · exact Or.inr bc.symm
        · exact (no ⟨a,b,c,ha,hb,⟨x,y,hc⟩,ab,bc,ac⟩).elim
    · exact ⟨a,a,fun {h x y} hh => Or.inl (Classical.byContradiction fun ne =>
        second ⟨h,⟨x,y,hh⟩,Ne.symm ne⟩)⟩
  · exact ⟨vertex (Literal M) .result,vertex _ .result,fun {h x y} hh => (any ⟨h,x,y,hh⟩).elim⟩

/-- This bound refers to the closed witness itself, without an auxiliary
    wrapper. Closing free variables still covers the published open-term target. -/
theorem separationIffThree : Target.Separation ↔
    ∃ (M : Term) (ty : Positive.Ty), Positive.HasType [] M ty ∧ ¬ Omega.Typable M ∧
      ∃ a b c, Conflicts M a ∧ Conflicts M b ∧ Conflicts M c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  constructor
  · intro sep
    obtain ⟨M,ty,pos,no,_⟩ := Q071Principal.separationIffLinked.mp sep
    exact ⟨M,ty,pos,no,three pos (fun ⟨z,_,h⟩ => no ⟨[],[],z,by simp,embed h⟩)⟩
  · rintro ⟨M,ty,pos,no,_⟩
    exact ⟨M,⟨[],ty,by simp,pos⟩,no⟩

end Problem5.Work.Q100TwoHeadTyping
