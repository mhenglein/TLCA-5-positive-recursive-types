import Problem5.Work.Q039LinearExpansion
import Problem5.Work.Q100TwoHeadTyping

namespace Problem5.Work.Q110LowerBound

open Problem5
open Q013 (Beta)
open Q001Basis (InScope)
open Problem5.Work.Q039LinearExpansion (nodes Separates)
open Problem5.Work.Q031FixedObserver (occurrences)
open Problem5.Work.Q100TwoHeadTyping (Conflicts)
open Problem5.Work.Q043ConsumerSets (Proper SystemF)
open Problem5.Work.Q038SourceSemantics (Site)
open Problem5.Work.Q062PrincipalGraph (Occ embedSite)
open Problem5.Work.Q071Principal (LambdaSite)
open Problem5.Work.Q074Anchors (IsLamAt)
open Problem5.Work.Q076Contraction (follow atFollow)

theorem nodesAtLeastOne (m : Term) : 1 ≤ nodes m := by
  induction m with
  | var => simp [nodes]
  | lam b ih => simp [nodes]
  | app f u ihf ihu => simp [nodes]

theorem closedNodesAtLeastTwo {m : Term} (scope : InScope 0 m) :
    2 ≤ nodes m := by
  induction m with
  | var i =>
      simp [InScope] at scope
  | lam b ih =>
      have positive := nodesAtLeastOne b
      simp [nodes]
      omega
  | app f u ihf ihu =>
      obtain ⟨sf, su⟩ := scope
      have hf := ihf sf
      have hu := ihu su
      simp [nodes]
      omega

theorem duplicateNodesAtLeastThree {i : Nat} {b : Term}
    (many : 2 ≤ occurrences i b) : 3 ≤ nodes b := by
  induction b generalizing i with
  | var j =>
      simp [occurrences] at many
      split at many <;> omega
  | lam b ih =>
      have h := ih (i := i + 1) (by simpa [occurrences] using many)
      simp [nodes]
      omega
  | app f u ihf ihu =>
      simp only [occurrences] at many
      simp only [nodes]
      by_cases hf : 2 ≤ occurrences i f
      · have h := ihf hf
        omega
      · by_cases hu : 2 ≤ occurrences i u
        · have h := ihu hu
          omega
        · have hf' : occurrences i f < 2 := by omega
          have hu' : occurrences i u < 2 := by omega
          have fone := nodesAtLeastOne f
          have uone := nodesAtLeastOne u
          omega

theorem betaNodesAtLeastFour {m n : Term} (step : Beta m n) :
    4 ≤ nodes m := by
  induction step with
  | @root b a =>
      have body := nodesAtLeastOne b
      have arg := nodesAtLeastOne a
      simp [nodes]
      omega
  | @lam b b' step ih =>
      simp [nodes]
      omega
  | @left f f' a step ih =>
      have arg := nodesAtLeastOne a
      simp [nodes]
      omega
  | @right f a a' step ih =>
      have fn := nodesAtLeastOne f
      simp [nodes]
      omega

theorem betaClosedNodesAtLeastFive {m n : Term}
    (scope : InScope 0 m) (step : Beta m n) :
    5 ≤ nodes m := by
  induction step with
  | @root b a =>
      obtain ⟨_, argScope⟩ := scope
      have body := nodesAtLeastOne b
      have arg := closedNodesAtLeastTwo argScope
      simp [nodes]
      omega
  | @lam b b' step ih =>
      have lower := betaNodesAtLeastFour step
      simp [nodes]
      omega
  | @left f f' a step ih =>
      obtain ⟨fnScope, _⟩ := scope
      have lower := ih fnScope
      have arg := nodesAtLeastOne a
      simp [nodes]
      omega
  | @right f a a' step ih =>
      obtain ⟨_, argScope⟩ := scope
      have lower := ih argScope
      have fn := nodesAtLeastOne f
      simp [nodes]
      omega

theorem separatorNodesAtLeastFive {m : Term}
    {a : Positive.Ty} (positive : Positive.HasType [] m a)
    (untypable : ¬Omega.Typable m) :
    5 ≤ nodes m := by
  obtain ⟨n, step⟩ := Q039LinearExpansion.separatorHasRedex
    ⟨⟨[], a, by simp, positive⟩, untypable⟩
  exact betaClosedNodesAtLeastFive (Q001Basis.scopeOfPositive positive) step

/--
The public Q110 quantifiers: closed means `InScope 0`, while positive
typability may use any valid context.  The separator redex theorem only needs
the latter; the explicit scope hypothesis supplies closedness at the redex.
-/
theorem closedSeparatorNodesAtLeastFive {m : Term}
    (scope : InScope 0 m) (positive : Positive.Typable m)
    (untypable : ¬Omega.Typable m) :
    5 ≤ nodes m := by
  obtain ⟨n, step⟩ := Q039LinearExpansion.separatorHasRedex
    ⟨positive, untypable⟩
  exact betaClosedNodesAtLeastFive scope step

def lambdaCount : Term → Nat
  | .var _ => 0
  | .lam b => lambdaCount b + 1
  | .app f u => lambdaCount f + lambdaCount u

private theorem isLamAtToLambdaSite {m : Term} {s : Site m}
    (h : IsLamAt s) : LambdaSite s := by
  induction m with
  | var => cases s <;> simp [IsLamAt] at h
  | lam b ih =>
      cases s with
      | result => exact ⟨b, .here, rfl⟩
      | binder => simp [IsLamAt] at h
      | body q =>
          have hq : IsLamAt q := by simpa [IsLamAt] using h
          obtain ⟨u, p, eq⟩ := ih hq
          refine ⟨u, follow (.body (.here : Occ (.lam b) (.lam b))) p, ?_⟩
          rw [atFollow]
          change Site.body (embedSite p Site.result) = Site.body q
          rw [eq]
  | app f u ihf ihu =>
      cases s with
      | result => simp [IsLamAt] at h
      | fn q =>
          have hq : IsLamAt q := by simpa [IsLamAt] using h
          obtain ⟨b, p, eq⟩ := ihf hq
          refine ⟨b, follow (.fn (.here : Occ (.app f u) (.app f u))) p, ?_⟩
          rw [atFollow]
          change Site.fn (embedSite p Site.result) = Site.fn q
          rw [eq]
      | arg q =>
          have hq : IsLamAt q := by simpa [IsLamAt] using h
          obtain ⟨b, p, eq⟩ := ihu hq
          refine ⟨b, follow (.arg (.here : Occ (.app f u) (.app f u))) p, ?_⟩
          rw [atFollow]
          change Site.arg (embedSite p Site.result) = Site.arg q
          rw [eq]

private theorem lambdaSiteLam {b : Term} {s : Site (.lam b)}
    (h : LambdaSite s) :
    s = .result ∨ ∃ q : Site b, LambdaSite q ∧ s = .body q := by
  have ha := Q074Anchors.lamAtOfSite h
  cases s with
  | result => exact Or.inl rfl
  | binder => exact False.elim (by change False at ha; exact ha)
  | body q =>
      have hq : IsLamAt q := by simpa [IsLamAt] using ha
      exact Or.inr ⟨q, isLamAtToLambdaSite hq, rfl⟩

private theorem lambdaSiteApp {f u : Term} {s : Site (.app f u)}
    (h : LambdaSite s) :
    (∃ q : Site f, LambdaSite q ∧ s = .fn q) ∨
      ∃ q : Site u, LambdaSite q ∧ s = .arg q := by
  have ha := Q074Anchors.lamAtOfSite h
  cases s with
  | result => exact False.elim (by change False at ha; exact ha)
  | fn q =>
      have hq : IsLamAt q := by simpa [IsLamAt] using ha
      exact Or.inl ⟨q, isLamAtToLambdaSite hq, rfl⟩
  | arg q =>
      have hq : IsLamAt q := by simpa [IsLamAt] using ha
      exact Or.inr ⟨q, isLamAtToLambdaSite hq, rfl⟩

private def TwoLambdaSites (m : Term) : Prop :=
  ∃ s t : Site m, LambdaSite s ∧ LambdaSite t ∧ s ≠ t

private theorem oneLambdaSite {m : Term} {s : Site m} (h : LambdaSite s) :
    1 ≤ lambdaCount m := by
  induction m with
  | var => cases s; exact False.elim (Q074Anchors.lamAtOfSite h)
  | lam b ih =>
      rcases lambdaSiteLam h with root | ⟨q,hq,eq⟩
      · simp [lambdaCount]
      · have k := ih hq
        simp [lambdaCount]
  | app f u ihf ihu =>
      rcases lambdaSiteApp h with ⟨q,hq,eq⟩ | ⟨q,hq,eq⟩
      · have k := ihf hq
        simp [lambdaCount]
        omega
      · have k := ihu hq
        simp [lambdaCount]
        omega

private theorem restrictPositive {g : List Positive.Ty} {m : Term} {a : Positive.Ty}
    (h : Positive.HasType g m a) (scope : InScope n m)
    (validG : ∀ t ∈ g, Positive.valid t = true) :
    Positive.HasType (g.take n) m a := by
  induction h generalizing n with
  | @var g i a loc valid =>
      have index : i < n := by simpa [InScope] using scope
      apply Positive.HasType.var
      · simpa [List.getElem?_take, index] using (And.intro index loc)
      · exact valid
  | @lam a g m b validA body ih =>
      apply Positive.HasType.lam validA
      have validG' : ∀ t ∈ a :: g, Positive.valid t = true := by
        intro t mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact validA
        · exact validG t mem
      have body := ih (n := n + 1) scope validG'
      simpa using body
  | @app g f u a b fn arg ihf ihu =>
      rcases scope with ⟨scopeF, scopeU⟩
      exact Positive.HasType.app (ihf scopeF validG) (ihu scopeU validG)
  | @fold b g m validM body ih =>
      exact Positive.HasType.fold validM (ih scope validG)
  | @unfold g m b body ih =>
      exact Positive.HasType.unfold (ih scope validG)

private theorem closedPositive {m : Term}
    (scope : InScope 0 m) (positive : Positive.Typable m) :
    ∃ a, Positive.HasType [] m a := by
  rcases positive with ⟨g, a, validG, h⟩
  exact ⟨a, restrictPositive h scope validG⟩

private theorem twoLambdaSites {m : Term} (h : TwoLambdaSites m) :
    2 ≤ lambdaCount m := by
  induction m with
  | var =>
      rcases h with ⟨s, t, hs, ht, ne⟩
      cases s
      have bad := Q074Anchors.lamAtOfSite hs
      change False at bad
      exact bad.elim
  | lam b ih =>
      rcases h with ⟨s,t,hs,ht,ne⟩
      rcases lambdaSiteLam hs with rs | ⟨s',hs',es⟩
      · rcases lambdaSiteLam ht with rt | ⟨t',ht',et⟩
        · exact False.elim (ne (rs.trans rt.symm))
        · have k := oneLambdaSite ht'
          simp [lambdaCount]
          omega
      · rcases lambdaSiteLam ht with rt | ⟨t',ht',et⟩
        · have k := oneLambdaSite hs'
          simp [lambdaCount]
          omega
        · have inner : TwoLambdaSites b :=
            ⟨s',t',hs',ht',fun same =>
              ne (es.trans (congrArg Site.body same) |>.trans et.symm)⟩
          have k := ih inner
          simp [lambdaCount]
          omega
  | app f u ihf ihu =>
      rcases h with ⟨s,t,hs,ht,ne⟩
      rcases lambdaSiteApp hs with ⟨s',hs',es⟩ | ⟨s',hs',es⟩
      · rcases lambdaSiteApp ht with ⟨t',ht',et⟩ | ⟨t',ht',et⟩
        · have inner : TwoLambdaSites f :=
            ⟨s',t',hs',ht',fun same =>
              ne (es.trans (congrArg Site.fn same) |>.trans et.symm)⟩
          have k := ihf inner
          simp [lambdaCount]
          omega
        · have k1 := oneLambdaSite hs'
          have k2 := oneLambdaSite ht'
          simp [lambdaCount]
          omega
      · rcases lambdaSiteApp ht with ⟨t',ht',et⟩ | ⟨t',ht',et⟩
        · have k1 := oneLambdaSite hs'
          have k2 := oneLambdaSite ht'
          simp [lambdaCount]
          omega
        · have inner : TwoLambdaSites u :=
            ⟨s',t',hs',ht',fun same =>
              ne (es.trans (congrArg Site.arg same) |>.trans et.symm)⟩
          have k := ihu inner
          simp [lambdaCount]
          omega

private def ThreeLambdaSites (m : Term) : Prop :=
  ∃ s t u : Site m, LambdaSite s ∧ LambdaSite t ∧ LambdaSite u ∧
    s ≠ t ∧ t ≠ u ∧ s ≠ u

private theorem threeLambdaSites {m : Term} (h : ThreeLambdaSites m) :
    3 ≤ lambdaCount m := by
  induction m with
  | var =>
      rcases h with ⟨s, t, u, hs, ht, hu, st, tu, su⟩
      cases s
      have bad := Q074Anchors.lamAtOfSite hs
      change False at bad
      exact bad.elim
  | lam b ih =>
      rcases h with ⟨s, t, u, hs, ht, hu, st, tu, su⟩
      rcases lambdaSiteLam hs with rs | ⟨s', hs', es⟩
      · rcases lambdaSiteLam ht with rt | ⟨t', ht', et⟩
        · rcases lambdaSiteLam hu with ru | ⟨u', hu', eu⟩
          · exact False.elim (st (rs.trans rt.symm))
          · exact False.elim (st (rs.trans rt.symm))
        · rcases lambdaSiteLam hu with ru | ⟨u', hu', eu⟩
          · exact False.elim (su (rs.trans ru.symm))
          · have inner : TwoLambdaSites b :=
              ⟨t', u', ht', hu', fun same =>
                tu (et.trans (congrArg Site.body same) |>.trans eu.symm)⟩
            have k := twoLambdaSites inner
            simp [lambdaCount]
            omega
      · rcases lambdaSiteLam ht with rt | ⟨t', ht', et⟩
        · rcases lambdaSiteLam hu with ru | ⟨u', hu', eu⟩
          · exact False.elim (tu (rt.trans ru.symm))
          · have inner : TwoLambdaSites b :=
              ⟨s', u', hs', hu', fun same =>
                su (es.trans (congrArg Site.body same) |>.trans eu.symm)⟩
            have k := twoLambdaSites inner
            simp [lambdaCount]
            omega
        · rcases lambdaSiteLam hu with ru | ⟨u', hu', eu⟩
          · have inner : TwoLambdaSites b :=
              ⟨s', t', hs', ht', fun same =>
                st (es.trans (congrArg Site.body same) |>.trans et.symm)⟩
            have k := twoLambdaSites inner
            simp [lambdaCount]
            omega
          · have inner : ThreeLambdaSites b :=
              ⟨s', t', u', hs', ht', hu',
                fun same => st (es.trans (congrArg Site.body same) |>.trans et.symm),
                fun same => tu (et.trans (congrArg Site.body same) |>.trans eu.symm),
                fun same => su (es.trans (congrArg Site.body same) |>.trans eu.symm)⟩
            have k := ih inner
            simp [lambdaCount]
            omega
  | app f u ihf ihu =>
      rcases h with ⟨s, t, v, hs, ht, hv, st, tv, sv⟩
      rcases lambdaSiteApp hs with ⟨s', hs', es⟩ | ⟨s', hs', es⟩
      · rcases lambdaSiteApp ht with ⟨t', ht', et⟩ | ⟨t', ht', et⟩
        · rcases lambdaSiteApp hv with ⟨v', hv', ev⟩ | ⟨v', hv', ev⟩
          · have inner : ThreeLambdaSites f :=
              ⟨s', t', v', hs', ht', hv',
                fun same => st (es.trans (congrArg Site.fn same) |>.trans et.symm),
                fun same => tv (et.trans (congrArg Site.fn same) |>.trans ev.symm),
                fun same => sv (es.trans (congrArg Site.fn same) |>.trans ev.symm)⟩
            have k := ihf inner
            simp [lambdaCount]
            omega
          · have inner : TwoLambdaSites f :=
              ⟨s', t', hs', ht', fun same =>
                st (es.trans (congrArg Site.fn same) |>.trans et.symm)⟩
            have k := twoLambdaSites inner
            have one := oneLambdaSite hv'
            simp [lambdaCount]
            omega
        · rcases lambdaSiteApp hv with ⟨v', hv', ev⟩ | ⟨v', hv', ev⟩
          · have inner : TwoLambdaSites f :=
              ⟨s', v', hs', hv', fun same =>
                sv (es.trans (congrArg Site.fn same) |>.trans ev.symm)⟩
            have k := twoLambdaSites inner
            have one := oneLambdaSite ht'
            simp [lambdaCount]
            omega
          · have inner : TwoLambdaSites u :=
              ⟨t', v', ht', hv', fun same =>
                tv (et.trans (congrArg Site.arg same) |>.trans ev.symm)⟩
            have k := twoLambdaSites inner
            have one := oneLambdaSite hs'
            simp [lambdaCount]
            omega
      · rcases lambdaSiteApp ht with ⟨t', ht', et⟩ | ⟨t', ht', et⟩
        · rcases lambdaSiteApp hv with ⟨v', hv', ev⟩ | ⟨v', hv', ev⟩
          · have inner : TwoLambdaSites f :=
              ⟨t', v', ht', hv', fun same =>
                tv (et.trans (congrArg Site.fn same) |>.trans ev.symm)⟩
            have k := twoLambdaSites inner
            have one := oneLambdaSite hs'
            simp [lambdaCount]
            omega
          · have inner : TwoLambdaSites u :=
              ⟨s', v', hs', hv', fun same =>
                sv (es.trans (congrArg Site.arg same) |>.trans ev.symm)⟩
            have k := twoLambdaSites inner
            have one := oneLambdaSite ht'
            simp [lambdaCount]
            omega
        · rcases lambdaSiteApp hv with ⟨v', hv', ev⟩ | ⟨v', hv', ev⟩
          · have inner : TwoLambdaSites u :=
              ⟨s', t', hs', ht', fun same =>
                st (es.trans (congrArg Site.arg same) |>.trans et.symm)⟩
            have k := twoLambdaSites inner
            have one := oneLambdaSite hv'
            simp [lambdaCount]
            omega
          · have inner : ThreeLambdaSites u :=
              ⟨s', t', v', hs', ht', hv',
                fun same => st (es.trans (congrArg Site.arg same) |>.trans et.symm),
                fun same => tv (et.trans (congrArg Site.arg same) |>.trans ev.symm),
                fun same => sv (es.trans (congrArg Site.arg same) |>.trans ev.symm)⟩
            have k := ihu inner
            simp [lambdaCount]
            omega

private theorem threeConflictHeadsHaveThreeLambdaSites {M : Term} {ty : Positive.Ty}
    (positive : Positive.HasType [] M ty)
    (untypable : ¬Omega.Typable M) : ThreeLambdaSites M := by
  have failed : ¬ ∃ z, Proper [] z ∧ SystemF [] [] M z := by
    intro h
    rcases h with ⟨z, hz, hs⟩
    exact untypable ⟨[], [], z, by simp, Q043ConsumerSets.embed hs⟩
  obtain ⟨a, b, c, ha, hb, hc, ab, bc, ac⟩ :=
    Q100TwoHeadTyping.three positive failed
  obtain ⟨xa, ya, hxa⟩ := ha
  obtain ⟨xb, yb, hxb⟩ := hb
  obtain ⟨xc, yc, hxc⟩ := hc
  obtain ⟨sa, hsa, esa⟩ := hxa.1
  obtain ⟨sb, hsb, esb⟩ := hxb.1
  obtain ⟨sc, hsc, esc⟩ := hxc.1
  refine ⟨sa, sb, sc, hsa, hsb, hsc, ?_, ?_, ?_⟩
  · intro same
    apply ab
    exact esa.symm.trans (congrArg _ same) |>.trans esb
  · intro same
    apply bc
    exact esb.symm.trans (congrArg _ same) |>.trans esc
  · intro same
    apply ac
    exact esa.symm.trans (congrArg _ same) |>.trans esc

/-!
The quotient-to-syntax bridge is public so later lower-bound work can reuse it
without replaying the dependent `Producer` and `LambdaSite` bookkeeping.
-/
theorem threeConflictHeadsGiveLambdaNodes {M : Term}
    (heads : ∃ a b c, Conflicts M a ∧ Conflicts M b ∧ Conflicts M c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    3 ≤ lambdaCount M := by
  rcases heads with ⟨a, b, c, ha, hb, hc, ab, bc, ac⟩
  obtain ⟨xa, ya, hxa⟩ := ha
  obtain ⟨xb, yb, hxb⟩ := hb
  obtain ⟨xc, yc, hxc⟩ := hc
  obtain ⟨sa, hsa, esa⟩ := hxa.1
  obtain ⟨sb, hsb, esb⟩ := hxb.1
  obtain ⟨sc, hsc, esc⟩ := hxc.1
  apply threeLambdaSites
  refine ⟨sa, sb, sc, hsa, hsb, hsc, ?_, ?_, ?_⟩
  · intro same
    apply ab
    exact esa.symm.trans (congrArg _ same) |>.trans esb
  · intro same
    apply bc
    exact esb.symm.trans (congrArg _ same) |>.trans esc
  · intro same
    apply ac
    exact esa.symm.trans (congrArg _ same) |>.trans esc

private theorem nodesAtLeastLambdaPlusOne (m : Term) :
    lambdaCount m + 1 ≤ nodes m := by
  induction m with
  | var => simp [lambdaCount, nodes]
  | lam b ih => simp [lambdaCount, nodes] at ih ⊢; omega
  | app f u ihf ihu => simp [lambdaCount, nodes] at ihf ihu ⊢; omega

private theorem betaNodesAtLeastLambdaPlusThree {m n : Term} (step : Beta m n) :
    lambdaCount m + 3 ≤ nodes m := by
  induction step with
  | @root b a =>
      have body := nodesAtLeastLambdaPlusOne b
      have arg := nodesAtLeastLambdaPlusOne a
      simp [lambdaCount, nodes]
      omega
  | @lam b b' step ih =>
      simp [lambdaCount, nodes] at ih ⊢
      omega
  | @left f f' a step ih =>
      have arg := nodesAtLeastLambdaPlusOne a
      simp [lambdaCount, nodes] at ih ⊢
      omega
  | @right a a' f step ih =>
      have fn := nodesAtLeastLambdaPlusOne f
      have arg := nodesAtLeastLambdaPlusOne a
      simp [lambdaCount, nodes] at ih ⊢
      omega

theorem separatorNodesAtLeastSix {m : Term} {a : Positive.Ty}
    (positive : Positive.HasType [] m a)
    (untypable : ¬Omega.Typable m) :
    6 ≤ nodes m := by
  obtain ⟨n, step⟩ := Q039LinearExpansion.separatorHasRedex
    ⟨⟨[], a, by simp, positive⟩, untypable⟩
  have heads := threeConflictHeadsHaveThreeLambdaSites positive untypable
  have lambdas := threeLambdaSites heads
  have lower := betaNodesAtLeastLambdaPlusThree step
  omega

theorem closedSeparatorNodesAtLeastSix {m : Term}
    (scope : InScope 0 m) (positive : Positive.Typable m)
    (untypable : ¬Omega.Typable m) :
    6 ≤ nodes m := by
  obtain ⟨a, closed⟩ := closedPositive scope positive
  exact separatorNodesAtLeastSix closed untypable

/--
A closed positive separator has three distinct conflict heads.

This is the graph-level obstruction from C126.  It is intentionally kept
separate from the numeric node bound: the three heads are quotient vertices,
and this theorem does not yet prove that their producer sites are distinct
raw syntax nodes.
-/
theorem closedSeparatorHasThreeConflictHeads {M : Term} {ty : Positive.Ty}
    (positive : Positive.HasType [] M ty)
    (untypable : ¬Omega.Typable M) :
    ∃ a b c, Conflicts M a ∧ Conflicts M b ∧ Conflicts M c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  apply Q100TwoHeadTyping.three positive
  intro h
  rcases h with ⟨z, hz, hs⟩
  exact untypable ⟨[], [], z, by simp, Q043ConsumerSets.embed hs⟩

theorem closedSeparatorHasThreeConflictHeadsQ110 {M : Term}
    (scope : InScope 0 M) (positive : Positive.Typable M)
    (untypable : ¬Omega.Typable M) :
    ∃ a b c, Conflicts M a ∧ Conflicts M b ∧ Conflicts M c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨ty, closed⟩ := closedPositive scope positive
  exact closedSeparatorHasThreeConflictHeads closed untypable

theorem closedSeparatorHasThreeLambdaNodes {M : Term}
    (scope : InScope 0 M) (positive : Positive.Typable M)
    (untypable : ¬Omega.Typable M) :
    3 ≤ lambdaCount M := by
  obtain ⟨ty, closed⟩ := closedPositive scope positive
  exact threeConflictHeadsGiveLambdaNodes
    (closedSeparatorHasThreeConflictHeads closed untypable)

end Problem5.Work.Q110LowerBound
