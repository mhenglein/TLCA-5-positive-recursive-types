import Problem5.Work.Q080DelayedHeads
import Problem5.Work.Q074Anchors

namespace Problem5.Work.Q080DelayedControl

open Q038SourceSemantics (Site)
open Q071ProducerEdges Q072CanonicalCut
open Q071Principal (Literal vertex Selected LambdaSite)
open Q080DelayedHeads (leading projectionOriginal)

def client : Term :=
  let x := Term.var 0
  let xa := Term.app x (.var 3)
  .app (.app (.app (.var 1) x) xa) (.app xa (.var 2))

abbrev context := Q039LinearExpansion.Context.lam (.lam (.lam .hole))
/-- λa b c.(λx.c x (x a) (x a b)) (λa b.b). -/
def subject := context.fill (Q039LinearExpansion.redex client (leading 1 Term.identity))

private abbrev o := Positive.Ty.var 0
private abbrev residual := Positive.Ty.arr o o
private abbrev proj := Positive.Ty.arr o residual
private abbrev col := Positive.Ty.arr proj (.arr residual (.arr o o))

theorem positive : Positive.HasType [] subject (.arr o (.arr o (.arr col o))) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := proj)
  · apply Positive.HasType.lam rfl
    have xa : Positive.HasType [proj,col,o,o] (.app (.var 0) (.var 3)) residual :=
      .app (.var rfl rfl) (.var rfl rfl)
    exact .app (.app (.app (.var rfl rfl) (.var rfl rfl)) xa) (.app xa (.var rfl rfl))
  · exact .lam rfl (.lam rfl (.var rfl rfl))

private inductive Label where
  | outerA | outerB | outerC | bind | prior | last | plain | val
  deriving DecidableEq

private def prod : Label → Prop
  | .plain | .val => False
  | _ => True

private def called : Label → Prop
  | .outerA | .outerB | .outerC | .plain => False
  | _ => True

private def edge (v a b : Label) : Prop := match v with
  | .outerA => a = .plain ∧ b = .outerB
  | .outerB => a = .val ∧ b = .outerC
  | .outerC => a = .val ∧ b = .val
  | .bind => a = .prior ∧ b = .val
  | .prior => a = .plain ∧ b = .last
  | .last => a = .val ∧ b = .val
  | _ => True

private theorem det : FunctionalOn edge prod := by
  intro v a b x y made e f
  cases v <;> simp_all [prod,edge]

private def labels : Site subject → Label :=
  let xa := atApp (f := .var 0) (u := .var 3) Label.last (fun _ => Label.prior) (fun _ => Label.plain)
  atLam .outerA .plain (atLam .outerB .val (atLam .outerC .val (atApp .val
    (atLam .bind .prior (atApp .val (atApp .val (atApp .val (fun _ => .val) (fun _ => .prior)) xa)
      (atApp .val xa (fun _ => .val))))
    (atLam .prior .plain (atLam .last .val (fun _ => .val))))))

private theorem laws : Laws edge prod called [] subject labels := by
  simp [subject,Q039LinearExpansion.Context.fill,Q039LinearExpansion.redex,client,leading,
    Term.identity,Laws,labels,atLam,atApp,edge,prod,called]

private theorem used (h : Need edge prod called v) : called v := by
  induction h with
  | call yes => exact yes
  | @result v a b _ made e ih => cases v <;> simp_all [edge,prod,called]

private abbrev bindSite : Site subject := .body (.body (.body (.fn .result)))
private abbrev lastSite : Site subject := .body (.body (.body (.arg (.body .result))))

private theorem locate (s : Site subject) (hs : LambdaSite s) {a b : Label}
    (bad : ConflictAt edge prod (Need edge prod called) (labels s) a b) :
    s = bindSite ∨ s = lastSite := by
  obtain ⟨p,yes,decl,input⟩ := bad
  have y := used yes
  have x := used input
  have choice : labels s = .bind ∨ labels s = .last := by
    cases h : labels s <;> simp_all [prod,called,edge]
  let allowed : Label → Prop := fun v => match v with
    | .bind | .last => True
    | _ => False
  have marked : allowed (labels s) := choice.elim (fun h => h ▸ trivial) (fun h => h ▸ trivial)
  have made := Q074Anchors.lamAtOfSite hs
  repeat' first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (show False from made)
                | exact False.elim (show False from marked)
                | cases ‹Site _›

theorem atMostTwo : Q073Reduction.AtMostTwo subject := by
  refine ⟨vertex (Literal subject) bindSite,vertex (Literal subject) lastSite,?_⟩
  intro i a b bad
  obtain ⟨s,h,eq⟩ := conflictAtSites laws det (fun s => s = bindSite ∨ s = lastSite) locate bad
  rcases h with rfl|rfl
  · exact Or.inl eq.symm
  · exact Or.inr eq.symm

theorem selected : Selected subject (Q076Contraction.operand context client (leading 1 Term.identity)) := by
  let l := Literal subject
  have allLaws := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive positive) .here .root
  obtain ⟨g,loc⟩ := Q076Contraction.lawsInHole context allLaws
  have fn := loc.2.2.1
  have inner := fn.2.2
  have xa := inner.2.2.2.2.2.1
  have seen := xa.1
  have whereX := xa.2.2.1
  have input := (Q071Principal.deterministic l fn.1 fn.2.1 loc.2.1).1
  rw [← Option.some.inj whereX,input] at seen
  exact .call seen

theorem strict : ∃ t, Q043ConsumerSets.Proper [] t ∧ Q043ConsumerSets.SystemF [] [] subject t :=
  projectionOriginal context 1 positive atMostTwo selected

end Problem5.Work.Q080DelayedControl
