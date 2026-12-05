import Problem5.Work.Q081HeadNormal
import Problem5.Work.Q074Anchors

namespace Problem5.Work.Q081HeadNormalControl

open Q038SourceSemantics (Site)
open Q072CanonicalCut Q071ProducerEdges
open Q071Principal (Selected Linked vertex Literal LambdaSite)
open Q039LinearExpansion (redex)
open Q062SpineReplay (apps)
open Q016Identity (nest)

def arg : Term := redex (.app (.var 2) (.var 1)) (.var 0)
def supplier := nest 2 (apps (.var 1) [arg])
def client := Term.app (.var 0) (.var 1)
abbrev ctx := Q039LinearExpansion.Context.lam .hole
/-- λa.(λx.x a) (λh p. h ((λz.h p) p)). -/
def subject := ctx.fill (redex client supplier)

private abbrev o := Positive.Ty.var 0
private abbrev endo := Positive.Ty.arr o o
private abbrev scheme := Positive.Ty.arr endo endo

theorem positive : Positive.HasType [] subject scheme := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := scheme)
  · exact .lam rfl (.app (.var rfl rfl) (.var rfl rfl))
  · exact .lam rfl (.lam rfl (.app (.var rfl rfl)
      (.app (.lam rfl (.app (.var rfl rfl) (.var rfl rfl))) (.var rfl rfl))))

theorem dependent : ¬ Q001Basis.InScope 0 arg := fun h => Nat.not_lt_zero _ h.2
theorem containsRedex : ¬ Q029NormalSpine.Normal arg := fun h => h.2.2 _ rfl

private inductive Label where
  | outer | param | tail | bind | value | opaque | out | inner | letFn
  deriving DecidableEq

private def prod : Label → Prop
  | .outer | .tail | .bind | .value | .letFn => True
  | _ => False

private def used : Label → Prop
  | .outer | .opaque => False
  | _ => True

private def edge (v a b : Label) : Prop := match v with
  | .outer => a = .param ∧ b = .tail
  | .tail => a = .opaque ∧ b = .out
  | .bind => a = .value ∧ b = .tail
  | .value => a = .param ∧ b = .tail
  | .letFn => a = .opaque ∧ b = .inner
  | _ => True

private theorem functional : FunctionalOn edge prod := by
  intro v a b x y hv e f
  cases v <;> simp_all [prod,edge]

private def labels : Site subject → Label :=
  let hp := atApp (f := .var 2) (u := .var 1) Label.inner (fun _ => .param) (fun _ => .opaque)
  let inner := atApp Label.inner (atLam Label.letFn Label.opaque hp) (fun _ => .opaque)
  let w := atLam Label.value Label.param (atLam Label.tail Label.opaque (atApp Label.out (fun _ => .param) inner))
  atLam .outer .param (atApp .tail (atLam .bind .value (atApp .tail (fun _ => .value) (fun _ => .param))) w)

private theorem laws : Laws edge prod used [] subject labels := by
  simp [subject,Q039LinearExpansion.Context.fill,redex,client,supplier,arg,nest,Laws,labels,atApp,atLam,prod,used,edge]

private theorem selectedLabel (h : Need edge prod used v) : used v := by
  induction h with
  | call h => exact h
  | @result v a b _ made e ih => cases v <;> simp_all [edge,prod,used]

private abbrev bindSite : Site subject := .body (.fn .result)
private abbrev valueSite : Site subject := .body (.arg .result)

private theorem locate (s : Site subject) (hs : LambdaSite s) {a b : Label}
    (bad : ConflictAt edge prod (Need edge prod used) (labels s) a b) :
    s = bindSite ∨ s = valueSite := by
  obtain ⟨made,called,step,input⟩ := bad
  have chosen := selectedLabel called
  have argUsed := selectedLabel input
  have choice : labels s = .bind ∨ labels s = .value := by
    cases h : labels s <;> simp_all [prod,used,edge]
  let accept : Label → Prop := fun v => match v with
    | .bind | .value => True
    | _ => False
  have marked : accept (labels s) := choice.elim (fun h => h ▸ trivial) (fun h => h ▸ trivial)
  have lamAt := Q074Anchors.lamAtOfSite hs
  repeat' first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (show False from lamAt)
                | exact False.elim (show False from marked) | cases ‹Site _›

theorem atMostTwo : Q073Reduction.AtMostTwo subject := by
  refine ⟨vertex (Literal subject) bindSite,vertex (Literal subject) valueSite,?_⟩
  intro i a b bad
  obtain ⟨s,h,eq⟩ := conflictAtSites laws functional (fun s => s = bindSite ∨ s = valueSite) locate bad
  rcases h with rfl|rfl
  · exact Or.inl eq.symm
  · exact Or.inr eq.symm

theorem selected : Selected subject (Q076Contraction.operand ctx client supplier) := by
  let l := Literal subject
  have allLaws := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive positive) .here .root
  obtain ⟨g,atR⟩ := Q076Contraction.lawsInHole ctx allLaws
  have fn := atR.2.2.1
  have body := fn.2.2
  have yes := body.1
  have input := (Q071Principal.deterministic l fn.1 fn.2.1 atR.2.1).1
  rw [←Option.some.inj body.2.2.1,input] at yes
  exact .call yes

theorem link : Linked subject (vertex (Literal subject) bindSite) (vertex (Literal subject) valueSite) := by
  have al := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive positive) .here .root
  obtain ⟨g,atR⟩ := Q076Contraction.lawsInHole ctx al
  have fn := atR.2.2.1
  have w := atR.2.2.2
  have body := w.2.2.2.2
  have use := body.1
  rw [← Option.some.inj body.2.2.1] at use
  exact ⟨_,_,_,_,⟨fn.1,.call atR.1,atR.2.1,selected⟩,⟨w.1,selected,w.2.1,.call use⟩,.refl⟩

theorem strict : ∃ t, Q043ConsumerSets.Proper [] t ∧ Q043ConsumerSets.SystemF [] [] subject t :=
  Q081HeadNormal.headNormalOriginal ctx 2 1 [arg] (by
    change (1 < 2) ∧ (((2 < 3) ∧ (1 < 3)) ∧ (0 < 2))
    decide) positive atMostTwo selected

end Problem5.Work.Q081HeadNormalControl
