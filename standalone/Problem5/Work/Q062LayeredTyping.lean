import Problem5.Work.Q062LowLabels
import Problem5.Work.Q062OneConflict
import Problem5.Work.Q071ProducerEdges

namespace Problem5.Work.Q062LayeredTyping

open Omega Q043ConsumerSets Q048OpenTails Q062OneConflict
open Q013 (renameTerm)
open Q062SpineReplay (apps liftGen spineReplay)
open Q062LowLabels (Outputs)
open Q045ConflictOrder (OnlyConflict)

/-- A two-level assignment to the arrow-equation graph. Only an input used
    as a function can impose the last condition. -/
structure Split {V : Type} (edges : V → Option (V × V)) (prod use S L : V → Prop) : Prop where
  called : ∀ {v}, use v → S v
  body : ∀ {v a b}, prod v → S v → edges v = some (a,b) → S b
  output : ∀ {v a b}, L v → edges v = some (a,b) → L b
  input : ∀ {v a b}, prod v → S v → edges v = some (a,b) → S a → ¬L v ∧ L a

/-- A selected lambda class with a selected binder. -/
def Conflict (edges : V → Option (V × V)) (prod S : V → Prop) (v : V) :=
  prod v ∧ S v ∧ ∃ a b, edges v = some (a,b) ∧ S a

/-- One conflicting input can feed another conflict using output edges only.
    A zero-length output path counts. -/
def Depends (edges : V → Option (V × V)) (prod S : V → Prop) (v j : V) :=
  Conflict edges prod S v ∧ Conflict edges prod S j ∧
    ∃ a b, edges v = some (a,b) ∧ Outputs edges a j

private def Low (edges : V → Option (V × V)) (prod S : V → Prop) (j : V) :=
  ∃ v a b, Conflict edges prod S v ∧ edges v = some (a,b) ∧ Outputs edges a j

private theorem splitOfSeparated (apart : ∀ v j, ¬ Depends edges prod (Required edges prod use) v j) :
    Split edges prod use (Required edges prod use) (Low edges prod (Required edges prod use)) := by
  refine ⟨fun h => .used h, fun made yes edge => .body yes made edge, ?_, ?_⟩
  · rintro v a b ⟨u,x,y,bad,hit,path⟩ edge
    exact ⟨u,x,y,bad,hit,path.snoc edge⟩
  · intro v a b made yes edge input
    have bad : Conflict edges prod (Required edges prod use) v := ⟨made,yes,a,b,edge,input⟩
    refine ⟨?_,v,a,b,bad,edge,.refl⟩
    rintro ⟨u,x,y,hu,hit,path⟩
    exact apart u v ⟨hu,bad,x,y,hit,path⟩

private theorem noSelf (fits : Q038SourceSemantics.Fits edges vals) :
    ¬ Depends edges prod S v v := by
  rintro ⟨_,_,a,b,hit,path⟩
  exact Q062LowLabels.noOutputReturn fits hit path

private theorem uniqueApart {V : Type} {edges : V → Option (V × V)} {prod S : V → Prop} {r : V} {vals : V → Q038SourceSemantics.Value} (fits : Q038SourceSemantics.Fits edges vals)
    (only : OnlyConflict edges S prod r) (u v : V) : ¬ Depends edges prod S u v := by
  intro dep
  obtain ⟨made,yes,a,b,hit,inp⟩ := dep.1
  obtain ⟨made',yes',a',b',hit',inp'⟩ := dep.2.1
  have ur := only made yes hit inp
  have vr := only made' yes' hit' inp'
  obtain rfl : u = v := ur.trans vr.symm
  exact noSelf fits dep

/-- Direct System F typing for any two-level assignment and any literal incidence derivation. -/
theorem graphSplit (source : Incidence edges prod use g m v) (rules : Split edges prod use S L) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  let rel i a b := edges i = some (a,b)
  have ann : Q071ProducerEdges.Annotations rel prod use g m v := by
    induction source with
    | var atVar => exact .var atVar
    | lam p e _ ih => exact .lam p e ih
    | app u e _ _ f a => exact .app u e f a
  have determ : Q071ProducerEdges.FunctionalOn rel prod := by
    intro i a b x y _ p q
    exact Prod.mk.inj (Option.some.inj (p.symm.trans q))
  exact Q071ProducerEdges.typing ann determ
    ⟨rules.called,rules.body,fun _ _ lo edge => rules.output lo edge,rules.input⟩

/-- The graph may have any number of conflicts as long as their inputs do not
    reach any conflicting class along output-only paths. All raw redexes stay in place. -/
theorem graphSeparated (source : Incidence edges prod use g m v)
    (apart : ∀ i j, ¬ Depends edges prod (Required edges prod use) i j) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t :=
  graphSplit source (splitOfSeparated apart)

/-- A graph assignment coming from positive types rules out self-dependence,
    so at most one conflicting class always suffices for strict System F. -/
theorem graphOneConflict (source : Incidence edges prod use g m v)
    (fits : Q038SourceSemantics.Fits edges vals)
    (only : OnlyConflict edges (Required edges prod use) prod r) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t :=
  graphSeparated source (uniqueApart fits only)

/-- Apply the criterion to ordinary positive recursive typing. The graph
    certificate identifies the term sites represented by its vertices. -/
theorem positiveOneConflict {V : Type} {edges : V → Option (V × V)} {prod use : V → Prop}
    {g : List V} {m : Term} {v r : V} (source : Incidence edges prod use g m v)
    (pos : Positive.HasType ctx m ty) {repr : V → Q038SourceSemantics.Site m}
    (supports : Q038SourceSemantics.Supported m repr edges)
    (only : OnlyConflict edges (Required edges prod use) prod r) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  obtain ⟨sites,_,laws⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  exact graphOneConflict source (supports _ sites laws) only

/-- Every supported incidence graph of a separating subject contains two
    distinct conflicts, with an output-only path connecting input to head. -/
theorem separatorNeedsLinkedConflicts {V : Type} {edges : V → Option (V × V)} {prod use : V → Prop}
    {g : List V} {m : Term} {v : V} (source : Incidence edges prod use g m v)
    (pos : Positive.HasType ctx m ty) {repr : V → Q038SourceSemantics.Site m}
    (supports : Q038SourceSemantics.Supported m repr edges) (noTarget : ¬ Omega.Typable m) :
    ∃ i j, i ≠ j ∧ Depends edges prod (Required edges prod use) i j := by
  classical
  obtain ⟨sites,_,laws⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  have fits := supports _ sites laws
  apply Classical.byContradiction
  intro noPair
  have apart : ∀ i j, ¬ Depends edges prod (Required edges prod use) i j := by
    intro i j dep
    by_cases eq : i = j
    · cases eq
      exact noSelf fits dep
    · exact noPair ⟨i,j,eq,dep⟩
  obtain ⟨t,_,ht⟩ := graphSeparated source apart
  exact noTarget ⟨[],_,t,by simp +contextual [kindOf (properPackage (d := []) 0)],embed ht⟩

end Problem5.Work.Q062LayeredTyping
