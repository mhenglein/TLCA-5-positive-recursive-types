import Problem5.Work.Q057SimpleStream
import Problem5.Work.Q055PushPeel

namespace Problem5.Work.Q107NormalJointClients

open Omega
open Q014Translation (SimpleTy streamCode)
open Q043ConsumerSets (Proper SystemF)
open Q057SimpleStream
open Q055PushPeel (supplied peel)

abbrev step (d : SimpleTy) := Positive.Ty.arr (streamCode d) (streamCode d)

def peelType (d : SimpleTy) := Ty.all .star (.arr (.arr (element d) (.var 0)) (.var 0))

private theorem elemRen (d : SimpleTy) (r : Nat → Nat) : (element d).rename r = element d := by
  induction d with
  | atom => rfl
  | arr a b x y => simp [element,Ty.rename,x,y]

private theorem ps (d : SimpleTy) : Proper k (selector d) :=
  .all (.arr (.var rfl) (.arr (elementProper d) (.var rfl)))

private theorem pp (d : SimpleTy) : Proper k (peelType d) :=
  .all (.arr (.arr (elementProper d) (.var rfl)) (.var rfl))

private theorem pushAction (d : SimpleTy) : CofinalAction d (selector d) := by
  intro g m op n
  refine ⟨n,fun j le => ⟨j+1,by omega,?_⟩⟩
  simpa only [selector,tower,instantiate,Ty.subst,elementSub] using op.inst (towerProper d j)

theorem peelAction (d : SimpleTy) : CofinalAction d (peelType d) := by
  intro g m op n
  refine ⟨n+1,fun j le => ?_⟩
  cases j with
  | zero => omega
  | succ j =>
    refine ⟨j,by omega,?_⟩
    simpa only [peelType,tower,instantiate,Ty.subst,elementSub] using op.inst (towerProper d j)

private theorem peelHasType (d : SimpleTy) : SystemF [] [element d] peel (peelType d) := by
  apply SystemF.gen
  simp only [List.map_cons,List.map_nil,elemRen]
  exact .lam (.arr (elementProper d) (.var rfl))
    (.app (.var rfl (.arr (elementProper d) (.var rfl))) (.var rfl (elementProper d)))

/-- A single pair of declarations serves the actual positive normal client,
    with arbitrary positive recursion elsewhere in its derivation. -/
theorem normalJoint (d : SimpleTy) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (.arr (step d) (.arr (step d) a))) :
    ∃ t, Proper [] t ∧ SystemF [] [] (supplied h) (.arr (element d) t) := by
  let ys := [selector d,peelType d]
  have actions : ∀ y ∈ ys, Proper [] y ∧ CofinalAction d y := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨ps d,pushAction d⟩
    · rcases List.mem_cons.mp mem with rfl | bad
      · exact ⟨pp d,peelAction d⟩
      · cases bad
  obtain ⟨t,pt,whole⟩ := normalInputsAt d ys hn hp actions [element d]
  exact ⟨t,pt,.lam (elementProper d) (.app (.app whole (kSelector d)) (peelHasType d))⟩

private theorem extendSource (h : Positive.HasType g m t) (endCtx : List Positive.Ty) :
    Positive.HasType (g ++ endCtx) m t := by
  induction h with
  | var loc p => exact .var (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp loc).choose]) p
  | lam p _ ih => exact .lam p ih
  | app _ _ ih jh => exact .app ih jh
  | fold p _ ih => exact .fold p ih
  | unfold _ ih => exact .unfold ih

/-- The positive side uses the very same stream element for the captured
    variable and the argument of the stream constructor. No normality is required. -/
theorem sourceJoint (d : SimpleTy)
    (hp : Positive.HasType [] h (.arr (step d) (.arr (step d) a))) :
    Positive.HasType [] (supplied h) (.arr (d.embed.code d) a) := by
  have push : Q014Translation.Source d [d.embed] Term.kestrel (.arr .stream .stream) :=
    .lam (.fold (.lam (.var rfl)))
  have pop : Q014Translation.Source d [d.embed] peel (.arr .stream .stream) :=
    .lam (.app (.unfold (.var rfl)) (.var rfl))
  have val := Q014Translation.sourcePositive (show Q014Translation.Source d [d.embed] (.var 0) d.embed from .var rfl)
  exact .lam (Q001Basis.resultValid val) (.app (.app (extendSource hp [d.embed.code d])
    (Q014Translation.sourcePositive push)) (Q014Translation.sourcePositive pop))

theorem bothSystems (d : SimpleTy) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (.arr (step d) (.arr (step d) a))) :
    Positive.Typable (supplied h) ∧ Omega.Typable (supplied h) := by
  obtain ⟨_,_,typed⟩ := normalJoint d hn hp
  exact ⟨⟨[],_,by simp,sourceJoint d hp⟩,⟨[],[],_,by simp,Q043ConsumerSets.embed typed⟩⟩

/-- A normal ordinary joint client can have any simple result type.
    Its source typing may identify all four operation endpoints. -/
theorem ordinaryNormal (hn : Q029NormalSpine.Normal h)
    (ht : Q031FixedObserver.SimplyTyped [] h
      (.arr Q055PushPeel.endo (.arr Q055PushPeel.endo t))) :
    ∃ z, Proper [] z ∧ SystemF [] [] (supplied h) (.arr (element (.atom 0)) z) :=
  normalJoint (.atom 0) hn (Q055PushPeel.ordinarySource ht)

/-- The same Fω result can be pulled back through any positive number of safe
    linear or erasing contractions inside the original joint client. -/
theorem expandsFromNormal (steps : Relation.TransGen Q039LinearExpansion.Step h h')
    (hn : Q029NormalSpine.Normal h')
    (hp : Positive.HasType [] h (.arr (step d) (.arr (step d) a))) :
    ∃ t, Proper [] t ∧ HasType [] [] (supplied h) (.arr (element d) t) := by
  have preserve {g : List Positive.Ty} {b : Positive.Ty} {m n : Term} (st : Relation.TransGen Q039LinearExpansion.Step m n)
      (typed : Positive.HasType g m b) : Positive.HasType g n b := by
    induction st with
    | single st => exact Q039LinearExpansion.Source.reduction typed st.beta
    | tail _ st ih => exact Q039LinearExpansion.Source.reduction ih st.beta
  obtain ⟨t,pt,target⟩ := normalJoint d hn (preserve steps hp)
  exact ⟨t,pt,Q055PushPeel.expandedClient steps (Q043ConsumerSets.embed target)⟩

end Problem5.Work.Q107NormalJointClients
