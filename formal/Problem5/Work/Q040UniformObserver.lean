import Problem5.Work.Q038SourceSemantics
import Problem5.Work.Q040UniformShape

namespace Problem5.Work.Q040UniformObserver

open Q038SourceSemantics Q001Basis Q016Identity Q031FixedObserver Q037UniversalObserver
open Q027NormalTest (encode)

-- Semantic children are determined by the value of an arrow.
def input (r : Value) : Value := fun p => ¬r (push p false)
def output (r : Value) : Value := fun p => r (push p true)

private theorem inputArrow (a b : Value) : input (arrow a b) = a := by
  classical
  funext p
  simp [input, arrow, push]

private theorem outputArrow (a b : Value) : output (arrow a b) = b := by
  funext p
  simp [output, arrow, push]

theorem inputNe (r : Value) : input r ≠ r := by
  intro same
  let left : Path := fun _ => false
  have prepend : push left false = left := by funext i; cases i <;> rfl
  have point : (¬r left) ↔ r left := Iff.of_eq (by simpa only [input,prepend] using congrFun same left)
  exact (fun hn => hn (point.mp hn)) (fun yes => point.mpr yes yes)

private theorem identityValue (h : Equations g Term.identity v) : ∃ a, v = arrow a a := by
  obtain ⟨a,b,eq,hb⟩ := h
  have ab : a = b := Option.some.inj hb
  exact ⟨a, ab ▸ eq⟩

private theorem lambdaValue (h : Equations g (.lam m) (arrow a b)) :
    Equations (a :: g) m b := by
  obtain ⟨x,y,eq,hb⟩ := h
  obtain ⟨rfl,rfl⟩ := arrowInj eq
  exact hb

private theorem headMarkers (h : Equations g (feed 2 (codeHead m)) v) :
    ∃ r f, Equations (arrow f f :: arrow r r :: g) (encode 1 0 m) v := by
  obtain ⟨atApp, h1, idApp⟩ := h
  obtain ⟨atLam, hh, idLam⟩ := h1
  obtain ⟨r,rfl⟩ := identityValue idLam
  obtain ⟨f,rfl⟩ := identityValue idApp
  exact ⟨r,f,lambdaValue (lambdaValue hh)⟩

private abbrev context (n : Nat) (r f : Value) (g : List Value) :=
  List.replicate n (input r) ++ arrow f f :: arrow r r :: g

theorem uniformLabels (m : Term) (sc : InScope n m) (r f : Value) (g : List Value)
    (h : Equations (context n r f g) (encode (n+1) n m) v)
    : Q040UniformShape.Uniform r f (input r) (output r) (input f) (output f) m v := by
  induction m generalizing n v with
  | var i =>
    have hi : i < n := sc
    have eq : input r = v := by simpa [encode,Equations,context,List.getElem?_append,hi] using h
    exact eq ▸ Q040UniformShape.Uniform.var i
  | lam b ih =>
    obtain ⟨a,hm,hb⟩ := h
    have both : arrow r r = arrow a v := by
      simpa [encode,Equations,context,List.getElem?_append] using hm
    obtain ⟨rfl,rfl⟩ := arrowInj both
    obtain ⟨d,c,eq,sub⟩ := hb
    have dom : input r = d := by rw [eq,inputArrow]
    have cod : output r = c := by rw [eq,outputArrow]
    rw [← dom, ← cod] at sub
    exact .lam (ih sc (by simpa [context,List.replicate_succ] using sub))
  | app fn u hf hu =>
    obtain ⟨a,⟨s,hm,called⟩,arg⟩ := h
    have both : arrow f f = arrow s (arrow a v) := by
      simpa [encode,Equations,context,List.getElem?_append] using hm
    obtain ⟨same,eq⟩ := arrowInj both
    have dom : input f = a := by rw [eq,inputArrow]
    have cod : output f = v := by rw [eq,outputArrow]
    rw [← same] at called
    rw [← dom] at arg
    exact cod ▸ Q040UniformShape.Uniform.app (hf sc.1 called) (hu sc.2 arg)

theorem sourceMarkers (sc : InScope 0 m) (typed : Positive.HasType g (subject m) a) :
    ∃ r f g' v, Equations (context 0 r f g') (encode 1 0 m) v := by
  have keep {x y : Term} (red : Steps x y) (h : Positive.HasType g x a) :
      Positive.HasType g y a := by
    induction red with
    | refl => exact h
    | next s _ ih => exact ih (Q036MarkerRemoval.Source.betaPreserves h s)
  have original := keep (suppliesHelpers sc) typed
  obtain ⟨r,f,he⟩ := headMarkers (sourceEquations original (fun _ _ => False))
  exact ⟨r,f,_,_,he⟩

private abbrev bot : Omega.Ty := .all .star (.var 0)
private theorem botKind : Omega.HasKind d bot .star := .all (.var rfl)

-- Every neutral in a normal term has a variable head, whose bottom declaration can
-- be instantiated independently. A lambda only needs one synthesized body type.
private theorem normalTyping (m : Term) (sc : InScope n m) (hn : Q027NormalTest.Normal m) :
    (∃ a, Omega.HasType [] (List.replicate n bot) m a) ∧
    ((∀ b, m ≠ .lam b) → ∀ t, Omega.HasKind [] t .star →
      Omega.HasType [] (List.replicate n bot) m t) := by
  induction m generalizing n with
  | var i =>
    have index : i < n := sc
    have entry : (List.replicate n bot)[i]? = some bot := by simp [index]
    have hv := Omega.HasType.var (d := []) entry botKind
    exact ⟨⟨bot,hv⟩,fun _ _ k => Omega.HasType.inst hv k⟩
  | lam b ih =>
    obtain ⟨⟨a,body⟩,_⟩ := ih sc (fun _ s => hn _ (.lam s))
    exact ⟨⟨_,.lam botKind (by simpa [List.replicate_succ] using body)⟩,
      fun impossible => False.elim (impossible _ rfl)⟩
  | app f u hf hu =>
    have neutral : ∀ b, f ≠ .lam b := by rintro b rfl; exact hn _ .root
    obtain ⟨_,flex⟩ := hf sc.1 (fun _ s => hn _ (.left s))
    obtain ⟨⟨a,arg⟩,_⟩ := hu sc.2 (fun _ s => hn _ (.right s))
    have any (t : Omega.Ty) (kt : Omega.HasKind [] t .star) :
        Omega.HasType [] (List.replicate n bot) (.app f u) t :=
      .app (flex neutral (.arr a t) (.arr (Q012.resultKind arg) kt)) arg
    exact ⟨⟨bot,any bot botKind⟩,fun _ => any⟩

private def targetType : Q014Translation.SimpleTy → Omega.Ty
  | .atom _ => bot
  | .arr a b => .arr (targetType a) (targetType b)

private theorem proper (a : Q014Translation.SimpleTy) : Omega.HasKind [] (targetType a) .star := by
  induction a with
  | atom => exact botKind
  | arr _ _ ha hb => exact .arr ha hb

private theorem simpleTyping (h : SimplyTyped g m t) :
    Omega.HasType [] (g.map targetType) m (targetType t) := by
  induction h with
  | var loc => exact .var (by simp [loc]) (proper _)
  | lam _ ih => exact .lam (proper _) ih
  | app _ _ hf hu => exact .app hf hu

theorem typingOfDichotomy (sc : InScope 0 m)
    (either : Q027NormalTest.Normal m ∨ ∃ j, SimplyTyped [] m j) : Omega.Typable m := by
  rcases either with normal | ⟨t,ht⟩
  · obtain ⟨a, hm⟩ := (normalTyping m sc normal).1
    exact ⟨[], [], a, by simp, hm⟩
  · exact ⟨[], [], _, by simp, simpleTyping ht⟩

/-- A positive typing of this closed encoded application forces a restriction on M itself. -/
theorem normalOrSimple (sc : InScope 0 m) (source : Positive.HasType g (subject m) a) :
    Q027NormalTest.Normal m ∨ ∃ j, SimplyTyped [] m j := by
  obtain ⟨r,f,e,v,sem⟩ := sourceMarkers sc source
  have labelled := uniformLabels m sc r f e sem
  exact Q040UniformShape.dichotomy sc labelled (fun eq => eq ▸ ⟨rfl,rfl⟩) (inputNe r)

/-- Every source-positive instance of the uniform encoding has an unrestricted target typing. -/
theorem inclusion (sc : InScope 0 m) (source : Positive.Typable (subject m)) :
    Omega.Typable (subject m) := by
  obtain ⟨_,_,_,derivation⟩ := source
  exact (typableIff sc).mpr (typingOfDichotomy sc (normalOrSimple sc derivation))

theorem outsideEncoding (sc : InScope 0 m) :
    ¬ (Positive.Typable (subject m) ∧ ¬Omega.Typable (subject m)) :=
  fun ⟨yes,no⟩ => no (inclusion sc yes)

end Problem5.Work.Q040UniformObserver
