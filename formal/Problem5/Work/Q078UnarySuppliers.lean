import Problem5.Work.Q078IdentityOriginal
import Problem5.Work.Q078UnaryPackage
import Problem5.Work.Q068NormalSupplierUse
import Problem5.Work.Q068Shape
import Problem5.Work.Q076Contraction

namespace Problem5.Work.Q078UnarySuppliers

open Omega Q043ConsumerSets Q068NormalSupplier
open Q066NormalProjection (maxSpine headArity)
open Q062PrincipalGraph (RawBounded)
open Q071Principal (Literal Vertex vertex Edge Call Producer Selected Linked)
open Q071ProducerEdges (Need ConflictAt Through)
open Q072CanonicalCut (Laws)
open Q076Contraction (operand slot)
open Q039LinearExpansion (Context redex)
open Q048OpenTails (packageTy)

/-- The parameter is the head of the unary supplier's body, with any number of operands. -/
inductive HeadZero : Term → Prop where
  | var : HeadZero (.var 0)
  | app : HeadZero f → HeadZero (.app f u)

private theorem headProperties (h : HeadZero b) : headIndex b = 0 ∧ ∀ u, b ≠ .lam u := by
  induction h with
  | var => exact ⟨rfl,fun _ h => by cases h⟩
  | app _ ih => exact ⟨ih.1,fun _ h => by cases h⟩

/-- Every closed normal term with exactly one initial lambda has this head. -/
theorem headZeroOfUnary (norm : Q029NormalSpine.Normal b) (scope : Q001Basis.InScope 1 b)
    (neutral : ∀ u, b ≠ .lam u) : HeadZero b := by
  induction b with
  | var i =>
    change i < 1 at scope
    have z : i = 0 := by omega
    exact z ▸ HeadZero.var
  | lam b _ => exact (neutral _ rfl).elim
  | app f u ih _ => exact .app (ih norm.1 scope.1 norm.2.2)

/-- One constructor-polymorphic declaration for every closed normal unary supplier of this form. -/
theorem declared (norm : Q029NormalSpine.Normal b) (head : HeadZero b) (scope : Q001Basis.InScope 1 b) :
    HasType d [] (.lam b) (scheme (maxSpine b) (headArity b) 0 1 []) := by
  obtain ⟨atZero,neutral⟩ := headProperties head
  simpa [Q001Basis.closeTerm,atZero] using
    (supplierScheme (d := d) norm neutral scope (Nat.le_refl _))

/-- A variable or term carrying the shared declaration can take a package of any rank. -/
theorem callAtRank (hf : HasType d g f (scheme D m 0 1 []))
    (hu : HasType d g u (packageTy r)) :
    HasType d g (.app f u) (packageTy ((D-m)+(r-D))) := by
  apply Q068NormalSupplierUse.applyPackages [(r,u)] (j := 0) (by change 0 < 1; decide) hf
  rintro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact hu

private theorem leftmostSelected {S : V → Prop} (head : HeadZero b)
    {l : Q038SourceSemantics.Site b → V} (laws : Laws e prod use (v :: g) b l)
    (called : ∀ {x}, use x → S x) (sel : S (l .result)) : S v := by
  induction head with
  | var =>
    have eq : some v = some (l .result) := laws
    rwa [Option.some.inj eq]
  | app _ ih => exact ih laws.2.2.1 (called laws.1)

/-- The direct link actually points into this shared supplier. Its first input cannot
    reach any conflict along outputs. This is the graph premise for a reusable package. -/
theorem inputHasNoReachableConflict (C : Context) (head : HeadZero b)
    (pos : Positive.HasType [] (C.fill (redex body (.lam b))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex body (.lam b))))
    (yes : Selected (C.fill (redex body (.lam b))) (operand C body (.lam b))) :
    let M := C.fill (redex body (.lam b))
    let label := vertex (Literal M)
    let p := label (slot C (.fn .result))
    let q := operand C body (.lam b)
    let a := label (slot C (.arg .binder))
    Linked M p q ∧ Selected M a ∧
    ∀ {z t u}, ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) z t u →
      ¬ Through (Edge (Literal M)) (Producer (Literal M)) (Selected M) a z := by
  let M := C.fill (redex body (.lam b))
  let l := vertex (Literal M)
  have old := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨g,localRules⟩ := Q076Contraction.lawsInHole C old
  have hP := localRules.2.2.1
  have hQ := localRules.2.2.2
  have qBody := Need.result yes hQ.1 hQ.2.1
  have input := leftmostSelected head hQ.2.2 Need.call qBody
  have badP : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M)
      (l (slot C (.fn .result))) (operand C body (.lam b)) (l (slot C .result)) :=
    ⟨hP.1,.call localRules.1,localRules.2.1,yes⟩
  have badQ : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M)
      (operand C body (.lam b)) (l (slot C (.arg .binder))) (l (slot C (.arg (.body .result)))) :=
    ⟨hQ.1,yes,hQ.2.1,input⟩
  have link : Linked M (l (slot C (.fn .result))) (operand C body (.lam b)) :=
    ⟨_,_,_,_,badP,badQ,.refl⟩
  refine ⟨link,input,?_⟩
  intro z t u bad reach
  have back : Linked M (operand C body (.lam b)) z := ⟨_,_,_,_,badQ,bad,reach⟩
  have orient := Q068Shape.onlyDirection pos two link
  exact orient.1 ((orient.2 _ _).mp back).1.symm

/-- For every two-level assignment on the retained producers, any selected use of this
    shared supplier gets a selected low first input. This permits arbitrary raw clients. -/
theorem firstInput (C : Context) (head : HeadZero b)
    (pos : Positive.HasType [] (C.fill (redex body (.lam b))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex body (.lam b))))
    (yes : Selected (C.fill (redex body (.lam b))) (operand C body (.lam b))) :
    let M := C.fill (redex body (.lam b))
    Q078IdentityTyping.FirstInput (Edge (Literal M))
      (fun v => Producer (Literal M) v ∧ v ≠ vertex (Literal M) (slot C (.fn .result)))
      (Call (Literal M)) (operand C body (.lam b)) := by
  let M := C.fill (redex body (.lam b))
  let q := operand C body (.lam b)
  have edge := (inputHasNoReachableConflict C head pos two yes).1
  have apart := (Q068Shape.onlyDirection pos two edge).1.symm
  have old := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨g,localRules⟩ := Q076Contraction.lawsInHole C old
  have supplier := localRules.2.2.2
  have made : Producer (Literal M) q ∧ q ≠ vertex (Literal M) (slot C (.fn .result)) := ⟨supplier.1,apart⟩
  dsimp only
  apply Q078IdentityTyping.firstInputOfSelected (q := q) made supplier.2.1
    (fun retained => Q071Principal.deterministic _ retained.1)
  intro S L rules sq
  exact leftmostSelected head supplier.2.2 rules.called (rules.body made sq supplier.2.1)

/-- Every closed normal supplier with exactly one leading lambda can be shared
    by an arbitrary client, with bare, nested or repeated uses in any surrounding context. -/
theorem unaryOriginal (C : Context) (norm : Q029NormalSpine.Normal b) (scope : Q001Basis.InScope 1 b)
    (neutral : ∀ u, b ≠ .lam u) (pos : Positive.HasType [] (C.fill (redex body (.lam b))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex body (.lam b))))
    (yes : Selected (C.fill (redex body (.lam b))) (operand C body (.lam b))) :
    ∃ t, Proper [] t ∧ SystemF [] [] (C.fill (redex body (.lam b))) t := by
  obtain ⟨_,scheme,value⟩ := Q078UnaryPackage.unaryPackage norm scope neutral
  exact Q078IdentityOriginal.supplierOriginal C pos two yes scheme value
    (firstInput C (headZeroOfUnary norm scope neutral) pos two yes)

end Problem5.Work.Q078UnarySuppliers
