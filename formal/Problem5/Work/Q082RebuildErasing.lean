import Problem5.Work.Q082RebuildValues
import Problem5.Work.Q078IdentityOriginal
import Problem5.Work.Q081InnerQuiet

namespace Problem5.Work.Q082RebuildErasing

open Omega Q043ConsumerSets
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex)
open Q062PrincipalGraph (Occ RawBounded embedSite)
open Q071Principal (Literal Vertex Edge Producer Call Selected Linked vertex)
open Q071ProducerEdges (FunctionalOn)
open Q072CanonicalCut (Laws)
open Q076Contraction (slot operand holeOcc atHole follow)
open Q078IdentityTyping (FirstInput identityScheme identityCaller identityAtScheme diagonalInput)

/-! A closed supplier whose head spine consists only of erasing redexes and ends
    in the literal identity.  The closed argument is retained in the certificate
    because the graph proof uses it to obtain a uniform target type. -/
inductive Erasing : Term → Prop where
  | identity : Erasing Term.identity
  | redex {w u : Term} : Erasing w → RawBounded 0 u → Erasing (.app (.lam w) u)

inductive IdentityAt : {w : Term} → Site w → Prop where
  | root : IdentityAt (.result : Site Term.identity)
  | redex {w u : Term} {s : Site w} : IdentityAt s →
      IdentityAt (.fn (.body s) : Site (.app (.lam w) u))

/-! Every original local annotation identifies an erasing redex's output with
    the output of its returned body. -/
theorem outputToIdentity {w : Term} (chain : Erasing w)
    {V : Type} {e : V → V → V → Prop} {prod use : V → Prop}
    {g : List V} {l : Site w → V}
    (laws : Laws e prod use g w l) (det : FunctionalOn e prod) :
    ∃ s, IdentityAt s ∧ l .result = l s := by
  induction chain generalizing g with
  | identity => exact ⟨.result, .root, rfl⟩
  | @redex w u inner closed ih =>
    have outputs := det laws.2.2.1.1 laws.2.2.1.2.1 laws.2.1
    obtain ⟨s, ident, eq⟩ := ih laws.2.2.1.2.2
    exact ⟨.fn (.body s), .redex ident, outputs.2.symm.trans eq⟩

theorem identityWitness {w : Term} {s : Site w} (ident : IdentityAt s)
    {V : Type} {e : V → V → V → Prop} {prod use : V → Prop}
    {g : List V} {l : Site w → V}
    (laws : Laws e prod use g w l) :
    prod (l s) ∧ ∃ a, e (l s) a a := by
  induction ident generalizing g with
  | root =>
    have eq : l .binder = l (.body .result) := Option.some.inj laws.2.2
    have edge := laws.2.1
    rw [← eq] at edge
    exact ⟨laws.1, ⟨l .binder, edge⟩⟩
  | @redex w u s ident ih =>
    exact ih laws.2.2.1.2.2

/-! Once each closed discarded argument has a uniform target typing, the whole
    erasing chain receives the same polymorphic identity scheme.  The explicit
    occurrence parameter lets the induction descend inside an arbitrary larger
    supplier without changing the literal term. -/
theorem chainTarget {W w : Term} (chain : Erasing w)
    (closedValue : ∀ {u}, Occ W u → RawBounded 0 u →
      ∃ t, (∀ d, Proper d t) ∧ ∀ {d g}, SystemF d g u t) :
    ∀ (_ : Occ W w) {d g}, SystemF d g w identityScheme := by
  induction chain with
  | identity =>
    intro part d g
    clear part
    exact identityAtScheme
  | @redex w u inner closed ih =>
    intro part d g
    obtain ⟨t, proper, typed⟩ := closedValue (follow part (.arg .here)) closed
    apply Q082RebuildValues.erasedRedexValue
      (body := fun {d} {g} => ih (follow part (.body (.fn .here))) (d := d) (g := g))
      (arg := fun {d} {g} => typed (d := d) (g := g))
      (pa := fun {d} => proper d)

/-! The identity occurrence gives a diagonal input at the supplier's result.
    The only class excluded from the producer set is the explicit outer redex
    head; `missesRedex` separates it from the operand child. -/
theorem erasingFirst (C : Context) (chain : Erasing W)
    (pos : Positive.HasType [] (C.fill (redex client W)) ty) :
    FirstInput (Edge (Literal (C.fill (redex client W))))
      (fun v => Producer (Literal (C.fill (redex client W))) v ∧
        v ≠ vertex (Literal (C.fill (redex client W))) (slot C (.fn .result)))
      (Call (Literal (C.fill (redex client W)))) (operand C client W) := by
  let M := C.fill (redex client W)
  let l := Literal M
  let p := holeOcc (redex client W) C
  let label : Site W → Vertex l := fun s => vertex l (slot C (.arg s))
  have old := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨g, localLaws⟩ := Q076Contraction.lawsInHole C old
  have supplierLaws : Laws (Edge l) (Producer l) (Call l) g W label := localLaws.2.2.2
  obtain ⟨s, ident, output⟩ := outputToIdentity chain supplierLaws
    (Q071Principal.deterministic l)
  obtain ⟨madeAt, diagonalAt⟩ := identityWitness ident supplierLaws
  have made : Producer l (label .result) := output.symm ▸ madeAt
  obtain ⟨a, diagonalAt⟩ := diagonalAt
  have diagonal : Edge l (label .result) a a := output.symm ▸ diagonalAt
  have distinct : label .result ≠ vertex l (slot C (.fn .result)) := by
    intro eq
    have head : vertex l (slot C (.fn .result)) = Q075RedexSites.redexHead p :=
      congrArg (vertex l) (Q076Contraction.atHole C (.fn .result)).symm
    have misses := (Q075RedexSites.missesRedex p localLaws.2.1).1
    apply misses
    exact eq.trans head
  change FirstInput (Edge l)
    (fun v => Producer l v ∧ v ≠ vertex l (slot C (.fn .result)))
    (Call l) (label .result)
  exact diagonalInput (prod := fun v => Producer l v ∧
      v ≠ vertex l (slot C (.fn .result)))
    (use := Call l) ⟨made, distinct⟩ diagonal
    (fun {v a b x y} (retained : Producer l v ∧
        v ≠ vertex l (slot C (.fn .result))) edgeOne edgeTwo =>
      Q071Principal.deterministic l retained.1 edgeOne edgeTwo)

private theorem rawWeaken {d : Nat} {m : Term} (bounded : RawBounded d m) :
    RawBounded (d + 1) m := by
  induction bounded with
  | var bound => exact .var (by omega)
  | lam body ih => exact .lam (by simpa [Nat.add_assoc] using ih)
  | app fn arg ihf ihu => exact .app ihf ihu

theorem erasingClosed {W : Term} (chain : Erasing W) : RawBounded 0 W := by
  induction chain with
  | identity => exact .lam (.var (by decide))
  | @redex w u inner closed ih =>
    exact .app (.lam (by simpa using (rawWeaken (d := 0) ih))) closed

/-! All surrounding clients can use a closed erasing supplier at the same
    literal term.  The no-link branch is the existing closed graph theorem;
    the linked branch supplies the identity package and its diagonal input. -/
theorem erasingOriginal (C : Context) (chain : Erasing W)
    (pos : Positive.HasType [] (C.fill (redex client W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client W)))
    (needed : Selected (C.fill (redex client W)) (operand C client W)) :
    ∃ out, Proper [] out ∧ SystemF [] [] (C.fill (redex client W)) out := by
  let M := C.fill (redex client W)
  let root : Occ M (.app (.lam client) W) := holeOcc (redex client W) C
  have yes : Selected M (vertex (Literal M) (embedSite (.arg root) .result)) := by
    simpa only [embedSite, root, atHole] using needed
  by_cases link : ∃ i j, Linked M i j
  · obtain ⟨i, j, edge⟩ := link
    have closedValue : ∀ {u}, Occ W u → RawBounded 0 u →
        ∃ t, (∀ d, Proper d t) ∧ ∀ {d g}, SystemF d g u t := by
      intro u part closed
      exact Q081InnerQuiet.closedInside pos two edge root yes part closed
    have value : ∀ {d g}, SystemF d g W identityScheme := by
      exact chainTarget chain closedValue (.here : Occ W W)
    exact Q078IdentityOriginal.supplierOriginal C pos two needed
      identityCaller value (erasingFirst C chain pos)
  · exact Q071Principal.closedNoLinks (Q062PrincipalGraph.rawBoundedOfPositive pos)
      (fun i j edge => link ⟨i, j, edge⟩)

end Problem5.Work.Q082RebuildErasing
