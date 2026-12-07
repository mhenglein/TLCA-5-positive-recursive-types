import Problem5.Target
import Problem5.Work.Q109Separation

/-!
# The 28-node separator

The declarations follow the argument in the accompanying paper. The names below
are natural numbers used only as binder names. `displayedCode` checks the
printed term against the term with binder indices in the original development.
-/
namespace Problem5.Paper

open Work
open Q006NormalAssignment (Subject)
open Q015Reduction (Good)
open Q109SharedDomain (WellSub)

/-- Expand the four expressions K, Lₐ, F and M from the paper. -/
def displayed : Subject :=
  let a := 0
  let x := 1
  let f := 2
  let r := 3
  let z := 4
  let g := 5
  let y := 6
  let push : Subject := .lam r (.lam z (.var r))
  let peel : Subject := .lam r (.app (.var r) (.var a))
  let twice : Subject := .app (.var g) (.app (.var g) (.var y))
  let callback : Subject := .lam g (.lam y (.app (.var g) (.lam z twice)))
  let client : Subject :=
    .lam f (.app (.app (.var f) peel) (.app (.app (.var f) push) (.var x)))
  .lam a (.lam x (.app client callback))

abbrev witness : Term := Q109Witness.witness

theorem displayedCode (env : List Nat) : displayed.code env = witness := rfl

theorem closed : Q001Basis.InScope 0 witness := Q109Witness.closed

theorem size : Q039LinearExpansion.nodes witness = 28 := rfl

/-- For R = μX.o → X, the empty term context assigns M the type o → R → R. -/
theorem positiveTyping :
    Positive.HasType [] witness (.arr Q055PushPeel.atom Q055PushPeel.step) :=
  Q109Witness.source

theorem namedPositive :
    Q007.Named.HasType [0] [] (displayed.code []) (.arr Q109Witness.namedAtom Q109Witness.namedEndo) :=
  Q109Witness.namedSource

/-- Some well-kinded substitution out of Δ makes G a type of this operand.
Each call to the same declaration is free to choose its own substitution. -/
def AtInstance (Δ : List Omega.Kind) (G : Omega.Ty) (operand : Term) : Prop :=
  ∃ Δ' Γ' σ, Good Δ' Γ' ∧ WellSub Δ Δ' σ ∧ Omega.HasType Δ' Γ' operand (G.subst σ)

private theorem instanceAtCall (origin : Q109SharedDomain.Origin Δ G Δ₀ T)
    (kindG : Omega.HasKind Δ G .star) (call : Q109CallbackOrigin.CallOrigin Δ₀ T operand) :
    AtInstance Δ G operand := by
  obtain ⟨Δ', Γ', _, _, _, good, _, ⟨_, well, elim⟩, ordered, arg⟩ := call
  obtain ⟨σ, wellσ, sameDomain⟩ := Q109SharedDomain.domainAt origin well elim ordered
  exact ⟨Δ', Γ', σ, good, wellσ, .conv arg sameDomain (Q001Basis.kindSub kindG wellσ)⟩

/-- One derivation of the supplied callback fixes G. Both operands must be
typable at instances of this G. The callback body is inspected under g : G. -/
theorem sharedDeclaration (typed : Omega.Typable witness) :
    ∃ Δ G Γ B, Omega.HasKind Δ G .star ∧ Good Δ (G :: Γ) ∧
      Omega.HasType Δ (G :: Γ) (.lam Q109UnequalGaps.gapBody) B ∧
      AtInstance Δ G Term.kestrel ∧ AtInstance Δ G (.lam (.app (.var 0) (.var 3))) := by
  obtain ⟨_, _, _, wellContext, term⟩ := typed
  have good : Good _ _ := fun _ A lookup => wellContext A (List.mem_of_getElem? lookup)
  -- Expose the two outer lambdas, then the application of the client to F.
  obtain ⟨_, _, _, _, _, goodA, atA, _⟩ := Q109SharedDomain.generic term good
  obtain ⟨_, _, _, _, _, goodX, atX, _⟩ := Q109SharedDomain.generic atA goodA
  obtain ⟨d, _, D, _, goodApp, client, callback⟩ := Q109CallbackOrigin.appInputs atX goodX rfl
  -- The argument F and the two occurrences of f share the type D.
  have clientBody := Q027NormalTest.lambdaBody client goodApp
  have clientGood := Q015Reduction.goodConsFull (Q012.resultKind callback) goodApp
  obtain ⟨peel, push⟩ :=
    Q109CallbackOrigin.sharedCallsAt d D Q109CallbackOrigin.viewId clientBody rfl clientGood
  obtain ⟨Δ, G, Γ, B, kindG, goodG, body, origin⟩ := Q109SharedDomain.generic callback goodApp
  exact ⟨Δ, G, Γ, B, kindG, goodG, body, instanceAtCall origin kindG push,
    instanceAtCall origin kindG peel⟩

/-- In any typed term, a variable used across gaps zero and one cannot accept
both the first projection and a one-argument application at independent instances. -/
theorem unequalGaps (kindG : Omega.HasKind Δ G .star) (body : Omega.HasType Δ Γ m B)
    (lookup : Γ[i]? = some G) (zero : Q109GapSpines.Gap i 0 m) (one : Q109GapSpines.Gap i 1 m)
    (push : AtInstance Δ G Term.kestrel) (peel : AtInstance Δ G (.lam (.app (.var 0) u))) : False := by
  obtain ⟨_, _, _, goodPush, wellPush, typedPush⟩ := push
  obtain ⟨_, _, _, goodPeel, wellPeel, typedPeel⟩ := peel
  exact Q109Separation.excludeGaps kindG body lookup zero one
    typedPush wellPush goodPush typedPeel wellPeel goodPeel

theorem noOmega : ¬ Omega.Typable witness := by
  intro typed
  obtain ⟨_, _, _, _, kindG, _, body, push, peel⟩ := sharedDeclaration typed
  obtain ⟨zero, one⟩ := Q109UnequalGaps.twoGaps
  exact unequalGaps kindG body (i := 0) rfl (.binder zero) (.binder one) push peel

/-- Quantify over all finite, well-formed named contexts and all result types. -/
theorem noNamedAssignment {Δ Γ T}
    (good : ∀ p ∈ Γ, Q006NormalAssignment.Kinding Δ p.2 .star) :
    ¬ Q006NormalAssignment.Assign Δ Γ displayed T := by
  intro assigned
  have typed := Q006NormalAssignment.typableCode assigned good
  rw [displayedCode] at typed
  exact noOmega typed

/-- Urzyczyn's existential question, using the same subject on both sides. -/
theorem separation : Target.Separation :=
  ⟨witness, ⟨[], _, by simp, positiveTyping⟩, noOmega⟩

end Problem5.Paper
