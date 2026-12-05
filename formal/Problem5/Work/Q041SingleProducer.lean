import Problem5.Work.Q038SourceSemantics
import Problem5.Work.Q012RoleGraph

namespace Problem5.Work.Q041SingleProducer

open Problem5
open Problem5.Positive
open Q001Basis
open Q038SourceSemantics
open Q012RoleGraph

/-! A one-producer certificate.

The value `r` is the semantic value returned by every literal lambda.  A
lambda therefore extends the value context by `input r`; its body and all
application positions remain unconstrained.  This is deliberately an
inductive interface rather than a quotient of values: a source derivation can
be checked against it occurrence by occurrence.
-/

def input (r : Value) : Value := fun p => ¬ r (push p false)

def output (r : Value) : Value := fun p => r (push p true)

theorem inputArrow (a b : Value) : input (arrow a b) = a := by
  classical
  funext p
  simp [input, arrow, push]

private theorem outputArrow (a b : Value) : output (arrow a b) = b := by
  funext p
  simp [output, arrow, push]

theorem inputNe (r : Value) : input r ≠ r := by
  intro same
  let left : Path := fun _ => false
  have prepend : push left false = left := by
    funext i
    cases i <;> rfl
  have point : (¬ r left) ↔ r left :=
    Iff.of_eq (by simpa only [input, prepend] using congrFun same left)
  exact (fun hn => hn (point.mp hn)) (fun yes => point.mpr yes yes)

inductive OneProducer (r : Value) : List Value → Term → Value → Prop where
  | var {g i a} : g[i]? = some a → OneProducer r g (.var i) a
  | lam {g b c} :
      OneProducer r (input r :: g) b c →
      r = arrow (input r) c →
      OneProducer r g (.lam b) r
  | app {g f u a b} :
      OneProducer r g f (arrow a b) →
      OneProducer r g u a →
      OneProducer r g (.app f u) b

theorem toEquations (h : OneProducer r g m a) : Equations g m a := by
  induction h with
  | var atI => exact atI
  | lam body eq ih => exact ⟨_, _, eq, ih⟩
  | app fn arg ihf ihu => exact ⟨_, ihf, ihu⟩

/-! Raw-site bridge used by source semantic extractions.  Unlike a manually
decoded `OneProducer` proof, this condition talks about the actual value at
every lambda result and binder site in `RawLaws`. -/

def UniformSites (r : Value) : (m : Term) → (Site m → Value) → Prop
  | .var _, _ => True
  | .lam b, v =>
      v .result = r ∧ UniformSites r b (fun q => v (.body q))
  | .app f u, v =>
      UniformSites r f (fun q => v (.fn q)) ∧
        UniformSites r u (fun q => v (.arg q))

theorem oneProducerOfRaw {r : Value} {g : List Value} {m : Term}
    {v : Site m → Value} (raw : RawLaws g m v) (uniform : UniformSites r m v) :
    OneProducer r g m (v .result) := by
  induction m generalizing g with
  | var i => exact .var raw
  | lam b ih =>
    rcases raw with ⟨eq, body⟩
    rcases uniform with ⟨result, uniformBody⟩
    have bodyProof := ih body uniformBody
    have resultEq : r = arrow (v .binder) (v (.body .result)) := by
      simpa [result] using eq
    have binderEq : v .binder = input r := by
      have children := congrArg input resultEq
      rw [inputArrow] at children
      exact children.symm
    rw [binderEq] at bodyProof
    rw [result, binderEq] at eq
    rw [result]
    exact .lam bodyProof eq
  | app f u ihf ihu =>
    rcases raw with ⟨eq, fn, arg⟩
    rcases uniform with ⟨uniformFn, uniformArg⟩
    have fnProof := ihf fn uniformFn
    have argProof := ihu arg uniformArg
    rw [eq] at fnProof
    exact .app fnProof argProof

def AllInput (r : Value) (g : List Value) : Prop :=
  ∀ a, a ∈ g → a = input r

theorem allInputCons (h : AllInput r g) : AllInput r (input r :: g) := by
  intro a mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl | mem
  · rfl
  · exact h a mem

inductive HeadNeutral : Term → Prop where
  | var (i : Nat) : HeadNeutral (.var i)
  | app {f u : Term} : HeadNeutral f → HeadNeutral (.app f u)

inductive HasLambda : Term → Prop where
  | here {b : Term} : HasLambda (.lam b)
  | left {f u : Term} : HasLambda f → HasLambda (.app f u)
  | right {f u : Term} : HasLambda u → HasLambda (.app f u)

theorem headNeutralOrLambda (m : Term) : HeadNeutral m ∨ HasLambda m := by
  induction m with
  | var i => exact .inl (.var i)
  | lam b => exact .inr .here
  | app f u ih =>
    rcases ih with hf | hf
    · exact .inl (.app hf)
    · exact .inr (.left hf)

/-! The head spine of a neutral term exposes only output edges. -/

noncomputable def edge (v : Value) : Option (Value × Value) :=
  by
    classical
    exact if h : ∃ a b, v = arrow a b then
      some (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else none

private theorem edgeSpec {v a b : Value} (h : v = arrow a b) :
    edge v = some (a, b) := by
  classical
  simp only [edge]
  split
  next hv =>
    have eqs : arrow (Classical.choose hv)
        (Classical.choose (Classical.choose_spec hv)) = arrow a b := by
      exact (Classical.choose_spec (Classical.choose_spec hv)).symm.trans h
    obtain ⟨ha, hb⟩ := arrowInj eqs
    exact congrArg some (Prod.ext ha hb)
  next hv => exact False.elim (hv ⟨a, b, h⟩)

private theorem edgeSound {v a b : Value} (h : edge v = some (a, b)) :
    v = arrow a b := by
  classical
  simp only [edge] at h
  split at h
  next hv =>
    have eqs : v = arrow (Classical.choose hv)
        (Classical.choose (Classical.choose_spec hv)) :=
      Classical.choose_spec (Classical.choose_spec hv)
    have pair : (Classical.choose hv,
        Classical.choose (Classical.choose_spec hv)) = (a, b) := by
      simpa using Option.some.inj h
    cases pair
    exact eqs
  next hv => simp at h

private theorem edgeFits : Fits edge (fun v : Value => v) := by
  intro v a b h
  exact edgeSound h

private theorem allInputGet {r : Value} {g : List Value} (all : AllInput r g)
    {i : Nat} {a : Value} (lookup : g[i]? = some a) : a = input r := by
  induction g generalizing i a with
  | nil => simp at lookup
  | cons x g ih =>
    cases i with
    | zero =>
      simp at lookup
      subst a
      exact all x (by simp)
    | succ i =>
      exact ih (fun z hz => all z (by simp [hz])) lookup

private theorem walkAppend {i j k : Value} {u v : List Bool}
    (first : Walk edge i u j) (second : Walk edge j v k) :
    Walk edge i (u ++ v) k := by
  induction first with
  | nil => exact second
  | input edge _ ih => simpa using .input edge (ih second)
  | output edge _ ih => simpa using .output edge (ih second)

private theorem replicateAppend (n : Nat) :
    List.replicate n true ++ [true] = List.replicate (n + 1) true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem oddInputPrefix (n : Nat) :
    oddInputs (false :: List.replicate n true) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, oddInputs] using ih

private theorem neutralWalk
    (h : OneProducer r g m c) (all : AllInput r g) (hn : HeadNeutral m) :
    ∃ k, Walk edge (input r) (List.replicate k true) c := by
  induction hn generalizing g c with
  | var i =>
    cases h with
    | var atI =>
      have eq : c = input r := allInputGet all atI
      exact ⟨0, by simpa [eq] using (Walk.nil : Walk edge (input r) [] (input r))⟩
  | @app f u hhead ih =>
    cases h with
    | @app _ _ _ _ _ fn arg =>
      obtain ⟨k, walk⟩ := ih fn all
      have outputStep (x : Value) : Walk edge (arrow x c) [true] c :=
        .output (l := x)
          (edgeSpec (v := arrow x c) (a := x) (b := c) rfl) .nil
      have appended := walkAppend walk (outputStep _)
      exact ⟨k + 1, by simpa [replicateAppend] using appended⟩

private theorem neutralBodyNe {r : Value} {g : List Value} {b : Term} {c : Value}
    (body : OneProducer r (input r :: g) b c)
    (eq : r = arrow (input r) c) (all : AllInput r g) (hn : HeadNeutral b) :
    c ≠ r := by
  intro same
  obtain ⟨k, walk⟩ := neutralWalk body (allInputCons all) hn
  have root : edge r = some (input r, r) := by
    apply edgeSpec
    simpa [same] using eq
  rw [same] at walk
  have closed : Walk edge r (false :: List.replicate k true) r :=
    .input root walk
  exact noOddCycle edgeFits closed (oddInputPrefix k)

private theorem findNeutral
    (h : OneProducer r g m a) (all : AllInput r g) (has : HasLambda m) :
    ∃ g' b c, AllInput r g' ∧
      OneProducer r g' (.lam b) r ∧
      OneProducer r (input r :: g') b c ∧ HeadNeutral b := by
  induction h with
  | var atI => cases has
  | lam body eq ih =>
    rcases headNeutralOrLambda _ with head | inner
    · exact ⟨_, _, _, all, .lam body eq, body, head⟩
    · exact ih (allInputCons all) inner
  | app fn arg ihf ihu =>
    cases has with
    | left has => exact ihf all has
    | right has => exact ihu all has

private theorem invertLam {r : Value} {g : List Value} {b : Term} {a : Value}
    (h : OneProducer r g (.lam b) a) :
    a = r ∧ ∃ c, OneProducer r (input r :: g) b c ∧
      r = arrow (input r) c := by
  cases h with
  | lam body eq => exact ⟨rfl, _, body, eq⟩

private theorem noLambdaArgument {r : Value} {g : List Value} {f u : Term} {b : Value}
    (h : OneProducer r g (.app f u) b)
    (hf : ∃ f', f = .lam f') (hu : ∃ u', u = .lam u') : False := by
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨u', rfl⟩ := hu
  cases h with
  | app fn arg =>
    have fnLam : OneProducer r g (.lam f') (arrow _ b) := fn
    have argLam : OneProducer r g (.lam u') _ := arg
    obtain ⟨fnResult, _⟩ := invertLam fnLam
    obtain ⟨argResult, _⟩ := invertLam argLam
    have bad : r = arrow r b := by
      calc
        r = arrow _ b := fnResult.symm
        _ = arrow r b := by rw [argResult]
    exact noInputLoop bad

def Good : Term → Prop
  | .var _ => True
  | .lam b => (∀ c, b ≠ .lam c) ∧ Good b
  | .app f u => Good f ∧ Good u ∧
      (∀ b c, f = .lam b → u ≠ .lam c)

private theorem bodyEqOfArrows {r d c c' : Value}
    (h : r = arrow d c) (h' : r = arrow d c') : c = c' := by
  exact (arrowInj (h.symm.trans h')).2

private theorem goodOfProducer {r : Value} {g : List Value} {m : Term} {a c : Value}
    (h : OneProducer r g m a) (all : AllInput r g)
    (sameBody : r = arrow (input r) c) (notSelf : c ≠ r) : Good m := by
  induction h generalizing c with
  | var atI => trivial
  | lam body eq ih =>
    have same : _ = c := bodyEqOfArrows eq sameBody
    constructor
    · intro b bad
      have bodyLam := bad ▸ body
      obtain ⟨result, _⟩ := invertLam bodyLam
      exact notSelf (same.symm.trans result)
    · exact ih (allInputCons all) sameBody notSelf
  | app fn arg ihf ihu =>
    refine ⟨ihf all sameBody notSelf, ihu all sameBody notSelf, ?_⟩
    intro b c' hf hu
    exact noLambdaArgument (.app fn arg) ⟨b, hf⟩ ⟨c', hu⟩

private theorem closedHasLambda {m : Term} (scope : InScope 0 m) : HasLambda m := by
  induction m with
  | var i => change i < 0 at scope; omega
  | lam b => exact .here
  | app f u ihf ihu =>
    exact .left (ihf scope.1) -- the right branch is unnecessary for existence

theorem oneProducerGood {r : Value} {m : Term} {a : Value}
    (scope : InScope 0 m) (h : OneProducer r [] m a) : Good m := by
  obtain ⟨g', b, c, all, hLam, _, head⟩ :=
    findNeutral h (by simp [AllInput]) (closedHasLambda scope)
  obtain ⟨_, ⟨c, body, sameBody⟩⟩ := invertLam hLam
  have notSelf := neutralBodyNe body sameBody all head
  exact goodOfProducer h (by simp [AllInput]) sameBody notSelf

def oneShape : Term → Shape
  | .lam _ => .arr .neverLam .neverLam
  | _ => .neverLam

private theorem replicateLookup {n i : Nat} (lt : i < n) :
    (List.replicate n Shape.neverLam)[i]? = some Shape.neverLam := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [List.replicate_succ] using ih (by omega)

private theorem oneShapeNonLam {m : Term} (no : ∀ b, m ≠ .lam b) :
    oneShape m = Shape.neverLam := by
  cases m with
  | var => rfl
  | app => rfl
  | lam b => exact False.elim (no b rfl)

private theorem annotatedOfGood {r : Value} {g : List Value} {m : Term} {a : Value}
    (h : OneProducer r g m a) (scope : InScope g.length m)
    (all : AllInput r g) (good : Good m) :
    Annotated (List.replicate g.length Shape.neverLam) m (oneShape m) := by
  induction h with
  | var atI =>
    apply Annotated.var
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atI
    exact replicateLookup lt
  | lam body eq ih =>
    have goodBody := good.2
    have bodyScope := scope
    have bodyProof := ih bodyScope (allInputCons all) goodBody
    have bodyShape := oneShapeNonLam good.1
    have bodyAnnotated := Annotated.indexedLam (a := Shape.neverLam) bodyProof
    rw [bodyShape] at bodyAnnotated
    simpa [oneShape, List.replicate_succ] using bodyAnnotated
  | @app g0 f0 u0 a0 b0 fn arg ihf ihu =>
    have fnGood := good.1
    have argGood := good.2.1
    have fnScope := scope.1
    have argScope := scope.2
    have fnProof := ihf fnScope all fnGood
    have argProof := ihu argScope all argGood
    rcases Classical.em (∃ b, f0 = .lam b) with fnLam | fnNotLam
    · obtain ⟨b, rfl⟩ := fnLam
      have noArg : ∀ c, u0 ≠ .lam c := fun c => good.2.2 b c rfl
      have argShape := oneShapeNonLam noArg
      simpa [oneShape, argShape] using
        (Annotated.indexedApp (a := Shape.neverLam) (b := Shape.neverLam)
          (by simpa [oneShape] using fnProof) (by simpa [argShape] using argProof))
    · have fnNot : ∀ b, f0 ≠ .lam b := fun b eq => fnNotLam ⟨b, eq⟩
      have fnShape := oneShapeNonLam fnNot
      simpa [oneShape, fnShape] using
        (Annotated.bottomApp (a := oneShape u0) (b := Shape.neverLam)
          (by simpa [fnShape] using fnProof) argProof)

theorem oneProducerAnnotated {r : Value} {m : Term} {a : Value}
    (scope : InScope 0 m) (h : OneProducer r [] m a) :
    Annotated [] m (oneShape m) := by
  exact annotatedOfGood h scope (by simp [AllInput]) (oneProducerGood scope h)

theorem oneProducerFomega {r : Value} {m : Term} {a : Value}
    (scope : InScope 0 m) (h : OneProducer r [] m a) : Omega.Typable m :=
  annotatedTypable (oneProducerAnnotated scope h)

private def bitValue : Value := fun p => p 0

private theorem bitInput : input bitValue = fun _ => True := by
  funext p
  simp [input, bitValue, push]

private theorem bitArrow : bitValue = arrow (input bitValue) (input bitValue) := by
  funext p
  cases bit : p 0 <;> simp [bitValue, input, arrow, push, bit]

theorem identityProducer :
    OneProducer bitValue [] Term.identity (bitValue) := by
  apply OneProducer.lam
  · exact .var rfl
  · exact bitArrow

theorem identityProducerFomega : Omega.Typable Term.identity :=
  oneProducerFomega (by change 0 < 1; decide) identityProducer

theorem nestedLambdaExcluded :
    ¬ ∃ (r a : Value), OneProducer r [] (.lam (.lam (.var 0))) a := by
  rintro ⟨r, a, h⟩
  have good := oneProducerGood (m := .lam (.lam (.var 0)))
    (by simp [InScope]) h
  exact good.1 _ rfl

end Problem5.Work.Q041SingleProducer
