import Problem5.Work.Q065VacuousPadding
import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q029NormalSpine
import Problem5.Work.Q020Spine

namespace Problem5.Work.Q066NormalProjection

open Omega Q043ConsumerSets
open Q001Basis (InScope)
open Q042SingleConsumer (spine)
open Q029NormalSpine (Normal)

def pTy : Ty := .all .star (.arr (.var 0) (.var 0))

/-! `reserve n` has n universally quantified argument slots and then the
    generic identity scheme `pTy`.  Each slot is quantified at its use. -/
def reserve : Nat → Ty
  | 0 => pTy
  | n+1 => .all .star (.arr (.var 0) ((reserve n).rename Nat.succ))

private theorem reserveRen (n : Nat) (r : Nat → Nat) :
    (reserve n).rename r = reserve n := by
  induction n generalizing r with
  | zero => simp [reserve, pTy, Ty.rename, upRen]
  | succ n ih => simp [reserve, Ty.rename, upRen, ih]

private theorem reserveSub (n : Nat) (s : Nat → Ty) :
    (reserve n).subst s = reserve n := by
  induction n generalizing s with
  | zero => simp [reserve, pTy, Ty.subst, liftSub]
  | succ n ih => simp [reserve, Ty.subst, liftSub, ih, reserveRen]

theorem reserveProper (n : Nat) : Proper d (reserve n) := by
  induction n generalizing d with
  | zero => exact .all (.arr (.var rfl) (.var rfl))
  | succ n ih => exact .all (.arr (.var rfl) (by simpa [reserveRen] using ih))

private theorem reservePop {n : Nat}
    (hf : SystemF d e f (reserve (n + 1)))
    (hu : SystemF d e u a) (arg : Proper d a) :
    SystemF d e (.app f u) (reserve n) := by
  have opened := SystemF.inst hf arg
  simpa [reserve, instantiate, Ty.subst, reserveRen, reserveSub, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using opened.app hu

def projection : Nat → Term
  | 0 => Term.identity
  | n+1 => .lam (projection n)

private theorem identityTyping : SystemF d e Term.identity pTy := by
  apply SystemF.gen
  apply SystemF.lam (.var rfl)
  exact .var rfl (.var rfl)

theorem projectionTyping (n : Nat) :
    SystemF d e (projection n) (reserve n) := by
  induction n generalizing d e with
  | zero => exact identityTyping
  | succ n ih =>
      apply SystemF.gen
      apply SystemF.lam (.var rfl)
      simpa [reserve, reserveRen] using
        (ih (d := .star :: d) (e := .var 0 :: e.map (Ty.rename Nat.succ)))

def uniformCtx (n depth : Nat) : List Ty := List.replicate depth (reserve n)

def Neutral : Term → Prop
  | .var _ => True
  | .lam _ => False
  | .app f _ => Neutral f

def headArity : Term → Nat
  | .var _ => 0
  | .lam _ => 0
  | .app f _ => headArity f + 1

def maxSpine : Term → Nat
  | .var _ => 0
  | .lam b => maxSpine b
  | .app f u => max (headArity f + 1) (max (maxSpine f) (maxSpine u))

private theorem headLeMax (m : Term) : headArity m ≤ maxSpine m := by
  cases m with
  | var => simp [headArity, maxSpine]
  | lam b => simp [headArity, maxSpine]
  | app f u =>
      simp [headArity, maxSpine]
      omega

private theorem maxSubLeft {f u : Term} :
    maxSpine f ≤ maxSpine (.app f u) := by
  simp [maxSpine]
  omega

private theorem maxSubRight {f u : Term} :
    maxSpine u ≤ maxSpine (.app f u) := by
  simp [maxSpine]
  omega

private theorem headSuccLeMax {f u : Term} :
    headArity f + 1 ≤ maxSpine (.app f u) := by
  simp [maxSpine]
  omega

private theorem neutralOfNormal {m : Term} (hn : Normal m)
    (notLam : ∀ b, m ≠ .lam b) : Neutral m := by
  cases m with
  | var => trivial
  | lam b => exact False.elim (notLam b rfl)
  | app f u =>
      change Normal f ∧ Normal u ∧ (∀ b, f ≠ .lam b) at hn
      have hnf : Normal f := hn.1
      have nof : ∀ b, f ≠ .lam b := hn.2.2
      exact neutralOfNormal (m := f) hnf nof

/-! A certificate is either a lambda, a variable, or an application whose head
    has one reserve slot left.  Keeping the three cases in one inductive avoids
    a non-structural mutual recursion in the typing replay theorem. -/
inductive Built (n : Nat) (d : List Kind) : List Ty → Term → Ty → Prop where
  | var {i : Nat} :
      g[i]? = some (reserve n) → Built n d g (.var i) (reserve n)
  | lam {a b : Ty} {m : Term} :
      Proper d a → Built n d (a :: g) m b →
      Built n d g (.lam m) (.arr a b)
  | appSucc {r : Nat} {f u : Term} {a : Ty} :
      Built n d g f (reserve (r + 1)) → Built n d g u a → Proper d a →
      Built n d g (.app f u) (reserve r)

theorem builtTyping (h : Built n d g m t) :
    SystemF d g m t := by
  induction h with
  | var loc => exact .var loc (reserveProper n)
  | lam proper _ ih => exact .lam proper ih
  | appSucc fn _ _ ihf ihu => exact reservePop ihf ihu (by assumption)

theorem builtProper (h : Built n d g m t) : Proper d t := by
  induction h with
  | var => exact reserveProper n
  | lam proper _ ih => exact .arr proper ih
  | appSucc => exact reserveProper _

private theorem replicateLookup {a : Ty} {depth i : Nat} (hi : i < depth) :
    (List.replicate depth a)[i]? = some a := by
  induction depth generalizing i with
  | zero => omega
  | succ depth ih =>
      cases i with
      | zero => rfl
      | succ i =>
          change (List.replicate depth a)[i]? = some a
          exact ih (by omega)

private theorem uniformCtxSucc (n depth : Nat) :
    uniformCtx n (depth + 1) = reserve n :: uniformCtx n depth := by
  change List.replicate (depth + 1) (reserve n) =
    reserve n :: List.replicate depth (reserve n)
  rfl

/-! Every normal term can use the same reserve scheme for all bound variables.
    A neutral head consumes one reserve slot at a time; the existential result
    of a normal term is whatever remains after its finite head spine. -/
mutual
  theorem buildNormal
      (hn : Normal m) (sc : InScope depth m) (bound : maxSpine m ≤ n) :
      ∃ t, Built n d (uniformCtx n depth) m t := by
    cases m with
    | var i =>
        have loc : (uniformCtx n depth)[i]? = some (reserve n) :=
          replicateLookup sc
        exact ⟨reserve n, .var loc⟩
    | lam b =>
        obtain ⟨t, hb⟩ := buildNormal (m := b) hn sc bound
        refine ⟨.arr (reserve n) t, .lam (reserveProper n) ?_⟩
        change Built n d (reserve n :: uniformCtx n depth) b t
        rw [uniformCtxSucc] at hb
        exact hb
    | app f u =>
        have hnf : Normal f := hn.1
        have hnu : Normal u := hn.2.1
        have noLam : ∀ b, f ≠ .lam b := hn.2.2
        have hneutral : Neutral f := neutralOfNormal hnf noLam
        have hfMax : maxSpine f ≤ n :=
          by
            have h := maxSubLeft (f := f) (u := u)
            omega
        have huMax : maxSpine u ≤ n :=
          by
            have h := maxSubRight (f := f) (u := u)
            omega
        have hf := buildNeutral (d := d) (n := n) (depth := depth) (m := f)
          hnf hneutral sc.1
          (by
            have h := headLeMax f
            omega) hfMax
        obtain ⟨a, hu⟩ := buildNormal (d := d) (n := n) (depth := depth) (m := u)
          hnu sc.2 huMax
        have headBound : headArity f + 1 ≤ n :=
          by
            have h := headSuccLeMax (f := f) (u := u)
            omega
        have fnEq : n - headArity f = (n - headArity (.app f u)) + 1 := by
          simp [headArity]
          omega
        rw [fnEq] at hf
        exact ⟨_, .appSucc hf hu (builtProper hu)⟩
  theorem buildNeutral
      (hn : Normal m) (hneutral : Neutral m) (sc : InScope depth m)
      (bound : headArity m ≤ n) (maxBound : maxSpine m ≤ n) :
      Built n d (uniformCtx n depth) m (reserve (n - headArity m)) := by
    cases m with
    | var i =>
        have loc : (uniformCtx n depth)[i]? = some (reserve n) :=
          replicateLookup sc
        simpa [headArity] using (Built.var loc)
    | lam b => exact False.elim hneutral
    | app f u =>
        have hnf : Normal f := hn.1
        have hnu : Normal u := hn.2.1
        have hargScope : InScope depth u := sc.2
        obtain ⟨a, hu⟩ := buildNormal (d := d) (n := n) (depth := depth) (m := u)
          hnu hargScope
          (by
            have h := maxSubRight (f := f) (u := u)
            omega)
        have hfMax : maxSpine f ≤ n := by
          have h := maxSubLeft (f := f) (u := u)
          omega
        have hf := buildNeutral (d := d) (n := n) (depth := depth) (m := f)
          hnf hneutral sc.1
          (by
            have h := headLeMax f
            omega) hfMax
        have argProper : Proper d a := builtProper hu
        have headBound : headArity f + 1 ≤ n :=
          by
            have h := headSuccLeMax (f := f) (u := u)
            omega
        have fnEq : n - headArity f = (n - headArity (.app f u)) + 1 := by
          simp [headArity]
          omega
        rw [fnEq] at hf
        exact .appSucc hf hu argProper
end

private theorem projectionScopeAt (n depth : Nat) :
    InScope depth (projection n) := by
  induction n generalizing depth with
  | zero => simp [projection, Term.identity, InScope]
  | succ n ih => simpa [projection, InScope] using ih (depth + 1)

theorem projectionScope (n : Nat) : InScope 0 (projection n) :=
  projectionScopeAt n 0

private theorem projectionLeading (n : Nat) :
    Q020Spine.leadingLambdas (projection n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [projection, Q020Spine.leadingLambdas, ih]

theorem projectionNotP {n : Nat} (large : 1 ≤ n) :
    ¬Omega.HasType [] [] (projection n) pTy := by
  intro typed
  have normal : Q020Spine.BetaNormal pTy := by
    exact .all (.arr .var .var)
  have bound := Q020Spine.leadingLambdaBoundAt typed normal
  rw [projectionLeading] at bound
  simp [pTy, Q020Spine.arrowSpine] at bound
  omega

theorem projectionNotPSystemF {n : Nat} (large : 1 ≤ n) :
    ¬SystemF [] [] (projection n) pTy := by
  intro typed
  exact projectionNotP large (Q043ConsumerSets.embed typed)

private theorem closedNormalLam (m : Term) (sc : InScope 0 m) (hn : Normal m) :
    ∃ b, m = .lam b := by
  induction m with
  | var => exact False.elim (Nat.not_lt_zero _ sc)
  | lam b => exact ⟨b, rfl⟩
  | app f u ihf ihu =>
      obtain ⟨b, eq⟩ := ihf sc.1 hn.1
      exact False.elim (hn.2.2 b eq)

/-- Every closed beta-normal lambda can accept the closed projection reserve.
    The result is existential; no type is imposed on the operator's output. -/
theorem normalOperatorAccepts
    (b : Term) (sc : InScope 1 b) (hn : Normal (.lam b))
    (n : Nat) (bound : maxSpine b ≤ n) :
    ∃ t, Proper [] t ∧
      SystemF [] [] (.lam b) (.arr (reserve n) t) ∧
      SystemF [] [] (.app (.lam b) (projection n)) t := by
  change Normal b at hn
  obtain ⟨t, hb⟩ := buildNormal (d := []) (n := n) (depth := 1) (m := b)
    hn sc bound
  have body : SystemF [] [reserve n] b t := by
    simpa [uniformCtx] using (builtTyping hb)
  have op : SystemF [] [] (.lam b) (.arr (reserve n) t) :=
    .lam (reserveProper n) body
  exact ⟨t, builtProper hb, op, .app op (projectionTyping n)⟩

/-- Closed normal operators are lambdas, so the previous theorem applies to a
    closed subject directly. -/
theorem closedNormalOperatorAccepts
    (m : Term) (sc : InScope 0 m) (hn : Normal m)
    (n : Nat) (bound : maxSpine m ≤ n) :
    ∃ t, Proper [] t ∧
      SystemF [] [] m (.arr (reserve n) t) ∧
      SystemF [] [] (.app m (projection n)) t := by
  obtain ⟨b, rfl⟩ := closedNormalLam m sc hn
  apply normalOperatorAccepts b sc hn n
  simpa [maxSpine] using bound

/-- No closed normal operator can force the generic identity at every Fω input.
    The actual accepted operand is a closed projection and is already a lambda. -/
theorem normalCannotForceGeneric (sc : InScope 0 h) (hn : Normal h) :
    ¬ Q065VacuousPadding.Forces h Q017CommonArrows.P := by
  let n := maxSpine h
  obtain ⟨t,_,_,applied⟩ := closedNormalOperatorAccepts h sc hn (n+1) (Nat.le_succ _)
  intro force
  exact Q065VacuousPadding.noLambdaOperand sc (projectionScope (n+1))
    (body := projection n) .refl force ⟨[],[],t,by simp,Q043ConsumerSets.embed applied⟩

end Problem5.Work.Q066NormalProjection
