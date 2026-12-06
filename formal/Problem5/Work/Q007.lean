import Problem5.Positive

namespace Problem5.Work.Q007

open Problem5
open Problem5.Positive

/-!
# Q007: a named source interface and its de Bruijn bridge

TLCA5, p. 1, presents positive recursive assignment with named `p` binders
and the two local rules

```text
Gamma |- M : tau[p := mu p.tau]       Gamma |- M : mu p.tau
Gamma |- M : mu p.tau                 Gamma |- M : tau[p := mu p.tau].
```

The paper does not specify an alpha-conversion convention for those names.
The named interface below therefore uses the standard alpha-normal form in
which every recursive binder is fresh for its surrounding finite context.
It is not a copy of `Positive.HasType`: named variables and named binders are
translated by the `Naming` relation, and the variance proof is independent of
the typing derivation.

The source term itself remains the repository's raw de Bruijn term.  This is
safe for the source question because terms are identified up to renaming of
bound variables; the remaining named-type convention is stated explicitly.
The final declarations record the exact additional alpha/substitution lemma
needed to turn this interface into a full paper-level named presentation.
-/

namespace Named

inductive Ty where
  | var (name : Nat)
  | arr (dom cod : Ty)
  | mu (name : Nat) (body : Ty)
  deriving DecidableEq, Repr

def sameSign (name : Nat) (positive : Bool) : Ty → Bool
  | .var other => if name = other then positive else true
  | .arr a b => sameSign name (!positive) a && sameSign name positive b
  | .mu binder body => if name = binder then true else sameSign name positive body

def valid : Ty → Bool
  | .var _ => true
  | .arr a b => valid a && valid b
  | .mu name body => valid body && sameSign name true body

/-! `Scoped` describes the ordinary named-variable convention.  `Naming`
adds the alpha-normal-form condition that a new recursive binder is fresh for
the surrounding context. -/
def Scoped (env : List Nat) : Ty → Prop
  | .var name => name ∈ env
  | .arr a b => Scoped env a ∧ Scoped env b
  | .mu name body => Scoped (name :: env) body

def indexOf (name : Nat) : List Nat → Nat
  | [] => 0
  | head :: tail => if name = head then 0 else indexOf name tail + 1

private theorem indexOf_injective
    {env : List Nat} (nodup : env.Nodup)
    {x y : Nat} (hx : x ∈ env) (hy : y ∈ env)
    (same : indexOf x env = indexOf y env) : x = y := by
  induction env with
  | nil => simp at hx
  | cons head tail ih =>
      simp only [List.mem_cons] at hx hy
      by_cases ex : x = head
      · by_cases ey : y = head
        · exact ex.trans ey.symm
        · subst x
          simp [indexOf, ey] at same
      · by_cases ey : y = head
        · subst y
          simp [indexOf, ex] at same
        · apply ih (nodup := nodup.tail)
          · exact hx.resolve_left ex
          · exact hy.resolve_left ey
          · simpa [indexOf, ex, ey] using same

inductive Naming : List Nat → Ty → Positive.Ty → Prop where
  | var {env : List Nat} {name index : Nat} :
      name ∈ env → indexOf name env = index →
      Naming env (.var name) (.var index)
  | arr {env : List Nat} {a b : Ty} {a' b' : Positive.Ty} :
      Naming env a a' → Naming env b b' →
      Naming env (.arr a b) (.arr a' b')
  | mu {env : List Nat} {name : Nat} {body : Ty} {body' : Positive.Ty} :
      name ∉ env → Naming (name :: env) body body' →
      Naming env (.mu name body) (.mu body')

theorem namingScoped {env : List Nat} {t : Ty} {a : Positive.Ty}
    (h : Naming env t a) : Scoped env t := by
  cases h with
  | @var env name index _ _ =>
    change name ∈ env
    exact ‹name ∈ env›
  | @arr env a b a' b' ha hb =>
    change Scoped env a ∧ Scoped env b
    exact ⟨namingScoped ha, namingScoped hb⟩
  | @mu env binder body body' fresh hbody =>
    change Scoped (binder :: env) body
    exact namingScoped hbody

private theorem namingSign
    {env : List Nat}
    {t : Ty} {a : Positive.Ty} (named : Naming env t a)
    (nodup : env.Nodup)
    {name index : Nat} (lookup : name ∈ env)
    (indexEq : indexOf name env = index)
    (positive : Bool) :
    sameSign name positive t = Positive.sameSign index positive a := by
  induction named generalizing name index positive with
  | @var env' name' index' inEnv atName =>
    by_cases same : name = name'
    · subst name
      have : index = index' := indexEq.symm.trans atName
      subst index
      simp [sameSign, Positive.sameSign, atName]
    · have notIndex : index ≠ index' := by
        intro equal
        apply same
        apply indexOf_injective nodup lookup inEnv
        calc
          indexOf name env' = index := indexEq
          _ = index' := equal
          _ = indexOf name' env' := atName.symm
      simp [sameSign, Positive.sameSign, same, Ne.symm notIndex]
  | arr ha hb iha ihb =>
    simp [sameSign, Positive.sameSign,
      iha nodup lookup indexEq (!positive), ihb nodup lookup indexEq positive]
  | @mu env binder body body' fresh hbody ih =>
    have notBinder : name ≠ binder := by
      intro eq
      apply fresh
      simpa [eq] using lookup
    have shifted : name ∈ binder :: env := List.mem_cons_of_mem _ lookup
    have shiftedIndex : indexOf name (binder :: env) = index + 1 := by
      simp [indexOf, notBinder, indexEq]
    have shiftedNodup : (binder :: env).Nodup :=
      List.nodup_cons.mpr ⟨fresh, nodup⟩
    simp [sameSign, Positive.sameSign, notBinder,
      ih shiftedNodup shifted shiftedIndex positive]

theorem namingValid {env : List Nat}
    {t : Ty} {a : Positive.Ty} (nodup : env.Nodup)
    (named : Naming env t a) :
    valid t = Positive.valid a := by
  induction named with
  | var => rfl
  | arr _ _ ihA ihB =>
    simp [valid, Positive.valid, ihA nodup, ihB nodup]
  | @mu env binder body body' fresh hbody ih =>
    have sign := namingSign hbody
      (nodup := List.nodup_cons.mpr ⟨fresh, nodup⟩)
      (name := binder) (index := 0)
      (lookup := by exact List.mem_cons.mpr (Or.inl rfl))
      (indexEq := by simp [indexOf]) true
    change (valid body && sameSign binder true body) =
      (Positive.valid body' && Positive.sameSign 0 true body')
    simp [ih (List.nodup_cons.mpr ⟨fresh, nodup⟩), sign]

theorem namingValidTrue {env : List Nat}
    {t : Ty} {a : Positive.Ty} (nodup : env.Nodup)
    (named : Naming env t a)
    (ok : valid t = true) : Positive.valid a = true := by
  rw [← namingValid nodup named]
  exact ok

/-! Capture-avoiding substitution is the one source convention not printed in
TLCA5.  We expose the shadow-free operation used by the bridge.  When all
recursive binders are fresh for the surrounding finite environment, this
operation is capture-free; an alpha-renaming lemma is still required to show
that every arbitrary named derivation has such a representative. -/
namespace NamedSubst

def subst (name : Nat) (replacement : Ty) : Ty → Ty
  | .var other => if name = other then replacement else .var other
  | .arr a b => .arr (subst name replacement a) (subst name replacement b)
  | .mu binder body =>
      if name = binder then .mu binder body
      else .mu binder (subst name replacement body)

def unfold (name : Nat) (body : Ty) : Ty :=
  subst name (.mu name body) body

end NamedSubst

/-! A source type context is finite and name-distinct.  The typing relation
below intentionally keeps the raw term in the repository representation;
named type variables and recursive binders are the part not represented by
`Positive.HasType`. -/
inductive HasType : List Nat → List Ty → Term → Ty → Prop where
  | var {env : List Nat} {g : List Ty} {i : Nat} {a : Ty} :
      g[i]? = some a → valid a = true → HasType env g (.var i) a
  | lam {env : List Nat} {g : List Ty} {a b : Ty} {m : Term} :
      valid a = true → HasType env (a :: g) m b →
      HasType env g (.lam m) (.arr a b)
  | app {env : List Nat} {g : List Ty} {a b : Ty} {f u : Term} :
      HasType env g f (.arr a b) → HasType env g u a →
      HasType env g (.app f u) b
  | fold {env : List Nat} {g : List Ty} {name : Nat} {body : Ty} {m : Term} :
      valid (.mu name body) = true →
      HasType env g m (NamedSubst.unfold name body) →
      HasType env g m (.mu name body)
  | unfold {env : List Nat} {g : List Ty} {name : Nat} {body : Ty} {m : Term} :
      HasType env g m (.mu name body) →
      HasType env g m (NamedSubst.unfold name body)

/-! A fold-free core is useful because it isolates the named substitution
obligation from the ordinary variable, lambda and application rules. -/
inductive CoreHasType : List Nat → List Ty → Term → Ty → Prop where
  | var {env : List Nat} {g : List Ty} {i : Nat} {a : Ty} :
      g[i]? = some a → valid a = true → CoreHasType env g (.var i) a
  | lam {env : List Nat} {g : List Ty} {a b : Ty} {m : Term} :
      valid a = true → CoreHasType env (a :: g) m b →
      CoreHasType env g (.lam m) (.arr a b)
  | app {env : List Nat} {g : List Ty} {a b : Ty} {f u : Term} :
      CoreHasType env g f (.arr a b) → CoreHasType env g u a →
      CoreHasType env g (.app f u) b

inductive ContextNaming : List Nat → List Ty → List Positive.Ty → Prop where
  | nil : ContextNaming env [] []
  | cons : Naming env a a' → ContextNaming env g g' →
      ContextNaming env (a :: g) (a' :: g')

private theorem contextLookup {env : List Nat} {g : List Ty} {g' : List Positive.Ty}
    {i : Nat} {a : Ty} (ctx : ContextNaming env g g')
    (lookup : g[i]? = some a) :
    ∃ a', g'[i]? = some a' ∧ Naming env a a' := by
  induction ctx generalizing i a with
  | nil => simp at lookup
  | cons name tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at lookup ⊢
      cases lookup
      exact ⟨_, rfl, name⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at lookup ⊢
      obtain ⟨a', lookup', named⟩ := ih lookup
      exact ⟨a', lookup', named⟩

private theorem contextLookupReverse {env : List Nat} {g : List Ty} {g' : List Positive.Ty}
    {i : Nat} {a' : Positive.Ty} (ctx : ContextNaming env g g')
    (lookup : g'[i]? = some a') :
    ∃ a, g[i]? = some a ∧ Naming env a a' := by
  induction ctx generalizing i a' with
  | nil => simp at lookup
  | cons name tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at lookup ⊢
      cases lookup
      exact ⟨_, rfl, name⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at lookup ⊢
      obtain ⟨a, lookup', named⟩ := ih lookup
      exact ⟨a, lookup', named⟩

/-! The canonical translation is deterministic once the finite name context is
given.  We keep the source type in named syntax and translate term contexts by
mapping this function.  `FreshScoped` is the explicit alpha-normal invariant:
recursive binders are fresh for their surrounding context. -/
def encode (env : List Nat) : Ty → Positive.Ty
  | .var name => .var (indexOf name env)
  | .arr a b => .arr (encode env a) (encode env b)
  | .mu name body => .mu (encode (name :: env) body)

def mapContext (env : List Nat) (g : List Ty) : List Positive.Ty :=
  g.map (encode env)

def FreshScoped (env : List Nat) : Ty → Prop
  | .var name => name ∈ env
  | .arr a b => FreshScoped env a ∧ FreshScoped env b
  | .mu name body => name ∉ env ∧ FreshScoped (name :: env) body

theorem namingFreshScoped {env : List Nat} {t : Ty} {a : Positive.Ty}
    (named : Naming env t a) : FreshScoped env t := by
  induction named with
  | var inEnv _ => exact inEnv
  | arr _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | mu fresh _ ih => exact ⟨fresh, ih⟩

/-! A concrete alpha-renaming boundary.  The source body is alpha-normal
under `[0]`, but unfolding it inserts a copy containing an inner binder `1`
under an already existing binder `1`.  The raw named substitution is still a
well-scoped syntax tree, but it is no longer in the `FreshScoped` normal form.
Thus no `Naming` witness exists for that exact syntax; an alpha-conversion
step is genuinely required before the named/de Bruijn correspondence can be
stated with `Naming`. -/
def collisionBody : Ty := .mu 1 (.var 0)

theorem collisionBodyFresh : FreshScoped [0] collisionBody := by
  simp [collisionBody, FreshScoped]

theorem collisionUnfoldNotFresh :
    ¬ FreshScoped [] (NamedSubst.unfold 0 collisionBody) := by
  simp [collisionBody, NamedSubst.unfold, NamedSubst.subst, FreshScoped]

theorem collisionUnfoldNoNaming :
    ¬ ∃ a, Naming [] (NamedSubst.unfold 0 collisionBody) a := by
  rintro ⟨a, named⟩
  exact collisionUnfoldNotFresh (namingFreshScoped named)

theorem collisionDeBruijnSubstitution :
    encode [] (NamedSubst.unfold 0 collisionBody) =
      Positive.unfoldBody (encode [0] collisionBody) := by
  rfl

def collisionRepaired : Ty := .mu 1 (.mu 0 (.mu 2 (.var 0)))

theorem collisionRepairedFresh : FreshScoped [] collisionRepaired := by
  simp [collisionRepaired, FreshScoped]

theorem collisionRepairSameEncoding :
    encode [] collisionRepaired = encode [] (NamedSubst.unfold 0 collisionBody) := by
  rfl

theorem namingCanonical {env : List Nat} {t : Ty}
    (fresh : FreshScoped env t) : Naming env t (encode env t) := by
  induction t generalizing env with
  | var name =>
      exact .var fresh rfl
  | arr a b iha ihb =>
      exact .arr (iha fresh.1) (ihb fresh.2)
  | mu name body ih =>
      exact .mu fresh.1 (ih (env := name :: env) fresh.2)

theorem collisionRepairedNaming :
    Naming [] collisionRepaired (encode [] collisionRepaired) := by
  exact namingCanonical collisionRepairedFresh

theorem encodeValid {env : List Nat} {t : Ty}
    (nodup : env.Nodup) (fresh : FreshScoped env t)
    (sourceValid : valid t = true) :
    Positive.valid (encode env t) = true := by
  exact namingValidTrue nodup (namingCanonical fresh) sourceValid

private theorem mapContextLookup {env : List Nat} {g : List Ty}
    {i : Nat} {a : Ty} (lookup : g[i]? = some a) :
    (mapContext env g)[i]? = some (encode env a) := by
  simp only [mapContext, List.getElem?_map, Option.map_eq_some_iff]
  exact ⟨a, lookup, rfl⟩

/-! `FreshCoreTyping` records the source-side alpha-normal condition for every
type that a fold-free typing derivation actually uses.  It avoids silently
assuming freshness for intermediate application domains, which was the gap in
the earlier attempted theorem.  Its forgetful theorem below embeds it in the
named source core. -/
inductive FreshCoreTyping : List Nat → List Ty → Term → Ty → Prop where
  | var {env : List Nat} {g : List Ty} {i : Nat} {a : Ty} :
      g[i]? = some a → valid a = true → FreshScoped env a →
      FreshCoreTyping env g (.var i) a
  | lam {env : List Nat} {g : List Ty} {a b : Ty} {m : Term} :
      valid a = true → FreshScoped env a →
      FreshCoreTyping env (a :: g) m b →
      FreshCoreTyping env g (.lam m) (.arr a b)
  | app {env : List Nat} {g : List Ty} {a b : Ty} {f u : Term} :
      FreshCoreTyping env g f (.arr a b) →
      FreshCoreTyping env g u a →
      FreshCoreTyping env g (.app f u) b

theorem freshCoreTypingToCore
    (h : FreshCoreTyping env g m a) : CoreHasType env g m a := by
  induction h with
  | var lookup validA _ => exact .var lookup validA
  | lam validA _ body ih => exact .lam validA ih
  | app fn arg ihFn ihArg => exact .app ihFn ihArg

theorem freshCoreToPositive {env : List Nat} {g : List Ty}
    {m : Term} {a : Ty} (nodup : env.Nodup)
    (h : FreshCoreTyping env g m a) :
    Positive.HasType (mapContext env g) m (encode env a) := by
  induction h with
  | var lookup sourceValid fresh =>
      exact .var (mapContextLookup lookup) (encodeValid nodup fresh sourceValid)
  | lam sourceValid fresh body ih =>
      exact .lam (encodeValid nodup fresh sourceValid) ih
  | app fn arg ihFn ihArg =>
      exact .app ihFn ihArg

/-! The local fold rule is exactly the paper's rule after the target-side
substitution equality has been supplied.  The equality is intentionally an
explicit premise: TLCA5 prints named substitution but does not state alpha
conversion or a de Bruijn translation for it. -/
theorem positiveFoldRule {g : List Positive.Ty} {m : Term} {body : Positive.Ty}
    (validMu : Positive.valid (.mu body) = true)
    (unfolded : Positive.HasType g m (Positive.unfoldBody body)) :
    Positive.HasType g m (.mu body) :=
  .fold validMu unfolded

theorem namedFoldToPositive
    {env : List Nat} {g : List Ty} {m : Term}
    {name : Nat} {body : Ty} {body' : Positive.Ty}
    (nodup : env.Nodup)
    (namedMu : Naming env (.mu name body) (.mu body'))
    (sourceValid : valid (.mu name body) = true)
    (translation : encode env (NamedSubst.unfold name body) =
      Positive.unfoldBody body')
    (unfolded : FreshCoreTyping env g m (NamedSubst.unfold name body)) :
    Positive.HasType (mapContext env g) m (.mu body') := by
  have target := freshCoreToPositive nodup unfolded
  rw [translation] at target
  exact positiveFoldRule
    (namingValidTrue nodup namedMu sourceValid) target

end Named

end Problem5.Work.Q007
