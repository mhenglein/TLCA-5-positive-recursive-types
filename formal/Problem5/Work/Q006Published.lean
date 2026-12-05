import Problem5.Work.Q006Confluence
import Problem5.Work.Q001Basis

/-!
# Q006: rule correspondence for the published Curry Fω presentation

BLRU97, Definitions 1.13, 1.17 and 1.21, presents Fω as the erased,
non-dependent fragment of the general type-assignment cube.  The relations
below use the repository's de Bruijn syntax, but retain the names of the
published rules.  `Ty.arr` is the erasure of a vacuous constructor binder
`Πx:A.B`, and `Kind.arr` is the erasure of `Πα:K.L`.

The `Published*` relations are deliberately a rule-labelled interface, not a
formalization of the paper's named-variable syntax.  The correspondence
theorems prove that the extra published `(Weak)` rule is admissible and that
the remaining Fω rules are exactly the repository rules.  Surface erasure,
legal named contexts, and the paper's separate sort judgement remain outside
this module.
-/

namespace Problem5.Work.Q006Published

open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q001Basis (kindRen kindSub typeSub)

private theorem lookupShift {d : List Kind} {i : Nat} {k k' : Kind}
    (h : d[i]? = some k) : (k' :: d)[i + 1]? = some k := by
  simpa using h

private theorem liftVarRen (r : Nat → Nat) :
    liftSub (fun i => .var (r i)) = (fun i => .var (upRen r i)) := by
  funext i
  cases i <;> rfl

private theorem renameAsSub (t : Ty) (r : Nat → Nat) :
    t.subst (fun i => .var (r i)) = t.rename r := by
  induction t generalizing r with
  | var => rfl
  | arr _ _ ihA ihB | app _ _ ihA ihB => simp [Ty.subst, Ty.rename, ihA, ihB]
  | all k b ih | abs k b ih =>
    simp only [Ty.subst, Ty.rename]
    congr 2
    rw [liftVarRen]
    exact ih (r := upRen r)

private theorem renameAsSubSucc (t : Ty) :
    t.subst (fun i => .var (i + 1)) = t.rename Nat.succ := by
  simpa [Nat.succ_eq_add_one] using renameAsSub t Nat.succ

private theorem mapRenameAsSubSucc (g : List Ty) :
    g.map (Ty.subst (fun i => .var (i + 1))) =
      g.map (Ty.rename Nat.succ) := by
  induction g with
  | nil => rfl
  | cons c g ih => simp only [List.map_cons, renameAsSubSucc, ih]

private theorem kindContextWeak (h : HasKind d t j) (k : Kind) :
    HasKind (k :: d) (t.rename Nat.succ) j := by
  exact kindRen h (d' := k :: d) (r := Nat.succ) (by
    intro i l hi
    exact lookupShift hi)

private theorem typeContextWeak (h : HasType d g m a) (k : Kind) :
    HasType (k :: d) (g.map (Ty.rename Nat.succ)) m (a.rename Nat.succ) := by
  have renamed := typeSub h (d' := k :: d)
      (s := fun i => .var (Nat.succ i)) (by
        intro i l hi
        exact Omega.HasKind.var (lookupShift hi))
  rw [mapRenameAsSubSucc g, renameAsSubSucc] at renamed
  exact renamed

private theorem lookupAppend {xs ys : List Ty} {i : Nat} {a : Ty}
    (h : xs[i]? = some a) : (xs ++ ys)[i]? = some a := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simpa using h
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact ih h

private theorem typeAppendWeak (h : HasType d g m a) (extra : List Ty)
    (good : ∀ c ∈ extra, HasKind d c .star) :
    HasType d (g ++ extra) m a := by
  induction h generalizing extra with
  | var atI ka =>
    exact .var (lookupAppend atI) ka
  | lam ka hm ih => exact .lam ka (ih extra good)
  | app hf hu ihf ihu => exact .app (ihf extra good) (ihu extra good)
  | @gen k d m b g hm ih =>
    apply HasType.gen
    have body := ih (extra.map (Ty.rename Nat.succ)) (by
      intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact kindContextWeak (good c' hc') k)
    simpa [List.map_append] using body
  | inst hm ka ih => exact .inst (ih extra good) ka
  | conv hm eq kb ih => exact .conv (ih extra good) eq kb

/-! These two relations are the BLRU97 Fω rules after erasure to the
non-dependent de Bruijn fragment.  The constructor names indicate the rule
locators in Definition 1.21. -/

inductive PublishedKind : List Kind → Ty → Kind → Prop where
  | proj : d[i]? = some k → PublishedKind d (.var i) k
  | arrowForm : PublishedKind d a .star → PublishedKind d b .star →
      PublishedKind d (.arr a b) .star
  | allForm : PublishedKind (k :: d) b .star →
      PublishedKind d (.all k b) .star
  | constructorIntro : PublishedKind (k :: d) b j →
      PublishedKind d (.abs k b) (.arr k j)
  | constructorElim : PublishedKind d f (.arr k j) → PublishedKind d a k →
      PublishedKind d (.app f a) j
  | weak : PublishedKind d t j → PublishedKind (k :: d) (t.rename Nat.succ) j

inductive PublishedType : List Kind → List Ty → Term → Ty → Prop where
  | proj : g[i]? = some a → PublishedKind d a .star →
      PublishedType d g (.var i) a
  | weakTerm : PublishedType d g m a → PublishedKind d c .star →
      PublishedType d (g ++ [c]) m a
  | weakKind : PublishedType d g m a →
      PublishedType (k :: d) (g.map (Ty.rename Nat.succ)) m (a.rename Nat.succ)
  | intro : PublishedKind d a .star → PublishedType d (a :: g) m b →
      PublishedType d g (.lam m) (.arr a b)
  | elim : PublishedType d g f (.arr a b) → PublishedType d g u a →
      PublishedType d g (.app f u) b
  | polymorphicIntro : PublishedType (k :: d)
      (g.map (Ty.rename Nat.succ)) m b →
      PublishedType d g m (.all k b)
  | polymorphicElim : PublishedType d g m (.all k b) →
      PublishedKind d a k → PublishedType d g m (instantiate b a)
  | conv : PublishedType d g m a → Conv a b → PublishedKind d b .star →
      PublishedType d g m b

theorem kindPublishedToOmega (h : PublishedKind d t k) : HasKind d t k := by
  induction h with
  | proj h => exact .var h
  | arrowForm _ _ ihA ihB => exact .arr ihA ihB
  | allForm _ ih => exact .all ih
  | constructorIntro _ ih => exact .abs ih
  | constructorElim _ _ ihF ihA => exact .app ihF ihA
  | weak _ ih => exact kindContextWeak ih _

theorem kindOmegaToPublished (h : HasKind d t k) : PublishedKind d t k := by
  induction h with
  | var h => exact .proj h
  | arr _ _ ihA ihB => exact .arrowForm ihA ihB
  | all _ ih => exact .allForm ih
  | abs _ ih => exact .constructorIntro ih
  | app _ _ ihF ihA => exact .constructorElim ihF ihA

theorem typePublishedToOmega (h : PublishedType d g m a) : HasType d g m a := by
  induction h with
  | proj h hk => exact .var h (kindPublishedToOmega hk)
  | weakTerm h hc ih =>
      apply typeAppendWeak ih
      intro x hx
      have hx' := List.mem_singleton.mp hx
      subst x
      exact kindPublishedToOmega hc
  | weakKind h ih => exact typeContextWeak ih _
  | intro ka hm ih => exact .lam (kindPublishedToOmega ka) ih
  | elim hf hu ihF ihU => exact .app ihF ihU
  | polymorphicIntro hm ih => exact .gen ih
  | polymorphicElim hm ka ih => exact .inst ih (kindPublishedToOmega ka)
  | conv hm eq kb ih => exact .conv ih eq (kindPublishedToOmega kb)

theorem typeOmegaToPublished (h : HasType d g m a) : PublishedType d g m a := by
  induction h with
  | var h hk => exact .proj h (kindOmegaToPublished hk)
  | lam ka hm ih => exact .intro (kindOmegaToPublished ka) ih
  | app hf hu ihF ihU => exact .elim ihF ihU
  | gen hm ih => exact .polymorphicIntro ih
  | inst hm ka ih => exact .polymorphicElim ih (kindOmegaToPublished ka)
  | conv hm eq kb ih => exact .conv ih eq (kindOmegaToPublished kb)

theorem publishedTypeIff :
    PublishedType d g m a ↔ HasType d g m a :=
  ⟨typePublishedToOmega, typeOmegaToPublished⟩

theorem publishedKindIff :
    PublishedKind d t k ↔ HasKind d t k :=
  ⟨kindPublishedToOmega, kindOmegaToPublished⟩

end Problem5.Work.Q006Published
