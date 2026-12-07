import Problem5.Work.Q005CanonicalForcing
import Problem5.Work.Q083CanonicalCore

namespace Problem5.Work.Q086DirectionalSlots

open Omega Q043ConsumerSets
open Q005CanonicalForcing (targetTy eraseTy bottom)
open Q016Identity (Slot Client Typed Ordinary feed telescope)

abbrev erase (a : Positive.Ty) := targetTy (eraseTy a)

/-- A fold whose single actual unfolding has an arrow at its head. -/
def arrowFold (o : Slot) : Bool := o.fold && match Positive.unfoldBody o.body with
  | .arr .. => true
  | _ => false

private theorem proper (a : Positive.Ty) : Proper d (erase a) := by
  induction a with
  | var | mu => exact .all (.var rfl)
  | arr _ _ x y => exact .arr x y

/-- At every allowed cast the target rules assign the new type to the same subject. -/
theorem cast (o : Slot) (allow : arrowFold o = false) (typed : SystemF d g m (erase o.input)) :
    SystemF d g m (erase o.output) := by
  obtain ⟨direction,body,valid⟩ := o
  cases direction with
  | false => exact .inst typed (proper (Positive.unfoldBody body))
  | true =>
    change SystemF d g m (erase (Positive.unfoldBody body)) at typed
    cases form : Positive.unfoldBody body with
    | var | mu => rw [form] at typed; exact typed
    | arr a b => simp [arrowFold,form] at allow

/-- A rigid arrow cannot become bottom at the same identity occurrence, even
    with unrestricted constructor kinds, instantiation and conversion. -/
theorem noArrowToBottom : ¬ HasType d g Term.identity (.arr (.arr a c) bottom) := by
  intro typed
  have closed : HasType d [] Term.identity (.arr (.arr a c) bottom) :=
    Q001Basis.restrictTerm typed (n := 0) (by decide : 0 < 1) (by omega)
  have kd := Q012.resultKind closed
  cases kd with
  | arr domain _ =>
    have body := Q027NormalTest.lambdaBody closed (by intro i t h; simp at h)
    cases domain with
    | arr ka kc => exact Q022Callbacks.noAnswerContraction (.lam (.arr ka kc) (.inst body kc))

/-- Exact for this fixed type image in every ambient kind and term context. -/
theorem slotIff (o : Slot) : HasType d g Term.identity (erase o.signature) ↔ arrowFold o = false := by
  constructor
  · intro typed
    obtain ⟨direction,body,valid⟩ := o
    cases direction with
    | false => rfl
    | true =>
      change HasType d g Term.identity (.arr (erase (Positive.unfoldBody body)) bottom) at typed
      cases form : Positive.unfoldBody body with
      | var | mu => simp [arrowFold,form]
      | arr a b => rw [form] at typed; exact (noArrowToBottom typed).elim
  · intro allow
    exact embed (.lam (proper o.input) (cast o allow (.var rfl (proper o.input))))

/-- Casts are erased from the source certificate, preserving the raw term even
    for open subjects. All unfolds and all folds with a non-arrow unfolding are allowed. -/
theorem translate (h : Typed g c t) (allow : ∀ o ∈ c.slots, arrowFold o = false) :
    SystemF d (g.map erase) c.erase (erase t) := by
  induction h with
  | var atI _ => exact .var (by simp [atI]) (proper _)
  | lam _ _ ih => exact .lam (proper _) (ih allow)
  | app _ _ f u =>
    exact .app (f fun o mem => allow o (List.mem_append_left _ mem))
      (u fun o mem => allow o (List.mem_append_right _ mem))
  | call o _ ih =>
    exact cast o (allow o (List.mem_cons_self)) (ih fun u mem => allow u (.tail o mem))

/-- This applies separately to every positive certificate for an excluded term. -/
theorem everyCertificate (h : Typed g c a) (outside : ¬ Omega.Typable c.erase) :
    ∃ o ∈ c.slots, arrowFold o = true := by
  classical
  apply Classical.byContradiction
  intro none
  have allow (o) (mem : o ∈ c.slots) : arrowFold o = false := by
    cases h : arrowFold o with
    | false => rfl
    | true => exact (none ⟨o,mem,h⟩).elim
  exact outside ⟨[],g.map erase,_,by
    intro t mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    exact kindOf (proper b),embed (translate h allow)⟩

/-- Each admissible library gives a strict typing at the erased result
    of both the retained feed and the original canonical K application. -/
theorem canonical (h : Ordinary [] m (telescope lib a))
    (allow : ∀ o ∈ lib, arrowFold o = false) :
    SystemF d [] (feed lib.length m) (erase a) ∧ SystemF d [] (Q083CanonicalCore.subject lib.length m) (erase a) := by
  have head {g m t} (ord : Ordinary g m t) : SystemF d (g.map erase) m (erase t) := by
    induction ord with
    | var loc _ => exact .var (by simp [loc]) (proper _)
    | lam _ _ ih => exact .lam (proper _) ih
    | app _ _ f u => exact .app f u
  have feeds (xs : List Slot) (r : Positive.Ty) (ht : SystemF d [] m (erase (telescope xs r)))
      (ok : ∀ o ∈ xs, arrowFold o = false) : SystemF d [] (feed xs.length m) (erase r) := by
    induction xs generalizing r with
    | nil => exact ht
    | cons o xs ih =>
      have fn := ih (.arr o.signature r) ht (fun u mem => ok u (.tail o mem))
      exact .app fn (.lam (proper o.input) (cast o (ok o (.head _)) (.var rfl (proper o.input))))
  have result := feeds lib a (head h) allow
  exact ⟨result,Q083CanonicalCore.strictExpand result⟩

/-- An allowed non-diagonal unfold and its rejected reverse fold come from the
    same positive stream. A fold that exposes a second μ still counts as allowed. -/
theorem directionControls :
    let unfold : Slot := ⟨false, .arr (.var 1) (.var 0), by decide⟩
    let fold := Q005CanonicalForcing.foldStreamSlot
    let nested : Slot := ⟨true, .mu (.arr (.var 2) (.var 0)), by decide⟩
    arrowFold unfold = false ∧ erase unfold.input ≠ erase unfold.output ∧
    arrowFold fold = true ∧ arrowFold nested = false := by decide

/-- The canonical term even uses a rejected slot as its result on this source
    certificate. A different strict typing of the very same original term exists. -/
theorem rejectedSlotControl :
    let o := Q005CanonicalForcing.foldStreamSlot
    Ordinary [] Term.identity (telescope [o] o.signature) ∧
    Positive.HasType [] (Q083CanonicalCore.subject 1 Term.identity) o.signature ∧
    (∀ (d : List Kind) (g : List Ty), ¬ HasType d g Term.identity (erase o.signature)) ∧
    SystemF [] [] (Q083CanonicalCore.subject 1 Term.identity) Q078IdentityTyping.identityScheme := by
  intro o
  have v := Q001Basis.resultValid (Q016Identity.identityAtSlot (g := []) o)
  have ord : Ordinary [] Term.identity (telescope [o] o.signature) := .lam v (.var rfl v)
  have source := (Q054KCompleteness.sourceApplication (lib := [o]) ord).2.2
  refine ⟨ord,?_,fun d g typed => ?_,?_⟩
  · rw [Q083CanonicalCore.asOperator]; exact source
  · have no := (slotIff o).mp typed
    have yes : arrowFold o = true := rfl
    rw [yes] at no
    contradiction
  · apply Q083CanonicalCore.strictExpand
    exact .app (.inst Q078IdentityTyping.identityAtScheme Q078IdentityTyping.identityCaller.proper)
      Q078IdentityTyping.identityAtScheme

end Problem5.Work.Q086DirectionalSlots
