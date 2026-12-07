import Problem5.Work.Q050CycleConsumer

namespace Problem5.Work.Q053IndexedClients

open Omega
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)

/-- Interpret every ordinary atom by the guarded positive stream. -/
def sourceType : SimpleTy → Positive.Ty
  | .atom _ => Q049KCycle.stream
  | .arr a b => .arr (sourceType a) (sourceType b)

private theorem sourceValid (a : SimpleTy) : Positive.valid (sourceType a) = true := by
  induction a with
  | atom => rfl
  | arr _ _ ha hb => simp [sourceType, Positive.valid, ha, hb]

private theorem ordinaryClient (h : SimplyTyped g m a) :
    Q016Identity.Ordinary (g.map sourceType) m (sourceType a) := by
  induction h with
  | var e => exact .var (by simp [e]) (sourceValid _)
  | lam h ih => exact .lam (sourceValid _) ih
  | app _ _ hf hu => exact .app hf hu

theorem sourceClient (h : SimplyTyped g m a) :
    Positive.HasType (g.map sourceType) m (sourceType a) :=
  Q012.foldOnlyPositive (Q016Identity.ordinaryFold (ordinaryClient h))

abbrev indexKind (a : SimpleTy) := Q012.indexKind (sourceType a)
abbrev realizes (a : SimpleTy) (f : Ty) := Q012.atIndex (sourceType a) f

/-- The existing Q012 interpretation applied to ordinary clients, in any compatible context. -/
theorem fundamental (h : SimplyTyped g m a)
    (env : Q012.IndexAssignment d (g.map sourceType) e) :
    ∃ x, HasKind d x (indexKind a) ∧ HasType d e m (realizes a x) :=
  Q012.indexedTranslation (Q016Identity.ordinaryFold (ordinaryClient h)) env

/-- The action of the literal K on a proper index. -/
def push (q : Ty) := Ty.abs .star (.arr (q.rename Nat.succ) (.var 0))
def supplier (q : Ty) := Ty.all .star (.arr (.var 0) (.arr (q.rename Nat.succ) (.var 0)))
def endo (i : Nat) := SimpleTy.arr (.atom i) (.atom i)

private theorem pushKind (kq : HasKind d q .star) : HasKind d (push q) (.arr .star .star) :=
  .abs (.arr (Q001Basis.kindRen (r := Nat.succ) kq (fun _ _ e => e)) (.var rfl))

theorem kestrelSupplier (kq : HasKind d q .star) : HasType d e Term.kestrel (supplier q) :=
  .gen (.lam (.var rfl) (.lam (Q001Basis.kindRen (r := Nat.succ) kq (fun _ _ h => h)) (.var rfl (.var rfl))))

theorem freshBeta (k : Kind) (v : Ty) :
    Conv (.app ((Ty.abs k v).rename Nat.succ) (.var 0)) v := by
  have cancel : instantiate (v.rename (upRen Nat.succ)) (.var 0) = v := by
    unfold instantiate
    rw [Q006Confluence.tySR]
    apply Eq.trans _ (Q006Confluence.tyIdentity v)
    congr 1
    funext i
    cases i <;> rfl
  simpa only [Ty.rename, cancel] using
    (Conv.beta (k := k) (b := v.rename (upRen Nat.succ)) (a := .var 0))

private abbrev stream := Q049KCycle.stream
private abbrev streamEnd := Positive.Ty.arr stream stream

private theorem pushConversion (q : Ty) :
    Conv (Q012.atIndex streamEnd (push q)) (supplier q) :=
  (Q012.openArrow _ _ _).trans (.all (.arr .beta (.trans .beta (freshBeta .star _))))

/-- A single target input works even when the client contains positive folds. -/
theorem foldOnlyDomain (h : Q012.FoldOnly [] m (.arr streamEnd t)) (kq : HasKind d q .star) :
    ∃ z, HasType d e m (.arr (supplier q) z) ∧ HasType d e (.app m Term.kestrel) z := by
  obtain ⟨f, kf, typed⟩ := Q012.indexedTranslation h
    (show Q012.IndexAssignment d [] e from fun _ _ loc => by simp at loc)
  have idx : HasKind d (push q) (Q012.indexKind streamEnd) := pushKind kq
  have k : HasType d e Term.kestrel (supplier q) := kestrelSupplier kq
  have applied := Q012.indexedArrowAt typed kf idx
  cases Q012.resultKind applied with
  | arr _ kr =>
    have op := HasType.conv applied (.arr (pushConversion _) .refl) (.arr (Q012.resultKind k) kr)
    exact ⟨_, op, .app op k⟩

theorem kestrelDomain (h : SimplyTyped [] m (.arr (endo i) t)) (kq : HasKind d q .star) :
    ∃ z, HasType d e m (.arr (supplier q) z) ∧ HasType d e (.app m Term.kestrel) z :=
  foldOnlyDomain (Q016Identity.ordinaryFold (ordinaryClient h)) kq

private theorem fixedInputConclusions (h : Q012.FoldOnly [] m (.arr streamEnd t)) :
    Omega.Typable (.app m Term.kestrel) ∧ ¬ Q050CycleConsumer.ForcesCycle m := by
  have kp : HasKind [] Q010.domain .star := .all (.arr (.var rfl) (.var rfl))
  obtain ⟨z, op, typed⟩ := foldOnlyDomain (e := []) h kp
  exact ⟨⟨[], [], z, by simp, typed⟩, fun all => Q050CycleConsumer.rejectsK (all _ _ op) (kestrelSupplier kp)⟩

theorem noForcedCycle (h : SimplyTyped [] m (.arr (endo i) t)) : ¬ Q050CycleConsumer.ForcesCycle m :=
  (fixedInputConclusions (Q016Identity.ordinaryFold (ordinaryClient h))).2

theorem target (h : SimplyTyped [] m (.arr (endo i) t)) : Omega.Typable (.app m Term.kestrel) :=
  (fixedInputConclusions (Q016Identity.ordinaryFold (ordinaryClient h))).1

theorem positive (h : SimplyTyped [] m (.arr (endo i) t)) :
    Positive.HasType [] (.app m Term.kestrel) (sourceType t) :=
  .app (sourceClient h) Q049KCycle.positiveEndomorphism

theorem opaqueStreamClient (h : Q016Identity.Ordinary [] m (.arr streamEnd a)) :
    Omega.Typable (.app m Term.kestrel) ∧ ¬ Q050CycleConsumer.ForcesCycle m :=
  fixedInputConclusions (Q016Identity.ordinaryFold h)

end Problem5.Work.Q053IndexedClients
