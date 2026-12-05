import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q013
import Problem5.Work.Q006Confluence

namespace Problem5.Work.Q062SpineReplay

open Omega
open Q043ConsumerSets (Proper SystemF)
open Q013 (renameTerm)
open Q006Confluence (tyRR instRename)

def apps : Term → List Term → Term
  | m, [] => m
  | m, u :: us => apps (.app m u) us

@[simp] theorem apps_nil (m : Term) : apps m [] = m := rfl

@[simp] theorem apps_cons (m u : Term) (us : List Term) :
    apps m (u :: us) = apps (.app m u) us := rfl

theorem apps_append (m : Term) (xs ys : List Term) :
    apps m (xs ++ ys) = apps (apps m xs) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp [apps, ih]

theorem reverseInduction (P : List Term → Prop) (nil : P [])
    (snoc : ∀ (xs : List Term) (x : Term), P xs → P (xs ++ [x])) :
    ∀ xs, P xs := by
  have h : ∀ ys : List Term, P ys.reverse := by
    intro ys
    induction ys with
    | nil => simpa using nil
    | cons x ys ih =>
        simpa only [List.reverse_cons] using snoc ys.reverse x ih
  intro xs
  simpa using h xs.reverse

/-- A strict-System-F derivation can be replayed after undoing a term renaming
    when the old context contains exactly the renamed declarations.  In
    particular this drops the leading declaration from `a :: g` after a
    `Nat.succ` renaming.  The induction deliberately passes through `gen` and
    `inst`, so the result does not assume a monomorphic arrow telescope. -/
private theorem undoRen (h : SystemF d w subject t) (m : Term) (r : Nat → Nat)
    (same : subject = renameTerm r m)
    (keep : ∀ i, w[r i]? = g[i]?) : SystemF d g m t := by
  induction h generalizing m r g with
  | var loc p =>
      cases m <;> cases same
      exact .var ((keep _).symm.trans loc) p
  | lam p _ ih =>
      cases m <;> cases same
      apply SystemF.lam p
      apply ih _ _ rfl
      intro i
      cases i with
      | zero => rfl
      | succ i => exact keep i
  | app _ _ ihf ihu =>
      cases m <;> cases same
      exact SystemF.app (ihf _ _ rfl keep) (ihu _ _ rfl keep)
  | gen _ ih =>
      apply SystemF.gen
      apply ih _ _ same
      intro i
      simp [List.getElem?_map, keep]
  | inst _ p ih =>
      exact SystemF.inst (ih _ _ same keep) p

private theorem shiftRen (t : Ty) (r : Nat → Nat) :
    (t.rename Nat.succ).rename (upRen r) =
      (t.rename r).rename Nat.succ := by
  simp only [tyRR]
  rfl

/- Weakening a strict-System-F derivation with a fresh kind declaration.  The
   explicit lookup condition is the same one used by `Proper.properRen`; it
   lets the lemma also serve under nested `gen` binders. -/
private theorem weakKind (h : SystemF d e m t) (d' : List Kind)
    (r : Nat → Nat)
    (keep : ∀ i k, d[i]? = some k → (.star :: d')[r i]? = some k) :
    SystemF (.star :: d') (e.map (Ty.rename r)) m (t.rename r) := by
  induction h generalizing d' r with
  | @var _ i t d loc p =>
      exact .var (by simp [List.getElem?_map, loc])
        (Q043ConsumerSets.properRen p (r := r) (fun i h => keep i _ h))
  | lam p _ ih =>
      exact .lam
        (Q043ConsumerSets.properRen p (r := r) (fun i h => keep i _ h))
        (ih d' r (fun i k h => keep i k h))
  | app _ _ ihf ihu =>
      exact SystemF.app (ihf d' r (fun i k h => keep i k h))
        (ihu d' r (fun i k h => keep i k h))
  | gen _ ih =>
      have body := ih (.star :: d') (upRen r) (by
        intro i k h
        cases i with
        | zero => cases h; rfl
        | succ i => exact keep i k h)
      have mapShift (l : List Ty) :
          (l.map (Ty.rename Nat.succ)).map (Ty.rename (upRen r)) =
            (l.map (Ty.rename r)).map (Ty.rename Nat.succ) := by
        simp [List.map_map, shiftRen]
      apply SystemF.gen
      simpa only [mapShift] using body
  | inst _ p ih =>
      rw [instRename]
      exact SystemF.inst (ih d' r (fun i k h => keep i k h))
        (Q043ConsumerSets.properRen p (r := r) (fun i h => keep i _ h))

/- Public specialization used by the spine replay and by the full #67 proof. -/
theorem liftGen (h : SystemF d e m t) :
    SystemF (.star :: d) (e.map (Ty.rename Nat.succ)) m (t.rename Nat.succ) :=
  weakKind h d Nat.succ (by
    intro i k h
    simpa using h)

/- Replay one final shifted operand. This derivation-level helper is used by
   the spine induction. Its `gen` case lifts the actual argument and replays
   the same raw operand under the fresh type variable. -/
private theorem replayLast
    (h : SystemF d e subject t)
    (same : subject =
      .app (apps b (xs.map (renameTerm Nat.succ))) (renameTerm Nat.succ v))
    (ctx : e = a :: g)
    (hu : SystemF d g u a) (pa : Proper d a)
    (prefixReplay : ∀ (d : List Kind) (a : Ty) (g : List Ty) (b : Term)
      (u : Term) (ty : Ty),
      SystemF d (a :: g) (apps b (xs.map (renameTerm Nat.succ))) ty →
      SystemF d g u a → Proper d a →
      SystemF d g (apps (.app (.lam b) u) xs) ty) :
    SystemF d g (apps (.app (.lam b) u) (xs ++ [v])) t := by
  let motive : ∀ (d : List Kind) (e : List Ty) (subject : Term) (t : Ty),
      SystemF d e subject t → Prop := fun d e subject t h =>
    ∀ (a : Ty) (g : List Ty) (b : Term) (xs : List Term)
      (v u : Term),
      e = a :: g →
      subject = .app (apps b (xs.map (renameTerm Nat.succ)))
        (renameTerm Nat.succ v) →
      SystemF d g u a → Proper d a →
      (∀ (d : List Kind) (a : Ty) (g : List Ty) (b : Term)
        (u : Term) (ty : Ty),
        SystemF d (a :: g) (apps b (xs.map (renameTerm Nat.succ))) ty →
        SystemF d g u a → Proper d a →
        SystemF d g (apps (.app (.lam b) u) xs) ty) →
      SystemF d g (apps (.app (.lam b) u) (xs ++ [v])) t
  exact (SystemF.rec (motive := motive)
    (var := by
      intro e i t d loc p a g b xs v u ctx same hu pa pref
      cases same)
    (lam := by
      intro d a e m b pa body ih a' g b' xs v u ctx same hu pA pref
      cases same)
    (app := by
      intro d e f a0 b0 u0 hf hv ihf ihu a g b xs v u ctx same hu pA pref
      cases same
      have hf' : SystemF d (a :: g)
          (apps b (xs.map (renameTerm Nat.succ))) (.arr a0 b0) := by
        simpa [ctx] using hf
      have hv' : SystemF d (a :: g) (renameTerm Nat.succ v) a0 := by
        simpa [ctx] using hv
      have hprefix := pref d a g b u (.arr a0 b0) hf' hu pA
      have hraw : SystemF d g v a0 :=
        undoRen hv' v Nat.succ rfl (by intro i; simp)
      simpa [apps_append, apps] using SystemF.app hprefix hraw)
    (gen := by
      intro d m b e body ih a g b' xs v u ctx same hu pA pref
      have hu' : SystemF (.star :: d) (g.map (Ty.rename Nat.succ)) u
          (a.rename Nat.succ) := liftGen hu
      have pA' : Proper (.star :: d) (a.rename Nat.succ) :=
        Q043ConsumerSets.properRen pA (r := Nat.succ) (fun _ h => h)
      have ctx' : e.map (Ty.rename Nat.succ) =
          a.rename Nat.succ :: g.map (Ty.rename Nat.succ) := by
        simp [ctx]
      exact SystemF.gen (ih (a.rename Nat.succ)
        (g.map (Ty.rename Nat.succ)) b' xs v u ctx' same hu' pA'
        (fun d a g b u ty h hu pA => pref d a g b u ty h hu pA)))
    (inst := by
      intro d e m b0 a0 body pA0 ih a g b xs v u ctx same hu pA pref
      exact SystemF.inst (ih a g b xs v u ctx same hu pA
        (fun d a g b u ty h hu pA => pref d a g b u ty h hu pA)) pA0)
    h) a g b xs v u ctx same hu pa prefixReplay

/- Replay a strict-System-F derivation of a shifted body over a raw pending
   operand spine. The body is abstracted once, the actual argument is supplied
   once, and every shifted pending operand is renamed back before application. -/
theorem spineReplay (h : SystemF d (a :: g)
      (apps b (us.map (renameTerm Nat.succ))) t)
    (hu : SystemF d g u a) (pa : Proper d a) :
    SystemF d g (apps (.app (.lam b) u) us) t := by
  have all : ∀ (xs : List Term) (d : List Kind) (a : Ty) (g : List Ty)
      (b : Term) (u : Term) (ty : Ty),
      SystemF d (a :: g) (apps b (xs.map (renameTerm Nat.succ))) ty →
      SystemF d g u a → Proper d a →
      SystemF d g (apps (.app (.lam b) u) xs) ty := by
    apply reverseInduction (P := fun xs =>
      ∀ (d : List Kind) (a : Ty) (g : List Ty) (b : Term)
        (u : Term) (ty : Ty),
        SystemF d (a :: g) (apps b (xs.map (renameTerm Nat.succ))) ty →
        SystemF d g u a → Proper d a →
        SystemF d g (apps (.app (.lam b) u) xs) ty)
    · intro d a g b u ty hb hu pa
      exact .app (.lam pa hb) hu
    · intro xs v ih d a g b u ty hb hu pa
      rw [List.map_append, List.map_singleton, apps_append] at hb
      have hlast := replayLast hb rfl rfl hu pa
        (fun d a g b u ty h hu pa => ih d a g b u ty h hu pa)
      simpa [apps_append, apps] using hlast
  exact all us d a g b u t h hu pa

/- The theorem itself is the direct iterated-spine reconstruction interface. -/

end Problem5.Work.Q062SpineReplay
