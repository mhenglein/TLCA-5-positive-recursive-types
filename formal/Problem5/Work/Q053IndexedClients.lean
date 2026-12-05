import Problem5.Work.Q050CycleConsumer

namespace Problem5.Work.Q053IndexedClients

open Omega
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)
open Q006Confluence (tyRR tyRS tySR tyIdentity)

/-- A simple argument may act on indices at its full simple-type order. -/
def indexKind : SimpleTy → Kind
  | .atom _ => .star
  | .arr a b => .arr (indexKind a) (indexKind b)

/-- A realizer of a function index sends each realized argument to the
    corresponding application of that index. The raw term is never changed. -/
def realizes : SimpleTy → Ty → Ty
  | .atom _, x => x
  | .arr a b, f => .all (indexKind a) (.arr (realizes a (.var 0))
      (realizes b (.app (f.rename Nat.succ) (.var 0))))

private theorem realizesRen (a : SimpleTy) (x : Ty) (r : Nat → Nat) :
    (realizes a x).rename r = realizes a (x.rename r) := by
  induction a generalizing x r with
  | atom => rfl
  | arr a b ha hb => simp [realizes, Ty.rename, ha, hb, tyRR, upRen]

private theorem realizesSub (a : SimpleTy) (x : Ty) (s : Nat → Ty) :
    (realizes a x).subst s = realizes a (x.subst s) := by
  induction a generalizing x s with
  | atom => rfl
  | arr a b ha hb => simp [realizes, Ty.subst, ha, hb, liftSub, tySR, tyRS]

theorem realizesKind (a : SimpleTy) (hx : HasKind d x (indexKind a)) :
    HasKind d (realizes a x) .star := by
  induction a generalizing d x with
  | atom => exact hx
  | arr a b ha hb =>
    exact .all (.arr (ha (.var rfl))
      (hb (.app (Q001Basis.kindRen (r := Nat.succ) hx (fun _ _ atI => atI)) (.var rfl))))

private theorem realizesConv (a : SimpleTy) (cv : Conv x y) :
    Conv (realizes a x) (realizes a y) := by
  induction a generalizing x y with
  | atom => exact cv
  | arr a b _ ih =>
    exact .all (.arr .refl (ih (.app (Q023Normalization.convRename cv Nat.succ) .refl)))

/-- Instantiating the outer quantifier at the actual input index. -/
theorem atIndex (h : HasType d g m (realizes (.arr a b) f)) (hx : HasKind d x (indexKind a)) :
    HasType d g m (.arr (realizes a x) (realizes b (.app f x))) := by
  simpa only [realizes, instantiate, Ty.subst, realizesSub, tySR, tyIdentity] using h.inst hx

/-- Each term variable has one constructor index in the surrounding kind context. -/
def Environment (d : List Kind) (g : List SimpleTy) (e : List Ty) (s : Nat → Ty) :=
  ∀ i a, g[i]? = some a → HasKind d (s i) (indexKind a) ∧ e[i]? = some (realizes a (s i))

private theorem extend (env : Environment d g e s) (a : SimpleTy) :
    Environment (indexKind a :: d) (a :: g)
      (realizes a (.var 0) :: e.map (Ty.rename Nat.succ)) (liftSub s) := by
  intro i t h
  cases i with
  | zero => cases h; exact ⟨.var rfl, rfl⟩
  | succ i =>
    obtain ⟨hx, entry⟩ := env i t h
    exact ⟨Q001Basis.kindRen (r := Nat.succ) hx (fun _ _ atI => atI),
      by simp [entry, realizesRen, liftSub]⟩

private theorem freshBeta (k : Kind) (v : Ty) :
    Conv (.app ((Ty.abs k v).rename Nat.succ) (.var 0)) v := by
  have cancel : instantiate (v.rename (upRen Nat.succ)) (.var 0) = v := by
    calc
      _ = v.subst Ty.var := by
        unfold instantiate
        rw [tySR]
        congr 1
        funext i
        cases i <;> rfl
      _ = v := tyIdentity _
  simpa only [Ty.rename, cancel] using
    (Conv.beta (k := k) (b := v.rename (upRen Nat.succ)) (a := .var 0))

/-- Mirror the ordinary derivation at constructor kinds while typing its exact Curry subject. -/
theorem fundamental (h : SimplyTyped g m a) (env : Environment d g e s) :
    ∃ x, HasKind d x (indexKind a) ∧ HasType d e m (realizes a x) := by
  induction h generalizing d e s with
  | var atI =>
    obtain ⟨hx, entry⟩ := env _ _ atI
    exact ⟨_, hx, .var entry (realizesKind _ hx)⟩
  | @lam a g body b _ ih =>
    obtain ⟨v, kv, hv⟩ := ih (extend env a)
    refine ⟨.abs (indexKind a) v, .abs kv, .gen (.lam (realizesKind _ (.var rfl)) ?_)⟩
    exact .conv hv (realizesConv b (freshBeta _ _).sym)
      (realizesKind b (.app (Q001Basis.kindRen (r := Nat.succ) (HasKind.abs kv) (fun _ _ atI => atI)) (.var rfl)))
  | app _ _ hf hu =>
    obtain ⟨v, kv, vf⟩ := hf env
    obtain ⟨x, kx, xu⟩ := hu env
    exact ⟨.app v x, .app kv kx, .app (atIndex vf kx) xu⟩

theorem closed (h : SimplyTyped [] m a) :
    ∃ x, HasKind d x (indexKind a) ∧ HasType d e m (realizes a x) :=
  fundamental (s := Ty.var) h (fun _ _ loc => by simp at loc)

/-- The type action of K with discarded argument type q. -/
def push (q : Ty) := Ty.abs .star (.arr (q.rename Nat.succ) (.var 0))
def supplier (q : Ty) := Ty.all .star (.arr (.var 0) (.arr (q.rename Nat.succ) (.var 0)))
def endo (i : Nat) := SimpleTy.arr (.atom i) (.atom i)

private theorem pushKind (kq : HasKind d q .star) : HasKind d (push q) (.arr .star .star) :=
  .abs (.arr (Q001Basis.kindRen (r := Nat.succ) kq (fun _ _ e => e)) (.var rfl))

theorem kestrelSupplier (kq : HasKind d q .star) :
    HasType d e Term.kestrel (supplier q) :=
  .gen (.lam (.var rfl) (.lam (Q001Basis.kindRen (r := Nat.succ) kq (fun _ _ h => h)) (.var rfl (.var rfl))))

private theorem pushConversion (q : Ty) : Conv (realizes (endo i) (push q)) (supplier q) :=
  .all (.arr .refl (freshBeta .star _))

/-- The same supplier domain works for every client, and for any discarded argument type. -/
theorem kestrelDomain (h : SimplyTyped [] m (.arr (endo i) t)) (kq : HasKind d q .star) :
    ∃ z, HasType d e m (.arr (supplier q) z) ∧ HasType d e (.app m Term.kestrel) z := by
  obtain ⟨f, kf, hm⟩ := closed (d := d) (e := e) h
  have idx : HasKind d (push q) (indexKind (endo i)) := pushKind kq
  have k : HasType d e Term.kestrel (supplier q) := kestrelSupplier kq
  have op := HasType.conv (atIndex hm idx) (.arr (pushConversion q) .refl)
    (.arr (Q012.resultKind k) (realizesKind t (.app kf idx)))
  exact ⟨_, op, .app op k⟩

theorem noForcedCycle (h : SimplyTyped [] m (.arr (endo i) t)) :
    ¬ Q050CycleConsumer.ForcesCycle m := by
  have kp : HasKind [] Q010.domain .star := .all (.arr (.var rfl) (.var rfl))
  obtain ⟨_,op,_⟩ := kestrelDomain (e := []) h kp
  exact fun all => Q050CycleConsumer.rejectsK (all _ _ op) (kestrelSupplier kp)

theorem target (h : SimplyTyped [] m (.arr (endo i) t)) :
    Omega.Typable (.app m Term.kestrel) := by
  have kp : HasKind [] Q010.domain .star := .all (.arr (.var rfl) (.var rfl))
  obtain ⟨z, _, typed⟩ := kestrelDomain (e := []) h kp
  exact ⟨[], [], z, by simp, typed⟩

/-- In the positive system all source atoms may be interpreted by the guarded stream. -/
def sourceType : SimpleTy → Positive.Ty
  | .atom _ => Q049KCycle.stream
  | .arr a b => .arr (sourceType a) (sourceType b)

private theorem sourceValid (a : SimpleTy) : Positive.valid (sourceType a) = true := by
  induction a with
  | atom => rfl
  | arr _ _ ha hb => simp [sourceType, Positive.valid, ha, hb]

theorem sourceClient (h : SimplyTyped g m a) :
    Positive.HasType (g.map sourceType) m (sourceType a) := by
  induction h with
  | var e => exact .var (by simp [e]) (sourceValid _)
  | lam h ih => exact .lam (sourceValid _) ih
  | app _ _ hf hu => exact .app hf hu

theorem positive (h : SimplyTyped [] m (.arr (endo i) t)) :
    Positive.HasType [] (.app m Term.kestrel) (sourceType t) :=
  .app (sourceClient h) Q049KCycle.positiveEndomorphism

/-- Even if the closed operator mentions other opaque recursive types, a fold/unfold-free
    positive proof at the prescribed stream input suffices. -/
theorem opaqueStreamClient (h : Q016Identity.Ordinary [] m
    (.arr (.arr Q049KCycle.stream Q049KCycle.stream) a)) :
    Omega.Typable (.app m Term.kestrel) ∧ ¬ Q050CycleConsumer.ForcesCycle m := by
  have simple := Q031FixedObserver.simplyTypedOfOrdinary h
  exact ⟨target (i := 0) simple, noForcedCycle (i := 0) simple⟩

end Problem5.Work.Q053IndexedClients
