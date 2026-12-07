import Problem5.Work.Q071Principal
import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q068OneWayK

open Omega Q013 Q001Basis

/-- The shared parameter occurs only as the head of a call with at least one argument. -/
inductive Client where
  | var (i : Nat)
  | lam (body : Client)
  | app (fn arg : Client)
  | call (arg : Client)

def Client.surface : Client → Nat → (Nat → Nat) → Term
  | .var i, _, r => .var (r i)
  | .lam b, j, r => .lam (b.surface (j+1) (upRen r))
  | .app f u, j, r => .app (f.surface j r) (u.surface j r)
  | .call u, j, r => .app (.var j) (u.surface j r)

/-- Contract the first argument of each marked K. Further applications remain literal. -/
def Client.expanded : Client → (Nat → Nat) → Term
  | .var i, r => .var (r i)
  | .lam b, r => .lam (b.expanded (upRen r))
  | .app f u, r => .app (f.expanded r) (u.expanded r)
  | .call u, r => .lam (u.expanded (Nat.succ ∘ r))

def Client.bind (b : Client) (supplier : Term) :=
  Term.app (.lam (b.surface 0 Nat.succ)) supplier

/-- One closed declaration for all occurrences, including calls underneath kind generalization. -/
abbrev scheme : Ty := .all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))

theorem schemeKind : HasKind d scheme .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

theorem kestrelScheme : HasType d g Term.kestrel scheme :=
  .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))

private theorem callAt (decl : HasType d g k scheme) (ht : HasType d g u t)
    (ka : HasKind d a .star) : HasType d g (.app k u) (.arr a t) := by
  have k1 := decl.inst (Q012.resultKind ht)
  have k2 := k1.inst ka
  apply HasType.app (a := t) _ ht
  simpa [scheme, instantiate, Ty.subst, liftSub, Q006Confluence.tySR,
    Q006Confluence.tyIdentity] using k2

private theorem restore (h : HasType d old m t) (c : Client) (s r : Nat → Nat) (j : Nat)
    (same : m = c.expanded s) (keep : ∀ i, old[s i]? = new[r i]?)
    (decl : new[j]? = some scheme) : HasType d new (c.surface j r) t := by
  induction h generalizing c s r j new with
  | var found kt =>
    cases c with
    | var i => cases same; exact .var ((keep i).symm.trans found) kt
    | lam | app | call => cases same
  | lam ka body ih =>
    cases c with
    | var | app => cases same
    | lam b =>
      cases same
      apply HasType.lam ka
      apply ih b (upRen s) (upRen r) (j+1) rfl _ decl
      intro i
      cases i with
      | zero => rfl
      | succ i => exact keep i
    | call u =>
      cases same
      have arg := ih u (Nat.succ ∘ s) r j rfl (fun i => keep i) decl
      exact callAt (.var decl schemeKind) arg ka
  | app _ _ ihf ihu =>
    cases c with
    | var | lam | call => cases same
    | app f u =>
      cases same
      exact .app (ihf f s r j rfl keep decl) (ihu u s r j rfl keep decl)
  | gen _ ih =>
    apply HasType.gen
    apply ih c s r j same
    · intro i
      simp [List.getElem?_map,keep i]
    · simp [List.getElem?_map,decl,scheme,Ty.rename,upRen]
  | inst _ ka ih => exact .inst (ih c s r j same keep decl) ka
  | conv _ eq kt ih => exact .conv (ih c s r j same keep decl) eq kt

/-- Rebuild the original literal application at the same type and in the same environment. -/
theorem restoreSupplier (c : Client) (ht : HasType d g (c.expanded id) t)
    (sup : HasType d g u scheme) : HasType d g (c.bind u) t :=
  .app (.lam schemeKind (restore ht c id Nat.succ 0 rfl (fun _ => rfl) rfl)) sup

private theorem renameExpanded (c : Client) (s r : Nat → Nat) :
    renameTerm r (c.expanded s) = c.expanded (r ∘ s) := by
  induction c generalizing s r with
  | var => rfl
  | app _ _ ihf ihu => simp [Client.expanded,renameTerm,ihf,ihu]
  | lam _ ih =>
    simp only [Client.expanded,renameTerm,ih]
    congr 2
    funext i
    cases i <;> rfl
  | call _ ih =>
    simp only [Client.expanded,renameTerm,ih]
    rfl

private theorem contracted (c : Client) (sub : Nat → Term) (j : Nat) (r s : Nat → Nat)
    (k : sub j = Term.kestrel) (vars : ∀ i, sub (r i) = .var (s i)) :
    Steps (substTerm sub (c.surface j r)) (c.expanded s) := by
  induction c generalizing sub j r s with
  | var i => simp [Client.surface,Client.expanded,substTerm,vars,Steps.refl]
  | app _ _ ihf ihu => exact appSteps (ihf sub j r s k vars) (ihu sub j r s k vars)
  | lam _ ih =>
    apply lamSteps
    apply ih _ (j+1) (upRen r) (upRen s)
    · change renameTerm Nat.succ (sub j) = Term.kestrel
      rw [k]
      rfl
    · intro i
      cases i with
      | zero => rfl
      | succ i =>
        change renameTerm Nat.succ (sub (r i)) = .var (s i + 1)
        rw [vars]
        rfl
  | call u ih =>
    change Steps (.app (sub j) (substTerm sub (u.surface j r))) _
    rw [k]
    apply appendSteps (appSteps Steps.refl (ih sub j r s k vars))
    apply Steps.next Beta.root
    change Steps (.lam (renameTerm Nat.succ (u.expanded s))) _
    rw [renameExpanded]
    exact .refl

theorem contracts (c : Client) : Steps (c.bind Term.kestrel) (c.expanded id) :=
  .next Beta.root (contracted c _ 0 Nat.succ id rfl (fun _ => rfl))

/-- All Fω result types agree; no bound on rank, occurrence count or nesting. -/
theorem kestrelIff (c : Client) (good : Q015Reduction.Good d g) :
    HasType d g (c.bind Term.kestrel) t ↔ HasType d g (c.expanded id) t := by
  constructor
  · intro ht
    have go {m n} (steps : Steps m n) : HasType d g m t → HasType d g n t := by
      induction steps with
      | refl => exact id
      | next step _ ih => exact fun h => ih (Q015Reduction.subjectReduction h good step)
    exact go (contracts c) ht
  · exact fun ht => restoreSupplier c ht kestrelScheme

/-- A graph test on the contracted client suffices for the literal unreduced program. -/
theorem ofNoLinks (c : Client) (scope : Q062PrincipalGraph.RawBounded 0 (c.expanded id))
    (none : ∀ i j, ¬Q071Principal.Linked (c.expanded id) i j)
    (sup : HasType [] [] u scheme) : ∃ t, HasType [] [] (c.bind u) t := by
  obtain ⟨t,_,typed⟩ := Q071Principal.closedNoLinks scope none
  exact ⟨t,restoreSupplier c (Q043ConsumerSets.embed typed) sup⟩

/-- Mark any finite sequence of guarded K contractions under arbitrary term contexts. -/
inductive Replay : Term → Term → Prop where
  | keep : Replay m m
  | guarded (c : Client) : Replay (c.bind Term.kestrel) (c.expanded id)
  | lam : Replay m n → Replay (.lam m) (.lam n)
  | app : Replay f f' → Replay u u' → Replay (.app f u) (.app f' u')
  | trans : Replay m n → Replay n p → Replay m p

private theorem underLam (h : HasType d g z a) (same : z = .lam n)
    (back : ∀ {d g t}, HasType d g n t → HasType d g m t) : HasType d g (.lam m) a := by
  induction h with
  | var | app => cases same
  | lam ka body => cases same; exact .lam ka (back body)
  | gen _ ih => exact .gen (ih same)
  | inst _ ka ih => exact .inst (ih same) ka
  | conv _ eq ka ih => exact .conv (ih same) eq ka

private theorem underApp (h : HasType d g z a) (same : z = .app f' u')
    (left : ∀ {d g t}, HasType d g f' t → HasType d g f t)
    (right : ∀ {d g t}, HasType d g u' t → HasType d g u t) : HasType d g (.app f u) a := by
  induction h with
  | var | lam => cases same
  | app hf hu => cases same; exact .app (left hf) (right hu)
  | gen _ ih => exact .gen (ih same)
  | inst _ ka ih => exact .inst (ih same) ka
  | conv _ eq ka ih => exact .conv (ih same) eq ka

theorem Replay.restore (h : Replay m n) (ht : HasType d g n t) : HasType d g m t := by
  induction h generalizing d g t with
  | keep => exact ht
  | guarded c => exact restoreSupplier c ht kestrelScheme
  | lam _ ih => exact underLam ht rfl (fun z => ih z)
  | app _ _ ihf ihu => exact underApp ht rfl (fun z => ihf z) (fun z => ihu z)
  | trans _ _ ih1 ih2 => exact ih1 (ih2 ht)

theorem Replay.steps (h : Replay m n) : Steps m n := by
  induction h with
  | keep => exact .refl
  | guarded c => exact contracts c
  | lam _ ih => exact lamSteps ih
  | app _ _ ihf ihu => exact appSteps ihf ihu
  | trans _ _ ih1 ih2 => exact appendSteps ih1 ih2

/-- Test a residual's least graph, then reconstruct the original whole term. -/
theorem Replay.ofNoLinks (h : Replay m n) (scope : Q062PrincipalGraph.RawBounded 0 n)
    (none : ∀ i j, ¬Q071Principal.Linked n i j) : ∃ t, HasType [] [] m t := by
  obtain ⟨t,_,typed⟩ := Q071Principal.closedNoLinks scope none
  exact ⟨t,h.restore (Q043ConsumerSets.embed typed)⟩

open Q039LinearExpansion (Context contract)

theorem Replay.inContext (C : Context) (h : Replay m n) : Replay (C.fill m) (C.fill n) := by
  induction C with
  | hole => exact h
  | lam _ ih => exact .lam ih
  | left _ _ ih => exact .app ih .keep
  | right _ _ ih => exact .app .keep ih

private theorem stepsIn (C : Context) (h : Steps m n) : Steps (C.fill m) (C.fill n) := by
  induction C with
  | hole => exact h
  | lam _ ih => exact lamSteps ih
  | left _ _ ih => exact appSteps ih .refl
  | right _ _ ih => exact appSteps .refl ih

/-- Invert just the outer beta step at a marked site, at its whole-program result type. -/
theorem inverseKContraction (C : Context) (c : Client) (good : Q015Reduction.Good d g)
    (ht : HasType d g (C.fill (contract (c.surface 0 Nat.succ) Term.kestrel)) t) :
    HasType d g (C.fill (c.bind Term.kestrel)) t := by
  have localSteps : Steps (contract (c.surface 0 Nat.succ) Term.kestrel) (c.expanded id) :=
    contracted c _ 0 Nat.succ id rfl (fun _ => rfl)
  have go {m n} (steps : Steps m n) : HasType d g m t → HasType d g n t := by
    induction steps with
    | refl => exact id
    | next step _ ih => exact fun h => ih (Q015Reduction.subjectReduction h good step)
  exact (Replay.inContext C (.guarded c)).restore (go (stepsIn C localSteps) ht)

end Problem5.Work.Q068OneWayK
