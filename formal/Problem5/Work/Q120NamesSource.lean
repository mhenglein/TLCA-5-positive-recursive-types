import Problem5.Work.Q120Named
import Problem5.Work.Q120Names

namespace Problem5.Work.Q120NamesSource
open Q007.Named (Ty valid sameSign)
open Q006NormalAssignment (SameVar)

/-! A spelling of the positive rules with explicit capture-avoiding
substitution. Term binders remain de Bruijn indices. The two original
indexed judgments do not depend on these auxiliary relations. -/

def free : Ty → Nat → Prop
  | .var y, x => y = x
  | .arr a b, x => free a x ∨ free b x
  | .mu y b, x => x ≠ y ∧ free b x

inductive Alpha : List (Nat × Nat) → Ty → Ty → Prop where
  | var : SameVar p x y → Alpha p (.var x) (.var y)
  | arr : Alpha p a c → Alpha p b d → Alpha p (.arr a b) (.arr c d)
  | mu : Alpha ((x,y)::p) a b → Alpha p (.mu x a) (.mu y b)

/-- Substitution of s for x. An unchanged subtree covers shadowing.
A conflicting binder can first be renamed. -/
inductive Replace (x : Nat) (s : Ty) : Ty → Ty → Prop where
  | hit : Replace x s (.var x) s
  | miss : y ≠ x → Replace x s (.var y) (.var y)
  | arr : Replace x s a c → Replace x s b d → Replace x s (.arr a b) (.arr c d)
  | unchanged : (¬ free a x) → Replace x s a a
  | mu : y ≠ x → (¬ free s y) → Replace x s a b → Replace x s (.mu y a) (.mu y b)
  | alpha : Alpha [] a a' → Replace x s a' b' → Alpha [] b' b → Replace x s a b

inductive ContextAlpha : List Ty → List Ty → Prop where
  | nil : ContextAlpha [] []
  | cons : Alpha [] a b → ContextAlpha g h → ContextAlpha (a::g) (b::h)

inductive Assign : List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → valid a = true → Assign g (.var i) a
  | lam : valid a = true → Assign (a::g) m b → Assign g (.lam m) (.arr a b)
  | app : Assign g f (.arr a b) → Assign g u a → Assign g (.app f u) b
  | fold : valid (.mu x b) = true → Replace x (.mu x b) b a →
      Assign g m a → Assign g m (.mu x b)
  | unfold : Replace x (.mu x b) b a → Assign g m (.mu x b) → Assign g m a
  | alpha : Assign g m a → ContextAlpha g h → Alpha [] a b → Assign h m b

def NamedPositive (m : Term) := ∃ g a, (∀ t ∈ g, valid t = true) ∧ Assign g m a

private def bind (ρ : Nat → Nat) (x y : Nat) := if y = x then 0 else ρ y + 1

def code (ρ : Nat → Nat) : Ty → Positive.Ty
  | .var y => .var (ρ y)
  | .arr a b => .arr (code ρ a) (code ρ b)
  | .mu x b => .mu (code (bind ρ x) b)

private def Inj (ρ : Nat → Nat) := ∀ i j, ρ i = ρ j → i = j

private theorem extend (h : Inj ρ) (x : Nat) : Inj (bind ρ x) := by
  intro a b eq
  by_cases i : a = x <;> by_cases j : b = x <;> simp [bind,i,j] at eq
  · exact i.trans j.symm
  · exact h a b eq

private theorem absent (a : Ty) (p : Bool) (none : ∀ j, ρ j ≠ i) :
    Positive.sameSign i p (code ρ a) = true := by
  induction a generalizing ρ i p with
  | var j => simp [code,Positive.sameSign,none j]
  | arr a b l r => exact Bool.and_eq_true_iff.mpr ⟨l _ none,r _ none⟩
  | mu x b ih =>
    apply ih
    intro j
    simp only [bind]
    split
    · omega
    · exact fun e => none j (Nat.succ.inj e)

private theorem sign (a : Ty) (h : Inj ρ) (x : Nat) (p : Bool) :
    Positive.sameSign (ρ x) p (code ρ a) = sameSign x p a := by
  induction a generalizing ρ p with
  | var y =>
    by_cases eq : x = y
    · simp [code,sameSign,Positive.sameSign,eq]
    · have ne : ρ y ≠ ρ x := fun e => eq (h x y e.symm)
      simp [code,sameSign,Positive.sameSign,eq,ne]
  | arr a b l r => exact congr (congrArg Bool.and (l h _)) (r h _)
  | mu y b ih =>
    rw [sameSign,code,Positive.sameSign]
    by_cases eq : x = y
    · subst y
      rw [if_pos rfl]
      apply absent
      intro j
      by_cases same : j = x
      · simp [bind,same]
      · simp [bind,same,show ρ j ≠ ρ x from fun e => same (h _ _ e)]
    · rw [if_neg eq]
      simpa only [bind,if_neg eq] using ih (extend h y) p

private theorem validity (a : Ty) (h : Inj ρ) : Positive.valid (code ρ a) = valid a := by
  induction a generalizing ρ with
  | var => rfl
  | arr a b l r => exact congr (congrArg Bool.and (l h)) (r h)
  | mu x b ih =>
    have ok := extend h x
    have same : bind ρ x x = 0 := by simp [bind]
    have marks := sign b ok x true
    rw [same] at marks
    exact congr (congrArg Bool.and (ih ok)) marks

private theorem arrows (x : a = b) (y : c = d) : Positive.Ty.arr a c = .arr b d :=
  congr (congrArg Positive.Ty.arr x) y

private theorem alphaAt (e : Alpha p a b)
    (matchVar : ∀ i j, SameVar p i j → ρ i = τ j) : code ρ a = code τ b := by
  induction e generalizing ρ τ with
  | var s => exact congrArg Positive.Ty.var (matchVar _ _ s)
  | arr _ _ l r => exact arrows (l matchVar) (r matchVar)
  | mu _ ih =>
    apply congrArg Positive.Ty.mu
    apply ih
    intro i j s
    cases s with
    | here => simp [bind]
    | skip l r h => simp [bind,l,r,matchVar _ _ h]

theorem alphaCode (e : Alpha [] a b) (ρ : Nat → Nat) : code ρ a = code ρ b :=
  alphaAt e (fun _ _ h => by cases h; rfl)

private theorem liftName (a : Ty) (s : Nat → Nat)
    (eq : ∀ i, free a i → s (ρ i) = τ i) : (code ρ a).rename s = code τ a := by
  induction a generalizing ρ τ s with
  | var x => exact congrArg Positive.Ty.var (eq x rfl)
  | arr a b l r =>
    exact arrows (l s (fun i hi => eq i (.inl hi)))
      (r s (fun i hi => eq i (.inr hi)))
  | mu x b ih =>
    apply congrArg Positive.Ty.mu
    apply ih
    intro i hi
    by_cases e : i = x
    · simp [bind,e,upRen]
    · simp [bind,e,upRen,eq i ⟨e,hi⟩]

private def liftSub (σ : Nat → Positive.Ty) : Nat → Positive.Ty
  | 0 => .var 0
  | i+1 => (σ i).rename Nat.succ

private theorem fixed (a : Ty) (σ : Nat → Positive.Ty)
    (eq : ∀ i, free a i → σ (ρ i) = .var (τ i)) : (code ρ a).subst σ = code τ a := by
  induction a generalizing ρ τ σ with
  | var x => exact eq x rfl
  | arr a b l r =>
    exact arrows (l σ (fun i hi => eq i (.inl hi)))
      (r σ (fun i hi => eq i (.inr hi)))
  | mu x b ih =>
    apply congrArg Positive.Ty.mu
    apply ih (liftSub σ)
    intro i hi
    by_cases e : i = x
    · simp [bind,e,liftSub]
    · simp [bind,e,liftSub,eq i ⟨e,hi⟩,Positive.Ty.rename]

private theorem replaced (e : Replace x s a b) (hit : σ (ρ x) = code τ s)
    (rest : ∀ i, i ≠ x → σ (ρ i) = .var (τ i)) : (code ρ a).subst σ = code τ b := by
  induction e generalizing ρ τ σ with
  | hit => exact hit
  | miss ne => exact rest _ ne
  | arr _ _ l r => exact arrows (l hit rest) (r hit rest)
  | unchanged fresh =>
    exact fixed _ _ (fun i h => rest i (fun eq => fresh (eq ▸ h)))
  | @mu y a b ne fresh _ ih =>
    apply congrArg Positive.Ty.mu
    apply ih (σ := liftSub σ)
    · have same : bind ρ y x = ρ x + 1 := by simp [bind,Ne.symm ne]
      rw [same,liftSub,hit]
      apply liftName
      intro i hi
      have diff : i ≠ y := fun e => fresh (e ▸ hi)
      simp [bind,diff]
    · intro i diff
      by_cases same : i = y
      · simp [bind,same,liftSub]
      · simp [bind,same,liftSub,rest i diff,Positive.Ty.rename]
  | alpha l _ r ih => rw [alphaCode l,ih hit rest,alphaCode r]

theorem unfoldCode (e : Replace x (.mu x b) b u) (ρ : Nat → Nat) :
    Positive.unfoldBody (code (bind ρ x) b) = code ρ u := by
  apply replaced e
  · simp [bind,code]
  · intro i ne
    simp [bind,ne]

private theorem context (e : ContextAlpha g h) : g.map (code id) = h.map (code id) := by
  induction e with
  | nil => rfl
  | cons same _ ih => simp [alphaCode same id,ih]

private theorem ok (v : valid a = true) : Positive.valid (code id a) = true :=
  (validity a (ρ := id) (fun _ _ h => h)).trans v

theorem assignment (h : Assign g m a) : Positive.HasType (g.map (code id)) m (code id a) := by
  induction h with
  | var loc v => exact .var (by simp [List.getElem?_map,loc]) (ok v)
  | lam v _ ih => exact .lam (ok v) ih
  | app _ _ f u => exact .app f u
  | fold v e _ ih =>
    apply Positive.HasType.fold (ok v)
    rw [unfoldCode e]
    exact ih
  | unfold e _ ih =>
    rw [← unfoldCode e]
    exact .unfold ih
  | alpha _ ctx same ih => rwa [← context ctx,← alphaCode same id]

theorem indexed (h : NamedPositive m) : Positive.Typable m := by
  obtain ⟨g,a,validCtx,ha⟩ := h
  refine ⟨_,_,?_,assignment ha⟩
  intro t mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  exact ok (validCtx b hb)

open Q120Named (o stream R H)

private theorem sub : Replace 1 R stream (.arr o R) := .arr (.miss (by decide)) .hit

private theorem callback (g : List Ty) : Assign g Q110Minimum.callback (.arr H H) := by
  apply Assign.lam rfl
  apply Assign.lam rfl
  apply Assign.app (a := R) (.var rfl rfl)
  apply Assign.app (a := o)
  · exact .unfold sub (.var rfl rfl)
  · apply Assign.app (a := R) (.var rfl rfl)
    exact .fold rfl sub (.lam rfl (.var rfl rfl))

theorem witnesses :
    Assign [] Q110Minimum.witness (.arr H H) ∧ Assign [] Q120Pair.second (.arr H H) := by
  constructor
  · apply Assign.lam rfl
    apply Assign.app (a := .arr H H) _ (callback _)
    apply Assign.lam rfl
    exact .app (a := H) (.var rfl rfl) (.app (a := H) (.var rfl rfl) (.var rfl rfl))
  · apply Assign.app (a := .arr H H) _ (callback _)
    apply Assign.lam rfl
    apply Assign.lam rfl
    exact .app (a := H) (.var rfl rfl) (.app (a := H) (.var rfl rfl) (.var rfl rfl))

/-- Substituting Y for X in μY.X must leave Y free. -/
theorem freshening : Replace 0 (.var 1) (.mu 1 (.var 0)) (.mu 2 (.var 1)) := by
  refine .alpha (a' := .mu 2 (.var 0)) (b' := .mu 2 (.var 1)) ?_ ?_ ?_
  · exact .mu (.var (.skip (by decide) (by decide) .free))
  · exact .mu (by decide) (show ¬ (1 : Nat) = 2 by decide) .hit
  · exact .mu (.var (.skip (by decide) (by decide) .free))

theorem noCapture : ¬ Replace 0 (.var 1) (.mu 1 (.var 0)) (.mu 1 (.var 1)) := by
  intro e
  have bad := replaced e (ρ := id) (τ := id)
    (σ := fun i => if i = 0 then Positive.Ty.var 1 else .var i)
    rfl (fun i hi => by simp [hi])
  contradiction

/-- Transfer the classification using only the required source direction.
The target concerns named representatives of precisely this closed α-class. -/
theorem transfer (answer : ∀ t, Q120Pair.IsAnswer t ↔ t = Q110Minimum.witness ∨ t = Q120Pair.second)
    (m : Term) :
    (Q001Basis.InScope 0 m ∧ Q039LinearExpansion.nodes m = 18 ∧
      NamedPositive m ∧ ¬ Q120Names.NamedTyping m) ↔
    m = Q110Minimum.witness ∨ m = Q120Pair.second := by
  constructor
  · rintro ⟨sc,sz,hp,hn⟩
    exact (answer m).mp ⟨sc,sz,indexed hp,fun ht => hn (Q120Names.named sc ht)⟩
  · intro whichever
    obtain ⟨sc,sz,_,impossible⟩ := (answer m).mpr whichever
    refine ⟨sc,sz,?_,fun ht => impossible (Q120Names.indexed ht)⟩
    rcases whichever with rfl | rfl
    · exact ⟨[],_,by simp,witnesses.1⟩
    · exact ⟨[],_,by simp,witnesses.2⟩

end Problem5.Work.Q120NamesSource
