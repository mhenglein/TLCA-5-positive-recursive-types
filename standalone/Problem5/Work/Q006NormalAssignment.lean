import Problem5.Work.Q025UniversalDomains

/-! A named presentation of Curry-style Fω. This direction suffices to transport
a negative result to ordinary named terms. Constructor variables and term
variables have separate name spaces. See KRTU99 §3.1 and ASFP13 Figs. 1–3. -/

namespace Problem5.Work.Q006NormalAssignment

open Omega
open Q006Confluence (tyRR tySR tyRS tyIdentity)

inductive Expr where
  | var (x : Nat)
  | arr (a b : Expr)
  | app (a b : Expr)
  | abs (x : Nat) (k : Kind) (a : Expr)
  | all (x : Nat) (k : Kind) (a : Expr)

def update (ρ : Nat → α) (x : Nat) (v : α) (y : Nat) := if y = x then v else ρ y
def bind (ρ : Nat → Ty) (x : Nat) := update (fun y => (ρ y).rename Nat.succ) x (.var 0)

def Expr.code (a : Expr) (ρ : Nat → Ty) : Ty :=
  match a with
  | .var x => ρ x
  | .arr a b => .arr (a.code ρ) (b.code ρ)
  | .app a b => .app (a.code ρ) (b.code ρ)
  | .abs x k a => .abs k (a.code (bind ρ x))
  | .all x k a => .all k (a.code (bind ρ x))

def Expr.free (a : Expr) (x : Nat) : Prop :=
  match a with
  | .var y => y = x
  | .app a b | .arr a b => a.free x ∨ b.free x
  | .abs y _ a | .all y _ a => x ≠ y ∧ a.free x

private theorem codeExt (a : Expr) (h : ∀ i, a.free i → ρ i = τ i) :
    a.code ρ = a.code τ := by
  induction a generalizing ρ τ with
  | var x => exact h _ rfl
  | arr a b l r | app a b l r =>
    simp only [Expr.code]
    congr 1
    · exact l (fun i hi => h i (.inl hi))
    · exact r (fun i hi => h i (.inr hi))
  | abs x k a ih | all x k a ih =>
    simp only [Expr.code]; congr 1
    apply ih
    intro i hi
    by_cases e : i = x
    · simp [bind,update,e]
    · simp [bind,update,e,h i ⟨e,hi⟩]

private theorem codeRen (a : Expr) (ρ : Nat → Ty) (r : Nat → Nat) :
    (a.code ρ).rename r = a.code (fun i => (ρ i).rename r) := by
  induction a generalizing ρ r with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Expr.code,Ty.rename,l,u]
  | abs x k a ih | all x k a ih =>
    simp only [Expr.code,Ty.rename,ih]; congr 1
    apply codeExt
    intro i _
    by_cases e : i=x
    · simp [bind,update,e,Ty.rename,upRen]
    · simp [bind,update,e,tyRR,upRen]

private theorem codeSub (a : Expr) (ρ : Nat → Ty) (s : Nat → Ty) :
    (a.code ρ).subst s = a.code (fun i => (ρ i).subst s) := by
  induction a generalizing ρ s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Expr.code,Ty.subst,l,u]
  | abs x k a ih | all x k a ih =>
    simp only [Expr.code,Ty.subst,ih]; congr 1
    apply codeExt
    intro i _
    by_cases e : i=x
    · simp [bind,update,e,Ty.subst,liftSub]
    · simp [bind,update,e,tySR,tyRS,liftSub]

private theorem freshCode {s : Expr} (h : ¬s.free x) (ρ : Nat → Ty) :
    s.code (bind ρ x) = (s.code ρ).rename Nat.succ := by
  rw [codeRen]
  apply codeExt
  intro i hi
  have ne : i ≠ x := fun e => h (e ▸ hi)
  simp [bind,update,ne]

/-- Two occurrences denote corresponding binders, or the same free name. -/
inductive SameVar : List (Nat × Nat) → Nat → Nat → Prop where
  | free : SameVar [] x x
  | here : SameVar ((x,y)::pairs) x y
  | skip : i ≠ x → j ≠ y → SameVar pairs i j → SameVar ((x,y)::pairs) i j

inductive Alpha : List (Nat × Nat) → Expr → Expr → Prop where
  | var : SameVar p x y → Alpha p (.var x) (.var y)
  | app : Alpha p a c → Alpha p b d → Alpha p (.app a b) (.app c d)
  | arr : Alpha p a c → Alpha p b d → Alpha p (.arr a b) (.arr c d)
  | all : Alpha ((x,y)::p) a b → Alpha p (.all x k a) (.all y k b)
  | abs : Alpha ((x,y)::p) a b → Alpha p (.abs x k a) (.abs y k b)

private theorem alphaAt (a : Alpha p t u)
    (matchVar : ∀ i j, SameVar p i j → ρ i = τ j) : t.code ρ = u.code τ := by
  induction a generalizing ρ τ with
  | var h => exact matchVar _ _ h
  | arr _ _ l r | app _ _ l r => simp [Expr.code,l matchVar,r matchVar]
  | all _ ih | abs _ ih =>
    simp only [Expr.code]; congr 1
    apply ih
    intro i j h
    cases h with
    | here => simp [bind,update]
    | skip hi hj h => simp [bind,update,hi,hj,matchVar _ _ h]

theorem alphaCode (same : Alpha [] t u) (ρ : Nat → Ty) : t.code ρ = u.code ρ :=
  alphaAt same (fun _ _ h => by cases h; rfl)

/-- Standard capture-free substitution. A binder may first be renamed by α.
A binder of the substituted name stops the substitution. -/
inductive Replace (x : Nat) (s : Expr) : Expr → Expr → Prop where
  | hit : Replace x s (.var x) s
  | miss : y ≠ x → Replace x s (.var y) (.var y)
  | arr : Replace x s a c → Replace x s b d → Replace x s (.arr a b) (.arr c d)
  | app : Replace x s a c → Replace x s b d → Replace x s (.app a b) (.app c d)
  | unchanged : (¬ a.free x) → Replace x s a a
  | all : y ≠ x → (¬ s.free y) → Replace x s a b → Replace x s (.all y k a) (.all y k b)
  | abs : y ≠ x → (¬ s.free y) → Replace x s a b → Replace x s (.abs y k a) (.abs y k b)
  | alpha : Alpha [] a a' → Replace x s a' b' → Alpha [] b' b → Replace x s a b

private theorem replaceAt (h : Replace x s a b) (ρ : Nat → Ty) :
    b.code ρ = a.code (update ρ x (s.code ρ)) := by
  induction h generalizing ρ with
  | hit => simp [Expr.code,update]
  | miss ne => simp [Expr.code,update,ne]
  | arr _ _ l r | app _ _ l r => simp [Expr.code,l,r]
  | unchanged fresh =>
    apply codeExt
    intro i hi
    have ne : i≠x := fun e => fresh (e ▸ hi)
    simp [update,ne]
  | @all y a b k ne fresh _ ih | @abs y a b k ne fresh _ ih =>
    simp only [Expr.code,ih,freshCode fresh]; congr 1
    apply codeExt
    intro i _
    by_cases ex : i=x <;> by_cases ey : i=y <;> simp_all [bind,update]
  | alpha h _ j ih => rw [←alphaCode j,ih,←alphaCode h]

theorem replaceCode (h : Replace x s a b) (ρ : Nat → Ty) :
    b.code ρ = instantiate (a.code (bind ρ x)) (s.code ρ) := by
  rw [replaceAt h,instantiate,codeSub]
  apply codeExt
  intro i _
  by_cases e : i=x
  · simp [e,bind,update,Ty.subst]
  · simp [e,bind,update,tySR,tyIdentity]


/-- Constructor equality is αβ conversion. Conversion does not rewrite the subject. -/
inductive Equal : Expr → Expr → Prop where
  | alpha : Alpha [] a b → Equal a b
  | refl : Equal a a
  | sym : Equal a b → Equal b a
  | trans : Equal a b → Equal b c → Equal a c
  | beta : Replace x s a b → Equal (.app (.abs x k a) s) b
  | app : Equal a c → Equal b d → Equal (.app a b) (.app c d)
  | arr : Equal a c → Equal b d → Equal (.arr a b) (.arr c d)
  | all : Equal a b → Equal (.all x k a) (.all x k b)
  | abs : Equal a b → Equal (.abs x k a) (.abs x k b)

theorem equalCode (h : Equal a b) (ρ : Nat → Ty) : Conv (a.code ρ) (b.code ρ) := by
  induction h generalizing ρ with
  | alpha same => rw [alphaCode same]; exact .refl
  | refl => exact .refl
  | sym _ ih => exact (ih ρ).sym
  | trans _ _ l r => exact (l ρ).trans (r ρ)
  | beta h => rw [replaceCode h]; exact .beta
  | app _ _ l r => exact .app (l ρ) (r ρ)
  | arr _ _ l r => exact .arr (l ρ) (r ρ)
  | all _ ih => exact .all (ih _)
  | abs _ ih => exact .abs (ih _)

/-- Lookup in a finite named context, with the nearest declaration first. -/
inductive Entry (x : Nat) : List (Nat × α) → α → Prop where
  | here : Entry x ((x,v)::g) v
  | there : x ≠ y → Entry x g a → Entry x ((y,v)::g) a

def index (x : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => if x=y then 0 else index x ys + 1

private theorem indexEntry {g : List (Nat × α)} (entry : Entry x g a) (f : α → β) :
    (g.map (fun p => f p.2))[index x (g.map Prod.fst)]? = some (f a) := by
  induction entry with
  | here => simp [index]
  | there ne _ ih => simpa [index,ne] using ih f

inductive Kinding : List (Nat × Kind) → Expr → Kind → Prop where
  | var : Entry x Δ k → Kinding Δ (.var x) k
  | arr : Kinding Δ a .star → Kinding Δ b .star → Kinding Δ (.arr a b) .star
  | app : Kinding Δ a (.arr k j) → Kinding Δ b k → Kinding Δ (.app a b) j
  | abs : Kinding ((x,k)::Δ) a j → Kinding Δ (.abs x k a) (.arr k j)
  | all : Kinding ((x,k)::Δ) a .star → Kinding Δ (.all x k a) .star

def Reads (Δ : List (Nat × Kind)) (d : List Kind) (ρ : Nat → Ty) : Prop :=
  ∀ x k, Entry x Δ k → HasKind d (ρ x) k

private theorem readsBind (h : Reads Δ d ρ) (x : Nat) (k : Kind) :
    Reads ((x,k)::Δ) (k::d) (bind ρ x) := by
  intro y j entry
  cases entry with
  | here => simp only [bind,update]; exact .var rfl
  | there ne old =>
    simp only [bind,update,if_neg ne]
    exact Q001Basis.kindRen (h _ _ old) (fun _ _ e => e)

theorem kindingCode (h : Kinding Δ a k) (v : Reads Δ d ρ) : HasKind d (a.code ρ) k := by
  induction h generalizing d ρ with
  | var h => exact v _ _ h
  | arr _ _ l r => exact .arr (l v) (r v)
  | app _ _ l r => exact .app (l v) (r v)
  | abs _ ih => exact .abs (ih (readsBind v _ _))
  | all _ ih => exact .all (ih (readsBind v _ _))

inductive Subject where
  | var (x : Nat)
  | lam (x : Nat) (m : Subject)
  | app (f m : Subject)

def Subject.code (m : Subject) (env : List Nat) : Term :=
  match m with
  | .var x => .var (index x env)
  | .lam x m => .lam (m.code (x::env))
  | .app f m => .app (f.code env) (m.code env)

/-- Pointwise α-conversion in a finite term environment. -/
inductive ContextAlpha : List (Nat × Expr) → List (Nat × Expr) → Prop where
  | nil : ContextAlpha [] []
  | cons : Alpha [] a b → ContextAlpha g h → ContextAlpha ((x,a)::g) ((x,b)::h)

/-- Curry assignment with explicit α, constructor β, and capture-free substitution.
The published normal-form instantiation rule is inst followed by conv. -/
inductive Assign : List (Nat × Kind) → List (Nat × Expr) → Subject → Expr → Prop where
  | var : Entry x g a → Kinding Δ a .star → Assign Δ g (.var x) a
  | lam : Kinding Δ a .star → Assign Δ ((x,a)::g) m b → Assign Δ g (.lam x m) (.arr a b)
  | app : Assign Δ g f (.arr a b) → Assign Δ g m a → Assign Δ g (.app f m) b
  | gen : (∀ p ∈ g, ¬p.2.free x) → Assign ((x,k)::Δ) g m b → Assign Δ g m (.all x k b)
  | inst : Assign Δ g m (.all x k b) → Kinding Δ s k → Replace x s b c → Assign Δ g m c
  | conv : Assign Δ g m a → Equal a b → Kinding Δ b .star → Assign Δ g m b
  | alpha : Assign Δ g m a → ContextAlpha g h → Alpha [] a b → Assign Δ h m b

  | weakTerm : x ∉ g.map Prod.fst → Kinding Δ b .star → Assign Δ g m a →
      Assign Δ ((x,b)::g) m a
  | weakKind : x ∉ Δ.map Prod.fst → Assign Δ g m a → Assign ((x,k)::Δ) g m a

private theorem entryMember {g : List (Nat × α)} (h : Entry x g a) : (x,a) ∈ g := by
  induction h with
  | here => exact .head _
  | there _ _ ih => exact .tail _ ih

private theorem unequalFresh {g : List (Nat × α)} (h : Entry y g a) (fresh : x ∉ g.map Prod.fst) : y ≠ x := by
  intro eq
  apply fresh
  exact List.mem_map.mpr ⟨_,entryMember h,eq⟩

private theorem entryAlpha (h : ContextAlpha g g') (found : Entry x g a) :
    ∃ b, Entry x g' b ∧ Alpha [] a b := by
  induction h generalizing x a with
  | nil => cases found
  | cons same _ ih =>
    cases found with
    | here => exact ⟨_,.here,same⟩
    | there ne old =>
      obtain ⟨b,hit,eq⟩ := ih old
      exact ⟨b,.there ne hit,eq⟩

/-- The target may contain additional assumptions or use a different order.
Every named declaration needs only a matching target lookup at its own index. -/
theorem assignmentAt (h : Assign Δ g m a) (v : Reads Δ d ρ)
    (lookup : ∀ x t, Entry x g t → ctx[index x names]? = some (t.code ρ)) :
    HasType d ctx (m.code names) (a.code ρ) := by
  induction h generalizing d ρ ctx names with
  | var entry ka => exact .var (lookup _ _ entry) (kindingCode ka v)
  | @lam Δ a x g m b ka _ ih =>
    apply HasType.lam (kindingCode ka v)
    apply ih v (ctx := (a.code ρ)::ctx) (names := x::names)
    intro y t entry
    cases entry with
    | here => simp [index]
    | there ne before => simp [index,ne,lookup _ _ before]
  | app _ _ l r => exact .app (l v lookup) (r v lookup)
  | @gen g x k Δ m b fresh _ ih =>
    apply HasType.gen
    apply ih (readsBind v x k)
    intro y t entry
    simp only [List.getElem?_map,lookup y t entry,Option.map_some]
    rw [freshCode (fresh (y,t) (entryMember entry)) ρ]
  | inst _ ks sub ih =>
    rw [replaceCode sub]
    exact .inst (ih v lookup) (kindingCode ks v)
  | conv _ eq kb ih => exact .conv (ih v lookup) (equalCode eq _) (kindingCode kb v)
  | alpha _ matching eq ih =>
    rw [←alphaCode eq]
    apply ih v
    intro y t entry
    obtain ⟨b,new,same⟩ := entryAlpha matching entry
    rw [alphaCode same]
    exact lookup y b new
  | weakTerm fresh _ _ ih =>
    exact ih v (fun y t h => lookup y t (.there (unequalFresh h fresh) h))
  | weakKind fresh _ ih =>
    exact ih (fun y j h => v y j (.there (unequalFresh h fresh) h)) lookup

theorem assignmentCode (h : Assign Δ g m a) (v : Reads Δ d ρ) :
    HasType d (g.map (fun p => p.2.code ρ)) (m.code (g.map Prod.fst)) (a.code ρ) :=
  assignmentAt h v (fun _ _ entry => indexEntry entry (fun t => t.code ρ))
/-- Every finite named typing with a well-formed environment gives an Omega
typing of the same pure lambda term, represented by binder distances. -/
theorem typableCode (h : Assign Δ g m a) (good : ∀ p ∈ g, Kinding Δ p.2 .star) :
    Omega.Typable (m.code (g.map Prod.fst)) := by
  let ρ (x : Nat) : Ty := .var (index x (Δ.map Prod.fst))
  have v : Reads Δ (Δ.map Prod.snd) ρ := fun _ _ e => .var (indexEntry e id)
  refine ⟨_,_,_,?_,assignmentCode h v⟩
  intro t ht
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp ht
  exact kindingCode (good p mem) v


/-- The normal-form presentation may reduce the instance before recording it. -/
theorem normalInstance (h : Assign Δ g m (.all x k a)) (ks : Kinding Δ s k)
    (replaced : Replace x s a u) (normalization : Equal u v) (kv : Kinding Δ v .star) :
    Assign Δ g m v := .conv (.inst h ks replaced) normalization kv

/-- Substituting the free variable 1 under a binder also named 1 requires
renaming that binder. The free variable remains free in the result. -/
theorem avoidsCapture :
    Replace 0 (.var 1) (.all 1 .star (.var 0)) (.all 2 .star (.var 1)) ∧
    ¬ Replace 0 (.var 1) (.all 1 .star (.var 0)) (.all 1 .star (.var 1)) := by
  constructor
  · apply Replace.alpha (a' := .all 2 .star (.var 0)) (b' := .all 2 .star (.var 1))
    · exact .all (.var (.skip (by decide) (by decide) .free))
    · exact .all (by decide) (by simp [Expr.free]) .hit
    · exact .all (.var (.skip (by decide) (by decide) .free))
  · intro h
    have eq := replaceCode h (fun _ => .var 0)
    cases eq

end Problem5.Work.Q006NormalAssignment
