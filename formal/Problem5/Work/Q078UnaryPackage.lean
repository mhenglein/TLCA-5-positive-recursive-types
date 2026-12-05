import Problem5.Work.Q078IdentityTyping
import Problem5.Work.Q066NormalProjection

namespace Problem5.Work.Q078UnaryPackage

open Omega Q043ConsumerSets Q048OpenTails Q078IdentityTyping
open Q001Basis (InScope)
open Q029NormalSpine (Normal)
open Q066NormalProjection (headArity maxSpine)
open Q006Confluence (tySR tyRS tyIdentity)

/-- R is bound before the arrow. Both prefixes end at this same R. -/
def scheme (D m : Nat) : Ty :=
  .all .star (.arr (prefixTy D (.var 0)) (prefixTy (D-m) (.var 0)))

private theorem stable (D m : Nat) : (scheme D m).rename Nat.succ = scheme D m := by
  simp [scheme,Ty.rename,prefixRen,upRen]

private theorem prefixSub (n : Nat) (b : Ty) (s : Nat → Ty) :
    (prefixTy n b).subst s = prefixTy n (b.subst s) := by
  induction n generalizing s b with
  | zero => rfl
  | succ _ ih => simp only [prefixTy,Ty.subst,liftSub,tySR,← ih b s,tyRS]

private theorem prefixAdd (n p : Nat) (t : Ty) : prefixTy n (prefixTy p t) = prefixTy (n+p) t := by
  induction n with
  | zero => simp [prefixTy]
  | succ n ih => simp [prefixTy,Nat.succ_add,ih]

/-- One application has an explicit residual package rank, even when the actual
    operand has fewer slots than the declaration's input prefix. -/
theorem callAt (hf : SystemF d g f (scheme D m)) (hu : SystemF d g u (packageTy n)) :
    SystemF d g (.app f u) (packageTy ((D-m)+(n-D))) := by
  apply SystemF.gen
  have fn := Q062SpineReplay.liftGen hf
  rw [stable] at fn
  have arg := Q062SpineReplay.liftGen hu
  rw [Q062OneConflict.packageRen] at arg
  have fresh : Proper (.star :: d) (.var 0) := .var rfl
  have op := fn.inst (properPrefix (n-D) fresh)
  have operand := openPackage arg (properPrefix (D-n) fresh)
  have equal : n+(D-n) = D+(n-D) := by omega
  simp only [instantiate,Ty.subst,prefixSub,prefixAdd] at op
  rw [prefixAdd,equal] at operand
  exact op.app operand

theorem packageCaller (D m : Nat) : PackageCaller (scheme D m) :=
  ⟨stable D m,.all (.arr (properPrefix D (.var rfl)) (properPrefix (D-m) (.var rfl))),
    fun hf hu => ⟨_,callAt hf hu⟩⟩

private def Available (g : List Ty) (k : Nat) (input : Ty) : Prop :=
  ∀ i, i < k → g[i]? = some input ∨ g[i]? = some (packageTy 0)

/-- Each nested lambda can choose bottom for its own binder. Every neutral
    subterm uses the same fixed tail and spends one slot per head application. -/
private theorem normalBody (hn : Normal b) (sc : InScope k b) (bound : maxSpine b ≤ D)
    (pt : Proper d t) (env : Available g k (prefixTy D t)) :
    ∃ a, Proper d a ∧ SystemF d g b a ∧
      ((∀ u, b ≠ .lam u) → a = prefixTy (D-headArity b) t) := by
  induction b generalizing k g with
  | var i =>
    have p := properPrefix D pt
    refine ⟨_,p,?_,fun _ => by simp [headArity]⟩
    rcases env i sc with input | bottom
    · exact .var input p
    · exact openPackage (n := 0) (.var bottom (properPackage 0)) p
  | lam b ih =>
    have inner : Available (packageTy 0 :: g) (k+1) (prefixTy D t) := by
      intro i hi
      cases i with
      | zero => exact Or.inr rfl
      | succ i => exact env i (by omega)
    obtain ⟨a,pa,hb,_⟩ := ih hn sc bound inner
    exact ⟨_,.arr (properPackage 0) pa,.lam (properPackage 0) hb,fun h => (h _ rfl).elim⟩
  | app f u ihf ihu =>
    simp only [maxSpine] at bound
    obtain ⟨a,_,hf,shape⟩ := ihf hn.1 sc.1 (by omega) env
    obtain ⟨c,pc,hu,_⟩ := ihu hn.2.1 sc.2 (by omega) env
    rw [shape hn.2.2] at hf
    have slots : D-headArity f = (D-(headArity f+1))+1 := by omega
    rw [slots] at hf
    have used := (SystemF.inst hf pc).app hu
    refine ⟨_,properPrefix (D-(headArity f+1)) pt,?_,fun _ => rfl⟩
    simpa [prefixTy,instantiate,Ty.subst,tySR,tyIdentity] using used

theorem supplierAt (hn : Normal b) (sc : InScope 1 b) (head : ∀ u, b ≠ .lam u)
    (bound : maxSpine b ≤ D) :
    SystemF d g (.lam b) (scheme D (headArity b)) := by
  apply SystemF.gen
  apply SystemF.lam (properPrefix D (.var rfl))
  have env : Available (prefixTy D (.var 0) :: g.map (Ty.rename Nat.succ)) 1 (prefixTy D (.var 0)) := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    exact Or.inl rfl
  obtain ⟨_,_,typed,eq⟩ := normalBody hn sc bound (Proper.var (d := .star :: d) rfl) env
  rwa [eq head] at typed

/-- The exact hypotheses expected at a selected supplier occurrence. The scheme
    is chosen once and works in any enclosing term and kind contexts. -/
theorem unaryPackage (hn : Normal b) (sc : InScope 1 b) (head : ∀ u, b ≠ .lam u) :
    ∃ S, PackageCaller S ∧ ∀ {d g}, SystemF d g (.lam b) S :=
  ⟨scheme (maxSpine b) (headArity b),packageCaller _ _,supplierAt hn sc head (Nat.le_refl _)⟩

end Problem5.Work.Q078UnaryPackage
