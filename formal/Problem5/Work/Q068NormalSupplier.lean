import Problem5.Work.Q066NormalProjection
import Problem5.Work.Q062SpineReplay
import Problem5.Work.Q039LinearExpansion
import Problem5.Work.Q048OpenTails

namespace Problem5.Work.Q068NormalSupplier

open Omega Q006Confluence
open Q001Basis (InScope)
open Q029NormalSpine (Normal)
open Q048OpenTails (prefixTy packageTy prefixRen)
open Q066NormalProjection (headArity maxSpine)
open Q010 (unary)

/-- F is a unary constructor in the surrounding kind context.
    The result variable R is bound outside the universally typed argument slots. -/
def pack (n : Nat) (F : Ty) :=
  Ty.all .star (prefixTy n (.app (F.rename Nat.succ) (.var 0)))

private abbrev identityF := Ty.abs .star (.var 0)

private theorem prefixKind (n : Nat) (kt : HasKind d t .star) : HasKind d (prefixTy n t) .star := by
  induction n with
  | zero => exact kt
  | succ _ ih => exact .all (.arr (.var rfl) (Q001Basis.kindRen ih (fun _ _ h => h)))

theorem packKind (n : Nat) (kf : HasKind d F unary) : HasKind d (pack n F) .star :=
  .all (prefixKind n (.app (Q001Basis.kindRen kf (fun _ _ h => h)) (.var rfl)))

private theorem pop (hf : HasType d g f (pack (r+1) F)) (hu : HasType d g u a) :
    HasType d g (.app f u) (pack r F) := by
  have h := IdentitySpectrum.freshUniversal hf
  have arg := Q015Reduction.typeLiftFull hu .star
  have used := (h.inst (Q012.resultKind arg)).app arg
  apply HasType.gen
  simpa [prefixTy,instantiate,Ty.subst,tySR,tyIdentity] using used

/-- The leftmost variable of a neutral term. The lambda case is unused. -/
def headIndex : Term → Nat
  | .var i => i
  | .app f _ => headIndex f
  | .lam _ => 0

private abbrev Provides (d : List Kind) (g : List Ty) (n D : Nat) (family : Nat → Ty) :=
  ∀ i, i < n → HasType d g (.var i) (pack D (family i))

private theorem underBinder (has : Provides d g n D family) :
    Provides d (Q025UniversalDomains.bottom :: g) (n+1) D (fun | 0 => identityF | i+1 => family i) := by
  intro i hi
  cases i with
  | zero =>
    have h : HasType d (Q025UniversalDomains.bottom :: g) (.var 0) Q025UniversalDomains.bottom :=
      .var rfl Q025UniversalDomains.bottomKind
    exact h.inst (packKind D (.abs (.var rfl)))
  | succ i => exact Q039LinearExpansion.weakenRen (has i (by omega)) Nat.succ (fun _ => rfl)

/-- Lambda arguments can synthesize their own types, including under internal binders.
    A neutral term retains exactly the family of its head and spends its head arity. -/
theorem normalBody (hn : Normal m) (sc : InScope n m) (bound : maxSpine m ≤ D)
    (has : Provides d g n D family) :
    ∃ t, HasType d g m t ∧ ((∀ b, m ≠ .lam b) → t = pack (D-headArity m) (family (headIndex m))) := by
  induction m generalizing g n family with
  | var i => exact ⟨_,has i sc,fun _ => by simp [headIndex,headArity]⟩
  | lam b ih =>
    obtain ⟨t,ht,_⟩ := ih hn sc bound (underBinder has)
    exact ⟨_,.lam Q025UniversalDomains.bottomKind ht,fun h => (h _ rfl).elim⟩
  | app f u ihf ihu =>
    have limit := bound
    simp only [maxSpine] at limit
    obtain ⟨ft,hf,eq⟩ := ihf hn.1 sc.1 (by omega) has
    obtain ⟨_,hu,_⟩ := ihu hn.2.1 sc.2 (by omega) has
    rw [eq hn.2.2] at hf
    have slots : D-headArity f = (D-(headArity f+1))+1 := by omega
    rw [slots] at hf
    exact ⟨_,pop hf hu,fun _ => rfl⟩

def familyAt (fs : List Ty) (i : Nat) := fs[i]?.getD identityF

private abbrev Families (d : List Kind) (fs : List Ty) := ∀ F ∈ fs, HasKind d F unary

/-- Constructors are listed innermost term binder first, in de Bruijn order. -/
def signature (D m j : Nat) (fs : List Ty) :=
  fs.foldl (fun out F => .arr (pack D F) out)
    (pack (D-m) (familyAt fs j))

private theorem closeBinders (ds : List Ty) (proper : ∀ a ∈ ds, HasKind d a .star)
    (h : HasType d ds m t) :
    HasType d [] (Q001Basis.closeTerm ds.length m) (ds.foldl (fun out a => Ty.arr a out) t) := by
  induction ds generalizing m t with
  | nil => exact h
  | cons a ds ih =>
    exact ih (fun x mem => proper x (by simp [mem])) (.lam (proper a (by simp)) h)

private theorem atSignature (hn : Normal b) (head : ∀ u, b ≠ .lam u) (sc : InScope k b)
    (bound : maxSpine b ≤ D) (fs : List Ty) (len : fs.length = k) (kinds : Families d fs) :
    HasType d [] (Q001Basis.closeTerm k b) (signature D (headArity b) (headIndex b) fs) := by
  have provides : Provides d (fs.map (pack D)) k D (familyAt fs) := by
    intro i hi
    have small : i < fs.length := by omega
    have loc : fs[i]? = some fs[i] := List.getElem?_eq_getElem small
    have kf := kinds fs[i] (List.getElem_mem small)
    exact .var (by simp [familyAt,loc]) (by simpa [familyAt,loc] using packKind D kf)
  obtain ⟨_,typed,eq⟩ := normalBody hn sc bound provides
  rw [eq head] at typed
  have good : ∀ a ∈ fs.map (pack D), HasKind d a .star := by
    intro a mem
    obtain ⟨F,here,rfl⟩ := List.mem_map.mp mem
    exact packKind D (kinds F here)
  simpa [signature,List.foldl_map,Function.comp_def,len] using closeBinders _ good typed

/-- Bind k fresh unary constructors before the arrow telescope. Each is independent. -/
def scheme (D m j : Nat) : Nat → List Ty → Ty
  | 0, fs => signature D m j fs
  | k+1, fs => .all unary (scheme D m j k (.var 0 :: fs.map (Ty.rename Nat.succ)))

private theorem introduce (hn : Normal b) (head : ∀ u, b ≠ .lam u) (sc : InScope k b)
    (bound : maxSpine b ≤ D) (n : Nat) (fs : List Ty) (len : n + fs.length = k)
    (kinds : Families d fs) :
    HasType d [] (Q001Basis.closeTerm k b) (scheme D (headArity b) (headIndex b) n fs) := by
  induction n generalizing d fs with
  | zero => exact atSignature hn head sc bound fs (by omega) kinds
  | succ n ih =>
    apply HasType.gen
    apply ih _ (by simp; omega)
    intro F mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .var rfl
    · obtain ⟨G,loc,rfl⟩ := List.mem_map.mp old
      exact Q001Basis.kindRen (kinds G loc) (fun _ _ h => h)

/-- For any literal normal λ-telescope ending in a variable-headed application,
    quantify one unary constructor per binder. No positive source premise is used. -/
theorem supplierScheme (hn : Normal b) (head : ∀ u, b ≠ .lam u) (sc : InScope k b)
    (bound : maxSpine b ≤ D) :
    HasType d [] (Q001Basis.closeTerm k b) (scheme D (headArity b) (headIndex b) k []) :=
  introduce hn head sc bound k [] (by simp) (by simp [Families])

private theorem closeLam (k : Nat) (m : Term) :
    Q001Basis.closeTerm k (.lam m) = .lam (Q001Basis.closeTerm k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => exact ih (.lam m)

private theorem expose (hn : Normal m) (sc : InScope n m) :
    ∃ k b, m = Q001Basis.closeTerm k b ∧ Normal b ∧ (∀ u, b ≠ .lam u) ∧ InScope (k+n) b := by
  induction m generalizing n with
  | var i => exact ⟨0,_,rfl,hn,(by intro u h; cases h),by simpa using sc⟩
  | app f u _ _ => exact ⟨0,_,rfl,hn,(by intro v h; cases h),by simpa using sc⟩
  | lam b ih =>
    obtain ⟨k,t,eq,norm,head,inside⟩ := ih hn sc
    refine ⟨k+1,t,?_,norm,head,?_⟩
    · exact (congrArg Term.lam eq).trans (closeLam k t).symm
    · simpa only [Nat.add_assoc,Nat.add_comm 1 n] using inside

/-- Maximal leading lambdas and the finite bound are obtained from the given
    literal normal term. This covers every closed normal subject. -/
theorem everyClosedNormal (hn : Normal m) (sc : InScope 0 m) :
    ∃ k b, m = Q001Basis.closeTerm k b ∧
      HasType d [] m (scheme (maxSpine b) (headArity b) (headIndex b) k []) := by
  obtain ⟨k,b,rfl,norm,head,inside⟩ := expose hn sc
  exact ⟨k,b,rfl,supplierScheme norm head (by simpa using inside) (Nat.le_refl _)⟩

end Problem5.Work.Q068NormalSupplier
