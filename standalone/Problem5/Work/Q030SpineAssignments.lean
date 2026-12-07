import Problem5.Work.Q027NormalTest
import Problem5.Work.IdentitySpectrum

namespace Problem5.Work.Q030SpineAssignments

open Omega Q006Confluence Q001Basis Q016Identity

/-- Nearest binder first. The argument for the first (nearest) variable is supplied last. -/
def applyList : List Term → Term → Term
  | [], m => m
  | u :: us, m => .app (applyList us m) u

/-- A simultaneous list of judgments for the actual arguments, all in one kind context. -/
inductive Inputs (d : List Kind) : List Term → List Ty → Prop where
  | nil : Inputs d [] []
  | cons : HasType d [] u a → Inputs d us g → Inputs d (u :: us) (a :: g)

private theorem inputsGood (ins : Inputs d us g) : Q015Reduction.Good d g := by
  induction ins with
  | nil => simp [Q015Reduction.Good]
  | cons ht _ ih =>
    intro i t entry
    cases i with
    | zero => exact (Option.some.inj entry) ▸ Q012.resultKind ht
    | succ i => exact ih i t entry

private theorem inputsSub (ins : Inputs d us g)
    (sub : ∀ (i : Nat) j, d[i]? = some j → HasKind d' (s i) j) :
    Inputs d' us (g.map (Ty.subst s)) := by
  induction ins with
  | nil => exact .nil
  | cons ht _ ih => exact .cons (typeSub ht sub) ih

/-- Keep a generalization pending when earlier argument types depend on its binder. -/
private inductive Collected (us : List Term) (body : Term) : List Kind → Ty → Prop where
  | core : Inputs d us g → HasType d g body t → Collected us body d t
  | all : Collected us body (k :: d) t → Collected us body d (.all k t)
  | conv : Collected us body d t → Conv t v → HasKind d v .star → Collected us body d v

private theorem collectedSub (h : Collected us body d t)
    (sub : ∀ (i : Nat) j, d[i]? = some j → HasKind d' (s i) j) :
    Collected us body d' (t.subst s) := by
  induction h generalizing d' s with
  | core ins ht => exact .core (inputsSub ins sub) (typeSub ht sub)
  | all _ ih =>
    apply Collected.all
    apply ih
    intro i j eq
    cases i with
    | zero => exact .var eq
    | succ i => exact kindRen (sub i j eq) (fun _ _ e => e)
  | conv _ eq kv ih => exact .conv (ih sub) (convSub eq s) (kindSub kv sub)

private theorem collectInst (h : Collected us body d t) (eq : Conv t (.all k b))
    (kb : HasKind (k :: d) b .star) (kx : HasKind d x k) :
    Collected us body d (instantiate b x) := by
  induction h generalizing k b with
  | core ins ht => exact .core ins (.inst (.conv ht eq (.all kb)) kx)
  | @all k0 d0 t0 inner _ =>
    obtain ⟨kEq, bEq⟩ := allBinderKind eq
    cases kEq
    let sub := fun | 0 => x | i+1 => Ty.var i
    have ks : ∀ (i : Nat) j, (k0 :: d0)[i]? = some j → HasKind d0 (sub i) j := by
      intro i j atI
      cases i with
      | zero => exact (Option.some.inj atI) ▸ kx
      | succ i => exact .var atI
    exact .conv (collectedSub inner ks) (convSub bEq sub) (kindSub kb ks)
  | conv _ prev _ ih => exact ih (.trans prev eq) kb kx

private theorem collectArgument (h : Collected us (.lam body) d t)
    (eq : Conv t (.arr a b)) (arg : HasType d [] u a) (kb : HasKind d b .star) :
    Collected (u :: us) body d b := by
  generalize eb : Term.lam body = subject at h
  induction h generalizing body with
  | core ins ht =>
    cases eb
    exact .core (.cons arg ins)
      (Q027NormalTest.lambdaBody (.conv ht eq (.arr (Q012.resultKind arg) kb)) (inputsGood ins))
  | all => exact False.elim (allNotArr eq)
  | conv _ prev _ ih => exact ih (.trans prev eq) arg kb eb

/-- Relates the literal supplied spine to its body. No beta contraction occurs here. -/
private inductive OpenSpine : List Term → Term → Term → Prop where
  | nil : OpenSpine [] m m
  | cons : OpenSpine us (.lam body) f → OpenSpine (u :: us) body (.app f u)

private theorem commute (n : Nat) (b : Term) : nest n (.lam b) = nest (n+1) b := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Term.lam ih

private theorem syntaxSpine (us : List Term) (b : Term) :
    OpenSpine us b (applyList us (nest us.length b)) := by
  induction us generalizing b with
  | nil => exact .nil
  | cons u us ih =>
    apply OpenSpine.cons
    simpa only [commute, List.length_cons] using ih (.lam b)

private theorem collect (h : HasType d g m t) (empty : g = []) (view : OpenSpine us b m) :
    Collected us b d t := by
  induction h generalizing us b with
  | var e k => cases view; cases empty; exact .core .nil (.var e k)
  | lam k body => cases view; cases empty; exact .core .nil (.lam k body)
  | app hf hu ihf ihu =>
    cases empty
    cases view with
    | nil => exact .core .nil (.app hf hu)
    | cons prior => exact collectArgument (ihf rfl prior) .refl hu (Q012.resultKind (.app hf hu))
  | gen _ ih => exact .all (ih (by simp [empty]) view)
  | inst ht k ih =>
    cases Q012.resultKind ht with
    | all kb => exact collectInst (ih empty view) .refl kb k
  | conv _ eq k ih => exact .conv (ih empty view) eq k

private def seed : Kind → Ty
  | .star => Q027NormalTest.P
  | .arr k j => .abs k (seed j)

private theorem seedKind (k : Kind) : HasKind d (seed k) k := by
  induction k generalizing d with
  | star => exact .all (.arr (.var rfl) (.var rfl))
  | arr _ _ _ ih => exact .abs ih

private theorem realize (h : Collected us b d t) : ∃ g v, Inputs [] us g ∧ HasType [] g b v := by
  induction h with
  | @core d g t ins ht =>
    let s := fun (i : Nat) => seed ((d[i]?).getD .star)
    have ks : ∀ (i : Nat) j, d[i]? = some j → HasKind [] (s i) j := by
      intro i j e
      simpa [s,e] using seedKind (d := []) j
    exact ⟨_,_,inputsSub ins ks,typeSub ht ks⟩
  | all _ ih | conv _ _ _ ih => exact ih

theorem applyInputs (ins : Inputs d us g) (ht : HasType d g b t) :
    HasType d [] (applyList us (nest us.length b)) t := by
  induction ins generalizing b t with
  | nil => exact ht
  | cons arg _ ih =>
    apply HasType.app _ arg
    simpa only [List.length_cons, commute] using ih (.lam (Q012.resultKind arg) ht)

/-- Arbitrary actual arguments. The entire supplied expression is closed.
    Its inferred result type is existential on both sides. -/
theorem simultaneousInputs (closed : InScope 0 (applyList us (nest us.length b))) :
    Typable (applyList us (nest us.length b)) ↔ ∃ g v, Inputs [] us g ∧ HasType [] g b v := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    exact realize (collect (restrictTerm (g' := []) h closed (by omega)) rfl (syntaxSpine us b))
  · rintro ⟨_,_,ins,ht⟩
    exact ⟨[],[],_,by simp,applyInputs ins ht⟩

private theorem idList (n : Nat) (h : Term) : applyList (List.replicate n Term.identity) h = feed n h := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,applyList,feed] using congrArg (Term.app · Term.identity) ih

private theorem identityInputs (n : Nat) (g : List Ty) :
    Inputs [] (List.replicate n Term.identity) g ↔
      g.length = n ∧ ∀ t ∈ g, HasKind [] t .star ∧ IdentitySpectrum.admissible [] t := by
  induction n generalizing g with
  | zero =>
    constructor
    · intro h; cases h; simp
    · rintro ⟨len,_⟩; cases List.length_eq_zero_iff.mp len; exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    constructor
    · intro ins
      cases ins with
      | cons hu rest =>
        obtain ⟨len,all⟩ := (ih _).mp rest
        refine ⟨by simp [len], ?_⟩
        intro t mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨Q012.resultKind hu, (IdentitySpectrum.identitySpectrum (Q012.resultKind hu)).mp hu⟩
        · exact all _ h
    · rintro ⟨len,all⟩
      cases g with
      | nil => simp at len
      | cons a g =>
        obtain ⟨ka,adm⟩ := all a (by simp)
        exact .cons ((IdentitySpectrum.identitySpectrum ka).mpr adm)
          ((ih g).mpr ⟨by simpa using len, fun t mem => all _ (List.mem_cons_of_mem _ mem)⟩)

/-- The only remaining term-typing query is for the body in one simultaneous context. -/
theorem identityAssignments (closed : InScope 0 (feed n (nest n b))) :
    Typable (feed n (nest n b)) ↔ ∃ g v, g.length = n ∧
      (∀ t ∈ g, HasKind [] t .star ∧ IdentitySpectrum.admissible [] t) ∧ HasType [] g b v := by
  have canonical : applyList (List.replicate n Term.identity) (nest (List.replicate n Term.identity).length b)
      = feed n (nest n b) := by rw [List.length_replicate,idList]
  rw [← canonical]
  rw [simultaneousInputs (canonical ▸ closed)]
  constructor
  · rintro ⟨g,v,ins,ht⟩
    obtain ⟨len,adm⟩ := (identityInputs n g).mp ins
    exact ⟨g,v,len,adm,ht⟩
  · rintro ⟨g,v,len,adm,ht⟩
    exact ⟨g,v,(identityInputs n g).mpr ⟨len,adm⟩,ht⟩

end Problem5.Work.Q030SpineAssignments
