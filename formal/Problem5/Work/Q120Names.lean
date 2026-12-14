import Problem5.Work.Q006NormalAssignment

namespace Problem5.Work.Q120Names
open Omega Q006NormalAssignment

/-! Read an indexed derivation with fresh names. A valuation is total, so
even raw, unkinded intermediate constructors in a conversion are covered.
It only has to distinguish the indices with actual declarations. -/

private abbrev Names := Nat → Nat
private def Below (ρ : Names) (n : Nat) := ∀ i, ρ i < n

private def push (x : Nat) (ρ : Names) : Names
  | 0 => x
  | i+1 => ρ i

private theorem extend (h : Below ρ n) : Below (push n ρ) (n+1) := by
  intro i
  cases i with
  | zero => exact Nat.lt_succ_self _
  | succ i => exact Nat.lt_succ_of_lt (h i)

private def spell (ρ : Names) (n : Nat) : Ty → Expr
  | .var i => .var (ρ i)
  | .arr a b => .arr (spell ρ n a) (spell ρ n b)
  | .app a b => .app (spell ρ n a) (spell ρ n b)
  | .abs k b => .abs n k (spell (push n ρ) (n+1) b)
  | .all k b => .all n k (spell (push n ρ) (n+1) b)

private theorem fresh (a : Ty) (h : Below ρ n) (hi : n ≤ x) : ¬ (spell ρ n a).free x := by
  induction a generalizing ρ n with
  | var i =>
    change ρ i ≠ x
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (h i) hi)
  | arr a b l r | app a b l r => exact fun hit => hit.elim (l h hi) (r h hi)
  | all k a ih | abs k a ih =>
    rintro ⟨ne,occ⟩
    exact ih (extend h) (by omega) occ

private theorem pairUp (h : Below ρ n) (g : Below τ m)
    (same : ∀ i, SameVar p (ρ i) (τ (r i))) :
    ∀ j, SameVar ((n,m)::p) (push n ρ j) (push m τ (upRen r j)) := by
  intro j
  cases j with
  | zero => exact .here
  | succ j => exact .skip (Nat.ne_of_lt (h j)) (Nat.ne_of_lt (g (r j))) (same j)

private theorem rename (a : Ty) (h : Below ρ n) (g : Below τ m)
    (same : ∀ i, SameVar p (ρ i) (τ (r i))) :
    Alpha p (spell ρ n a) (spell τ m (a.rename r)) := by
  induction a generalizing ρ τ n m p r with
  | var i => exact .var (same i)
  | arr _ _ l t => exact .arr (l h g same) (t h g same)
  | app _ _ l t => exact .app (l h g same) (t h g same)
  | abs _ _ ih => exact .abs (ih (extend h) (extend g) (pairUp h g same))
  | all _ _ ih => exact .all (ih (extend h) (extend g) (pairUp h g same))

private theorem reverseVar (h : SameVar p x y) : SameVar (p.map Prod.swap) y x := by
  induction h with
  | free => exact .free
  | here => exact .here
  | skip a b _ ih => exact .skip b a ih

private theorem reverseAlpha (h : Alpha p a b) : Alpha (p.map Prod.swap) b a := by
  induction h with
  | var s => exact .var (reverseVar s)
  | arr _ _ l r => exact .arr l r
  | app _ _ l r => exact .app l r
  | all _ ih => exact .all ih
  | abs _ ih => exact .abs ih

private theorem identity (t : Ty) : t.rename id = t := by
  have up : upRen id = id := by funext i; cases i <;> rfl
  induction t <;> simp [Ty.rename, *]

private theorem respell (a : Ty) (h : Below ρ n) (g : Below ρ m) :
    Alpha [] (spell ρ n a) (spell ρ m a) := by
  simpa only [identity] using rename a (p := []) (r := id) h g (fun _ => .free)

private theorem shift (a : Ty) (h : Below ρ n) :
    Alpha [] (spell ρ n a) (spell (push n ρ) (n+1) (a.rename Nat.succ)) :=
  rename a h (extend h) (fun _ => .free)

private theorem descend (h : Below τ n) (lo : x < n)
    (sub : ∀ i, Replace x s (.var (ρ i)) (spell τ n (σ i))) :
    ∀ j, Replace x s (.var (push n ρ j)) (spell (push n τ) (n+1) (liftSub σ j)) := by
  intro j
  cases j with
  | zero => exact .miss (Ne.symm (Nat.ne_of_lt lo))
  | succ j => exact .alpha (.var .free) (sub j) (shift (σ j) h)

/-- Work with a common fresh name on both sides of each recursive call. -/
private theorem substitute (a : Ty) (h : Below τ n) (lo : x < n)
    (ok : ∀ y, n ≤ y → ¬ s.free y)
    (sub : ∀ i, Replace x s (.var (ρ i)) (spell τ n (σ i))) :
    Replace x s (spell ρ n a) (spell τ n (a.subst σ)) := by
  induction a generalizing ρ τ n σ with
  | var i => exact sub i
  | arr _ _ l r => exact .arr (l h lo ok sub) (r h lo ok sub)
  | app _ _ l r => exact .app (l h lo ok sub) (r h lo ok sub)
  | all _ _ ih =>
    exact .all (Ne.symm (Nat.ne_of_lt lo)) (ok n (by omega))
      (ih (extend h) (by omega) (fun y hy => ok y (by omega)) (descend h lo sub))
  | abs _ _ ih =>
    exact .abs (Ne.symm (Nat.ne_of_lt lo)) (ok n (by omega))
      (ih (extend h) (by omega) (fun y hy => ok y (by omega)) (descend h lo sub))

private theorem instanceAt (b a : Ty) (h : Below ρ n) :
    Replace n (spell ρ n a) (spell (push n ρ) (n+1) b) (spell ρ n (instantiate b a)) := by
  have up : Below ρ (n+1) := fun i => Nat.lt_succ_of_lt (h i)
  exact .alpha (respell b (extend h) (extend h))
    (substitute b (σ := fun | 0 => a | i+1 => .var i) up (Nat.lt_succ_self _)
      (fun y hy => fresh a h (by omega)) (by
        intro i
        cases i with
        | zero => exact .alpha (.var .free) .hit (respell a h up)
        | succ i => exact .miss (Nat.ne_of_lt (h i))))
    (respell (instantiate b a) up h)

private theorem equal (e : Conv a b) (h : Below ρ n) :
    Equal (spell ρ n a) (spell ρ n b) := by
  induction e generalizing ρ n with
  | refl => exact .refl
  | sym _ ih => exact .sym (ih h)
  | trans _ _ l r => exact .trans (l h) (r h)
  | beta => exact .beta (instanceAt _ _ h)
  | app _ _ l r => exact .app (l h) (r h)
  | arr _ _ l r => exact .arr (l h) (r h)
  | abs _ ih => exact .abs (ih (extend h))
  | all _ ih => exact .all (ih (extend h))

private def labels (ρ : Names) : List α → List (Nat × α)
  | [] => []
  | a :: g => (ρ 0, a) :: labels (fun i => ρ (i+1)) g

private def Distinct (ρ : Names) (n : Nat) :=
  ∀ i j, i < n → j < n → ρ i = ρ j → i = j

private theorem more (h : Below ρ n) (d : Distinct ρ k) : Distinct (push n ρ) (k+1) := by
  intro i j a b same
  cases i <;> cases j
  · rfl
  · exact (Nat.ne_of_gt (h _) same).elim
  · exact (Nat.ne_of_lt (h _) same).elim
  · exact congrArg Nat.succ (d _ _ (by omega) (by omega) same)

private theorem entry {g : List α} (loc : g[i]? = some a) (d : Distinct ρ g.length) :
    Entry (ρ i) (labels ρ g) a := by
  induction g generalizing ρ i with
  | nil => contradiction
  | cons t g ih =>
    cases i with
    | zero =>
      have eq : t = a := Option.some.inj loc
      subst t
      exact .here
    | succ i =>
      have get : g[i]? = some a := loc
      have small : i < g.length := (List.getElem?_eq_some_iff.mp get).choose
      apply Entry.there
      · intro same
        have := d (i+1) 0 (by simpa) (by simp) same
        contradiction
      · apply ih get
        intro x y hx hy eq
        exact Nat.succ.inj (d _ _ (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy) eq)

private theorem kind (a : HasKind d t k) (h : Below ρ n) (ds : Distinct ρ d.length) :
    Kinding (labels ρ d) (spell ρ n t) k := by
  induction a generalizing ρ n with
  | var loc => exact .var (entry loc ds)
  | arr _ _ l r => exact .arr (l h ds) (r h ds)
  | app _ _ l r => exact .app (l h ds) (r h ds)
  | abs _ ih => exact .abs (ih (extend h) (more h ds))
  | all _ ih => exact .all (ih (extend h) (more h ds))

private def display (σ : Names) (n : Nat) : Term → Subject
  | .var i => .var (σ i)
  | .lam b => .lam n (display (push n σ) (n+1) b)
  | .app f u => .app (display σ n f) (display σ n u)

private theorem readback (sc : Q001Basis.InScope k m) (h : Below σ n)
    (look : ∀ i, i < k → index (σ i) env = i) : (display σ n m).code env = m := by
  induction m generalizing k σ n env with
  | var i => exact congrArg Term.var (look i sc)
  | app f u l r => exact congr (congrArg Term.app (l sc.1 h look)) (r sc.2 h look)
  | lam b ih =>
    apply congrArg Term.lam
    apply ih sc (extend h)
    intro i hi
    cases i with
    | zero => simp [push,index]
    | succ i => simp [push,index,Nat.ne_of_lt (h i),look i (by omega)]

private def context (σ ρ : Names) (n : Nat) (g : List Ty) :=
  labels σ (g.map (spell ρ n))

private theorem liftCtx (g : List Ty) (h : Below ρ n) :
    ContextAlpha (context σ (push n ρ) (n+1) (g.map (Ty.rename Nat.succ))) (context σ ρ n g) := by
  induction g generalizing σ with
  | nil => exact .nil
  | cons a g ih => exact .cons (reverseAlpha (shift a h)) (ih (σ := fun i => σ (i+1)))

private theorem member {g : List Ty} (mem : p ∈ context σ ρ n g) :
    ∃ t ∈ g, p.2 = spell ρ n t := by
  induction g generalizing σ with
  | nil => contradiction
  | cons a g ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨a,by simp,rfl⟩
    · obtain ⟨b,hb,eq⟩ := ih tail
      exact ⟨b,List.mem_cons_of_mem _ hb,eq⟩

private theorem translate (ht : HasType d g m t) (h : Below ρ n) (ds : Distinct ρ d.length)
    (u : Below σ j) (gs : Distinct σ g.length) :
    Assign (labels ρ d) (context σ ρ n g) (display σ j m) (spell ρ n t) := by
  induction ht generalizing ρ n σ j with
  | var loc kt =>
    exact .var (entry (by simp [List.getElem?_map,loc]) (by simpa using gs)) (kind kt h ds)
  | lam ka _ ih =>
    exact .lam (kind ka h ds) (ih h ds (extend u) (more u gs))
  | app _ _ l r => exact .app (l h ds u gs) (r h ds u gs)
  | gen _ ih =>
    apply Assign.gen
    · intro p mem
      obtain ⟨a,_,eq⟩ := member mem
      rw [eq]
      exact fresh _ h (Nat.le_refl _)
    · exact .alpha (ih (extend h) (more h ds) u (by simpa using gs))
        (liftCtx _ h) (respell _ (extend h) (extend h))
  | inst _ ka ih => exact .inst (ih h ds u gs) (kind ka h ds) (instanceAt _ _ h)
  | conv _ eq kb ih => exact .conv (ih h ds u gs) (equal eq h) (kind kb h ds)

private def initial (n i : Nat) := min i n

private theorem starts (n : Nat) : Below (initial n) (n+1) :=
  fun _ => Nat.lt_succ_of_le (Nat.min_le_right ..)

private theorem distinct (n : Nat) : Distinct (initial n) n := by
  intro i j hi hj eq
  simpa [initial,Nat.min_eq_left (Nat.le_of_lt hi),Nat.min_eq_left (Nat.le_of_lt hj)] using eq

/-- A named assignment to a representative of a closed α-class. Ambient
term and kind contexts are independent, finite and existentially chosen. -/
def NamedTyping (m : Term) :=
  ∃ s : Subject, (∀ names, s.code names = m) ∧
  ∃ Δ g a, (∀ p ∈ g, Kinding Δ p.2 .star) ∧ Assign Δ g s a

theorem named (sc : Q001Basis.InScope 0 m) (h : Typable m) : NamedTyping m := by
  obtain ⟨d,g,a,ok,ha⟩ := h
  have hd := starts d.length
  have hg := starts g.length
  refine ⟨_,fun _ => readback sc hg (by simp),_,_,_,?_,
    translate ha hd (distinct _) hg (distinct _)⟩
  intro p mem
  obtain ⟨b,hb,eq⟩ := member mem
  rw [eq]
  exact kind (ok _ hb) hd (distinct _)

theorem indexed (h : NamedTyping m) : Typable m := by
  obtain ⟨s,code,_,_,_,good,assigned⟩ := h
  have result := typableCode assigned good
  rwa [code] at result

theorem correspondence (sc : Q001Basis.InScope 0 m) : Typable m ↔ NamedTyping m :=
  ⟨named sc,indexed⟩

end Problem5.Work.Q120Names
