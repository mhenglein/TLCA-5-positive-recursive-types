import Problem5.Work.Q055PushPeel

namespace Problem5.Work.Q105GraphFamilies

open Omega
open Q055PushPeel (D peel stack stackSub stackAdd)

inductive Op where | push | peel deriving DecidableEq
inductive Profile where | tail (height : Nat) | capped (height : Nat) deriving DecidableEq

def Op.term : Op → Term
  | .push => Term.kestrel
  | .peel => Q055PushPeel.peel

def Op.context : Op → List Ty
  | .push => []
  | .peel => [D]

def cap (n : Nat) : Ty := .all .star (stack n (.var 0))

def Profile.atType : Profile → Ty → Ty
  | .tail n, x => stack n x
  | .capped n, _ => cap n

/-- A transition at every proper index, with a fixed number of extra
    arrows used in its index map X ↦ H^extra X. -/
def edgeType (source target : Profile) (extra : Nat) : Ty := .all .star
  (.arr (source.atType (.var 0)) (target.atType (stack extra (.var 0))))

/-- Checked difference constraints for using one family at each shared vertex. -/
def Admissible : Profile → Op → Profile → Prop
  | .tail a, .push, .tail b => b ≤ a+1
  | .tail a, .peel, .tail b => b+1 ≤ a
  | .capped a, .push, .capped b => a+1 ≤ b
  | .capped a, .peel, .capped b => a ≤ b+1
  | .capped _, _, .tail _ => True
  | .tail _, _, .capped _ => False

private theorem dKind : HasKind d D .star := .all (.arr (.var rfl) (.var rfl))
private theorem stackKind (n : Nat) (kx : HasKind d x .star) : HasKind d (stack n x) .star := by
  induction n with
  | zero => exact kx
  | succ _ ih => exact .arr dKind ih
private theorem capKind (n : Nat) : HasKind d (cap n) .star := .all (stackKind n (.var rfl))

private theorem stackRename (n : Nat) (x : Ty) (r : Nat → Nat) :
    (stack n x).rename r = stack n (x.rename r) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (Ty.arr D) ih

private theorem capStable (n : Nat) (r : Nat → Nat) : (cap n).rename r = cap n := by
  simp only [cap,Ty.rename,stackRename]
  rfl

/-- One use of a quantified tail can supply any greater number of layers. -/
private theorem capUse (loc : g[i]? = some (cap n)) (k : HasKind d x .star) (h : n ≤ t) :
    HasType d g (.var i) (stack t x) := by
  have r : HasType d g (.var i) (cap n) := .var loc (capKind n)
  have v := r.inst (stackKind (t-n) k)
  have add : n+(t-n) = t := by omega
  simpa only [cap,instantiate,stackSub,Ty.subst,stackAdd,add] using v

private theorem tailPush (b a : Nat) (h : b ≤ a+1) :
    HasType [] [] Term.kestrel (edgeType (.tail a) (.tail b) (a+1-b)) := by
  have eq : b+(a+1-b) = a+1 := by omega
  simp only [edgeType,Profile.atType,stackAdd,eq]
  exact .gen (.lam (stackKind a (.var rfl)) (.lam dKind (.var rfl (stackKind a (.var rfl)))))

private theorem tailPeel (b a : Nat) (h : b+1 ≤ a) :
    HasType [] [D] peel (edgeType (.tail a) (.tail b) (a-1-b)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  have eq : b+(a+1-1-b) = a := by omega
  simp only [edgeType,Profile.atType,stackAdd,eq]
  exact .gen (.lam (stackKind (a+1) (.var rfl)) (.app
    (.var rfl (stackKind (a+1) (.var rfl))) (.var rfl dKind)))

private theorem capPush (a b : Nat) (h : a+1 ≤ b) :
    HasType [] [] Term.kestrel (edgeType (.capped a) (.capped b) 0) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  apply HasType.gen
  apply HasType.lam (capKind a)
  apply HasType.gen
  apply HasType.lam dKind
  apply capUse (n := a) (k := HasKind.var (i := 0) rfl) (h := by omega)
  simp [capStable]

private theorem capPeel (a b : Nat) (h : a ≤ b+1) :
    HasType [] [D] peel (edgeType (.capped a) (.capped b) 0) := by
  apply HasType.gen
  apply HasType.lam (capKind a)
  apply HasType.gen
  apply HasType.app (a := D)
  · exact capUse (n := a) (t := b+1) (by simp [capStable]) (.var rfl) h
  · exact .var rfl dKind

private theorem leaveCapPush (a b : Nat) :
    HasType [] [] Term.kestrel (edgeType (.capped a) (.tail b) (a+1)) := by
  simp only [edgeType,Profile.atType,stackAdd]
  have eq : b+(a+1) = (b+a)+1 := by omega
  rw [eq]
  exact .gen (.lam (capKind a) (.lam dKind (capUse (n := a) rfl (.var rfl) (by omega))))

private theorem leaveCapPeel (a b : Nat) :
    HasType [] [D] peel (edgeType (.capped a) (.tail b) a) := by
  simp only [edgeType,Profile.atType,stackAdd]
  exact .gen (.lam (capKind a) (.app (capUse (n := a) (t := b+a+1) rfl (.var rfl) (by omega))
    (.var rfl dKind)))

/-- Every certified edge uses the assigned source and target families at all indices.
    The returned shift is allowed to differ between edges. -/
theorem realize (h : Admissible p op q) :
    ∃ shift, HasType [] op.context op.term (edgeType p q shift) := by
  cases p with
  | tail a =>
    cases q with
    | tail b =>
      cases op with
      | push => exact ⟨_,tailPush b a h⟩
      | peel => exact ⟨_,tailPeel b a h⟩
    | capped b => cases op <;> exact False.elim h
  | capped a =>
    cases q with
    | tail b =>
      cases op with
      | push => exact ⟨_,leaveCapPush a b⟩
      | peel => exact ⟨_,leaveCapPeel a b⟩
    | capped b =>
      cases op with
      | push => exact ⟨_,capPush a b h⟩
      | peel => exact ⟨_,capPeel a b h⟩

/-- In a graph with decreasing natural ranks, both operations work with one
    family per vertex, even if many incoming paths share that vertex. -/
theorem decreasing {V : Type} (rank : V → Nat) (edge : V → Op → V → Prop)
    (drops : ∀ i op j, edge i op j → rank j < rank i) :
    ∀ i op j, edge i op j → ∃ shift, HasType [] op.context op.term
      (edgeType (.tail (rank i)) (.tail (rank j)) shift) := by
  intro i op j step
  have lt := drops i op j step
  apply realize
  cases op <;> simp only [Admissible] <;> omega

def Op.weight : Op → Int
  | .push => 1
  | .peel => -1

/-- Sum push (+1) and peel (−1) weights along a finite directed walk. -/
inductive Walk {V : Type} (edge : V → Op → V → Prop) : V → V → Int → Prop where
  | nil (i) : Walk edge i i 0
  | cons : edge i op j → Walk edge j k n → Walk edge i k (op.weight+n)

private theorem Walk.snoc (w : Walk edge i j n) (e : edge j op k) : Walk edge i k (n+op.weight) := by
  induction w with
  | nil => simpa using Walk.cons e (Walk.nil k)
  | cons e' _ ih => simpa only [Int.add_assoc] using Walk.cons e' (ih e)

def Future (edge : V → Op → V → Prop) (i : V) (h : Nat) : Prop :=
  ∀ j n, Walk edge i j n → -n ≤ (h : Int)

def Past (edge : V → Op → V → Prop) (i : V) (h : Nat) : Prop :=
  ∀ j n, Walk edge j i n → n ≤ (h : Int)

private theorem leastBound {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n,yes⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ p m
    · obtain ⟨m,lt,y⟩ := smaller
      exact ih m lt y
    · exact ⟨n,yes,fun m y => Nat.le_of_not_gt (fun lt => smaller ⟨m,lt,y⟩)⟩

private theorem futureNext (ok : Future edge i h) (e : edge i op j) :
    Future edge j (if op = .push then h+1 else h-1) := by
  intro k n w
  have path := ok k _ (Walk.cons e w)
  cases op <;> simp only [Op.weight,↓reduceIte,reduceCtorEq] at path ⊢ <;> omega

private theorem pastPrev (ok : Past edge j h) (e : edge i op j) :
    Past edge i (if op = .push then h-1 else h+1) := by
  intro k n w
  have path := ok k _ (w.snoc e)
  cases op <;> simp only [Op.weight,↓reduceIte,reduceCtorEq] at path ⊢ <;> omega

/-- If each vertex either bounds the loss on all walks leaving it or bounds
    the gain on all walks entering it, one set of families types every edge. -/
theorem boundedWalks {V : Type} (edge : V → Op → V → Prop)
    (bounds : ∀ i, (∃ h, Future edge i h) ∨ ∃ h, Past edge i h) :
    ∃ profile : V → Profile, ∀ i op j, edge i op j →
      ∃ shift, HasType [] op.context op.term (edgeType (profile i) (profile j) shift) := by
  classical
  let safe := fun i => ∃ h, Future edge i h
  have leftBound : ∀ i, ¬ safe i → ∃ h, Past edge i h :=
    fun i no => (bounds i).resolve_left no
  let profile (i : V) : Profile :=
    if h : safe i then .tail (leastBound h).choose
    else .capped (leastBound (leftBound i h)).choose
  refine ⟨profile,?_⟩
  intro i op j e
  apply realize
  by_cases hi : safe i
  · let a := (leastBound hi).choose
    have fa := (leastBound hi).choose_spec.1
    have hj : safe j := ⟨_,futureNext fa e⟩
    have bmin := (leastBound hj).choose_spec.2 _ (futureNext fa e)
    simp only [profile,dif_pos hi,dif_pos hj]
    cases op with
    | push => simpa [Admissible] using bmin
    | peel =>
      have once := fa j _ (Walk.cons e (Walk.nil j))
      simp [Op.weight] at once
      simp [Admissible] at bmin ⊢
      omega
  · by_cases hj : safe j
    · cases op <;> simp [profile,hi,hj,Admissible]
    · have pj := leastBound (leftBound j hj)
      have past := pj.choose_spec.1
      have amin := (leastBound (leftBound i hi)).choose_spec.2 _ (pastPrev past e)
      simp only [profile,dif_neg hi,dif_neg hj]
      cases op with
      | push =>
        have once := past i _ ((Walk.nil i).snoc e)
        simp [Op.weight] at once
        simp [Admissible] at amin ⊢
        omega
      | peel => simpa [Admissible] using amin

/-- A vertex may choose any finite constructor kind and any closed family. -/
structure Families (V : Type) where
  kind : V → Kind
  family : V → Ty
  proper : ∀ i, HasKind [] (family i) (.arr (kind i) .star)

def transition (k : Kind) (p q f : Ty) : Ty := .all k
  (.arr (.app (p.rename Nat.succ) (.var 0))
    (.app (q.rename Nat.succ) (.app (f.rename Nat.succ) (.var 0))))

def Realizable (edge : V → Op → V → Prop) : Prop :=
  ∃ fam : Families V, ∀ i op j, edge i op j →
    ∃ f, HasKind [] f (.arr (fam.kind i) (fam.kind j)) ∧
      HasType [] op.context op.term (transition (fam.kind i) (fam.family i) (fam.family j) f)

def Profile.family (p : Profile) := Ty.abs .star (p.atType (.var 0))

private theorem familyKind (p : Profile) : HasKind d p.family (.arr .star .star) := by
  cases p with
  | tail n => exact .abs (stackKind n (.var rfl))
  | capped n => exact .abs (capKind n)

private theorem familyStable (p : Profile) (r : Nat → Nat) : p.family.rename r = p.family := by
  cases p <;> simp only [Profile.family,Profile.atType,Ty.rename,stackRename,capStable] <;> rfl

private theorem familyAt (p : Profile) (x : Ty) : Conv (.app p.family x) (p.atType x) := by
  apply Conv.trans Conv.beta
  have eq : instantiate (p.atType (.var 0)) x = p.atType x := by
    cases p <;> simp only [Profile.atType,instantiate,cap,Ty.subst,stackSub] <;> rfl
  rw [eq]
  exact .refl

private theorem convertEdge {op : Op} (typed : HasType [] op.context op.term (edgeType p q n)) :
    HasType [] op.context op.term (transition .star p.family q.family (Profile.tail n).family) := by
  have eq : Conv (transition .star p.family q.family (Profile.tail n).family) (edgeType p q n) := by
    simp only [transition,familyStable,edgeType]
    exact .all (.arr (familyAt p (.var 0)) (.trans (.app .refl (familyAt (.tail n) (.var 0)))
      (familyAt q (stack n (.var 0)))))
  apply typed.conv eq.sym
  simp only [transition,familyStable]
  exact .all (.arr (.app (familyKind p) (.var rfl))
    (.app (familyKind q) (.app (familyKind (.tail n)) (.var rfl))))

/-- An admissible assignment chooses the same family at each occurrence of a vertex. -/
theorem realizableOfProfile (p : V → Profile) (ok : ∀ i op j, edge i op j → Admissible (p i) op (p j)) :
    Realizable edge := by
  refine ⟨⟨fun _ => .star, fun i => (p i).family, fun i => familyKind (p i)⟩,?_⟩
  intro i op j e
  obtain ⟨n,hit⟩ := realize (ok i op j e)
  exact ⟨(Profile.tail n).family,familyKind _,convertEdge hit⟩

/-- Bounded future loss or bounded past gain at each vertex suffices for
    the literal Fω judgments over shared families. All constructed kinds are *. -/
theorem realizableOfBounds (edge : V → Op → V → Prop)
    (bounds : ∀ i, (∃ h, Future edge i h) ∨ ∃ h, Past edge i h) : Realizable edge := by
  obtain ⟨p,ok⟩ := boundedWalks edge bounds
  refine ⟨⟨fun _ => .star, fun i => (p i).family, fun i => familyKind (p i)⟩,?_⟩
  intro i op j e
  obtain ⟨n,hit⟩ := ok i op j e
  exact ⟨(Profile.tail n).family,familyKind _,convertEdge hit⟩

/-- A peel loop can feed a distinct push loop through either operation. -/
theorem separateLoops : (∃ n, HasType [] [D] peel (edgeType (.capped 0) (.capped 0) n)) ∧
    (∃ n, HasType [] [] Term.kestrel (edgeType (.tail 0) (.tail 0) n)) ∧
    ∀ op : Op, ∃ n, HasType [] op.context op.term (edgeType (.capped 0) (.tail 0) n) := by
  exact ⟨realize (op := .peel) (p := .capped 0) (q := .capped 0) (by simp [Admissible]),
    realize (op := .push) (p := .tail 0) (q := .tail 0) (by simp [Admissible]),
    fun op => realize (op := op) (p := .capped 0) (q := .tail 0) (by cases op <;> trivial)⟩

end Problem5.Work.Q105GraphFamilies
