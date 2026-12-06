import Problem5.Work.Q086DirectionalSlots

namespace Problem5.Work.Q087FoldCycles

open Omega Q043ConsumerSets
open Q016Identity (Slot Client Typed)
open Q005CanonicalForcing (bottom)
abbrev Src := Positive.Ty

/-- Descend only through arrow children; stop at the first μ on each branch. -/
def bodies : Src → List Src
  | .var _ => []
  | .arr a b => bodies a ++ bodies b
  | .mu b => [b]

def folds (c : Client) := (c.slots.filter Slot.fold).map Slot.body

def Edge (keys : List Src) (b c : Src) : Prop :=
  b ∈ keys ∧ c ∈ keys ∧ c ∈ bodies (Positive.unfoldBody b)

inductive Path (e : Src → Src → Prop) : Src → Src → Prop where
  | one : e b c → Path e b c
  | cons : e b c → Path e c z → Path e b z

def ArrowAt (b : Src) := ∃ x y, Positive.unfoldBody b = .arr x y

/-- The cycle contains a fold whose actual unfolding exposes an arrow. -/
def GuardedCycle (keys : List Src) := ∃ b, ArrowAt b ∧ Path (Edge keys) b b

private inductive Active (keys : List Src) : Src → Prop where
  | arrow : b ∈ keys → ArrowAt b → Active keys b
  | alias : b ∈ keys → Positive.unfoldBody b = .mu c → Active keys c → Active keys b

private noncomputable def activeKeys (keys : List Src) : List Src := by
  classical exact keys.filter (fun b => decide (Active keys b))

private theorem memActive : b ∈ activeKeys keys ↔ Active keys b := by
  classical
  constructor
  · intro mem
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  · intro hb
    have inKeys : b ∈ keys := by cases hb <;> assumption
    exact List.mem_filter.mpr ⟨inKeys,decide_eq_true hb⟩

private theorem firstStep (p : Path e b z) : ∃ c, e b c ∧ (c = z ∨ Path e c z) := by
  cases p with
  | one hit => exact ⟨_,hit,.inl rfl⟩
  | cons hit more => exact ⟨_,hit,.inr more⟩

private theorem snoc (p : Path e a b) (hit : e b c) : Path e a c := by
  induction p with
  | one first => exact .cons first (.one hit)
  | cons first _ ih => exact .cons first (ih hit)

private theorem rotate (active : Active keys b) (loop : Path (Edge keys) b b) : GuardedCycle keys := by
  induction active with
  | arrow _ arr => exact ⟨_,arr,loop⟩
  | @alias x y _ form _ ih =>
    obtain ⟨z,hit,rest⟩ := firstStep loop
    have mem := hit.2.2
    simp only [form,bodies,List.mem_singleton] at mem
    subst z
    apply ih
    rcases rest with eq | tail
    · cases eq; exact .one hit
    · exact snoc tail hit

private theorem mapPath (p : Path e x y) (map : ∀ {i j}, e i j → e' i j) : Path e' x y := by
  induction p with
  | one hit => exact .one (map hit)
  | cons hit _ ih => exact .cons (map hit) ih

private theorem activeAcyclic (safe : ¬ GuardedCycle keys) : ¬ Path (Edge (activeKeys keys)) b b := by
  intro loop
  obtain ⟨_,first,_⟩ := firstStep loop
  apply safe
  apply rotate (memActive.mp first.1)
  have incl {a c} (hit : Edge (activeKeys keys) a c) : Edge keys a c := by
    refine ⟨?_,?_,hit.2.2⟩
    · exact (List.mem_filter.mp hit.1).1
    · exact (List.mem_filter.mp hit.2.1).1
  exact mapPath loop incl

private def reaches (e : Src → Src → Prop) (b c : Src) := b = c ∨ Path e b c

private noncomputable def count (p : Src → Prop) (xs : List Src) : Nat := by
  classical exact (xs.filter (fun x => decide (p x))).length

private theorem countCons {p : Src → Prop} [DecidablePred p] : count p (x::xs) = (if p x then 1 else 0) + count p xs := by
  classical
  by_cases yes : p x <;> simp [count,yes,Nat.add_comm]

private theorem countLe (xs : List Src) (incl : ∀ b, q b → p b) : count q xs ≤ count p xs := by
  classical
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have imp := incl x
    rw [countCons,countCons]
    split <;> split <;> first | omega | exact False.elim (‹¬ _› (imp (by assumption)))

private theorem countLt (xs : List Src) (incl : ∀ b, q b → p b)
    (mem : x ∈ xs) (yes : p x) (no : ¬ q x) : count q xs < count p xs := by
  classical
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [countCons,countCons]
    rcases List.mem_cons.mp mem with eq | tail
    · subst a
      have le := countLe xs incl
      simp [yes,no]; omega
    · have lt := ih tail
      have imp := incl a
      split <;> split <;> first | omega | exact False.elim (‹¬ _› (imp (by assumption)))

private theorem rankDrop {keys : List Src} (safe : ∀ b, ¬ Path (Edge keys) b b) (hit : Edge keys b c) :
    count (reaches (Edge keys) c) keys < count (reaches (Edge keys) b) keys := by
  apply countLt keys (x := b)
  · intro z hz
    rcases hz with eq | tail
    · exact .inr (eq ▸ Path.one hit)
    · exact .inr (.cons hit tail)
  · exact hit.1
  · exact .inl rfl
  · intro ret
    apply safe b
    rcases ret with eq | tail
    · cases eq; exact .one hit
    · exact .cons hit tail

/-- The finite part needing arrow expansion admits a decreasing rank.
    The remaining aliases can share the shape of their terminal leaf. -/
theorem stratification (keys : List Src) (safe : ¬ GuardedCycle keys) :
    ∃ (live : List Src) (rank : Src → Nat),
      (∀ b ∈ live, b ∈ keys) ∧ (∀ b ∈ keys, ArrowAt b → b ∈ live) ∧
      (∀ b ∈ keys, ∀ c, Positive.unfoldBody b = .mu c → c ∈ live → b ∈ live) ∧
      (∀ b, rank b < live.length + 1) ∧ (∀ {b c}, Edge live b c → rank c < rank b) := by
  let live := activeKeys keys
  refine ⟨live, fun b => count (reaches (Edge live) b) live, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ h => (List.mem_filter.mp h).1
  · exact fun _ mem arr => memActive.mpr (.arrow mem arr)
  · exact fun _ mem c alias next => memActive.mpr (.alias mem alias (memActive.mp next))
  · intro b
    exact Nat.lt_succ_of_le (List.length_filter_le ..)
  · exact rankDrop (fun _ => activeAcyclic safe)

private def eval (f : Src → Ty) : Src → Ty
  | .var _ => bottom
  | .mu b => f b
  | .arr a b => .arr (eval f a) (eval f b)

private theorem extEval (a : Src) (agree : ∀ c ∈ bodies a, f c = g c) : eval f a = eval g a := by
  induction a with
  | var => rfl
  | mu b _ => exact agree b (.head _)
  | arr a b x y =>
    simp only [eval,x (fun c m => agree c (List.mem_append_left _ m)),y (fun c m => agree c (List.mem_append_right _ m))]

private def table (ks : List Src) : Nat → Src → Ty
  | 0, _ => bottom
  | n+1, b => if b ∈ ks then eval (table ks n) (Positive.unfoldBody b) else bottom

private theorem absent (no : b ∉ ks) (n : Nat) : table ks n b = bottom := by
  cases n <;> simp [table,no]

private theorem stable {rank : Src → Nat} (decreases : ∀ {b c}, Edge ks b c → rank c < rank b) (n : Nat) :
    ∀ b ∈ ks, rank b < n → table ks n b = table ks (n+1) b := by
  induction n with
  | zero => intro _ _ lt; omega
  | succ n ih =>
    intro b mem lt
    simp only [table,if_pos mem]
    apply extEval
    intro c child
    by_cases inc : c ∈ ks
    · have smaller := decreases ⟨mem,inc,child⟩
      exact ih c inc (by omega)
    · simp [absent inc,inc]

private theorem evalProper (a : Src) (ok : ∀ b, Proper d (f b)) : Proper d (eval f a) := by
  induction a with
  | var => exact .all (.var rfl)
  | mu b _ => exact ok b
  | arr _ _ x y => exact .arr x y

private theorem tableProper (keys : List Src) (n : Nat) (b : Src) : Proper d (table keys n b) := by
  induction n generalizing b with
  | zero => exact .all (.var rfl)
  | succ n ih =>
    by_cases mem : b ∈ keys
    · simp only [table,if_pos mem]; exact evalProper _ ih
    · rw [absent mem]; exact .all (.var rfl)

/-- One finite target type for each source type, relative to the finite list
    of μ bodies actually folded. Alias-only cycles receive bottom. -/
noncomputable def image (keys : List Src) (a : Src) : Ty :=
  let ks := activeKeys keys
  eval (table ks (ks.length+1)) a

private theorem proper (keys : List Src) (a : Src) : Proper d (image keys a) :=
  evalProper a (tableProper _ _)

private theorem foldEquation (safe : ¬ GuardedCycle keys) (mem : b ∈ keys) :
    image keys (.mu b) = image keys (Positive.unfoldBody b) := by
  classical
  let ks := activeKeys keys
  let rank := fun b => count (reaches (Edge ks) b) ks
  change table ks (ks.length+1) b = eval (table ks (ks.length+1)) (Positive.unfoldBody b)
  by_cases on : Active keys b
  · have inK : b ∈ ks := memActive.mpr on
    have decreases {x y} (e : Edge ks x y) : rank y < rank x := rankDrop (fun _ => activeAcyclic safe) e
    have bound : rank b < ks.length+1 := by
      have le : rank b ≤ ks.length := List.length_filter_le ..
      omega
    exact (stable (@decreases) _ b inK bound).trans (by simp only [table,if_pos inK])
  · have off : b ∉ ks := fun inc => on (memActive.mp inc)
    rw [absent off]
    cases form : Positive.unfoldBody b with
    | var => rfl
    | arr x y => exact (on (.arrow mem ⟨x,y,form⟩)).elim
    | mu c =>
      have absentChild : c ∉ ks := fun inc => on (.alias mem form (memActive.mp inc))
      exact (absent absentChild _).symm

private theorem cast (safe : ¬ GuardedCycle keys) (o : Slot) (covers : o.fold = true → o.body ∈ keys)
    (ht : SystemF d g m (image keys o.input)) : SystemF d g m (image keys o.output) := by
  obtain ⟨f,b,v⟩ := o
  cases f with
  | true => exact (foldEquation safe (covers rfl)).symm ▸ ht
  | false =>
    change SystemF d g m (image keys (.mu b)) at ht
    change SystemF d g m (image keys (Positive.unfoldBody b))
    by_cases mem : b ∈ keys
    · exact foldEquation safe mem ▸ ht
    · have off : b ∉ activeKeys keys := fun h => mem (List.mem_filter.mp h).1
      change SystemF d g m (table (activeKeys keys) ((activeKeys keys).length+1) b) at ht
      rw [absent off] at ht
      exact .inst ht (proper keys _)

private theorem translate (keys : List Src) (safe : ¬ GuardedCycle keys) (h : Typed g c a)
    (covers : ∀ o ∈ c.slots, o.fold = true → o.body ∈ keys) :
    SystemF d (g.map (image keys)) c.erase (image keys a) := by
  induction h with
  | var loc _ => exact .var (by simp [loc]) (proper _ _)
  | lam _ _ ih => exact .lam (proper _ _) (ih covers)
  | app _ _ f u =>
    exact .app (f fun o mem => covers o (List.mem_append_left _ mem))
      (u fun o mem => covers o (List.mem_append_right _ mem))
  | call o _ ih => exact cast safe o (covers o (.head _)) (ih fun z mem => covers z (.tail o mem))

/-- Acyclicity is needed only for cycles visiting an arrow. This translation
    of an original source certificate preserves its subject and all open variables. -/
theorem typeWithoutCycle (h : Typed g c a) (safe : ¬ GuardedCycle (folds c)) :
    SystemF d (g.map (image (folds c))) c.erase (image (folds c) a) := by
  apply translate _ safe h
  intro o mem direction
  exact List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨mem,direction⟩,rfl⟩

/-- A guarded cycle is necessary in every source certificate for a separator. -/
theorem everyCertificate (h : Typed g c a) (bad : ¬ Omega.Typable c.erase) : GuardedCycle (folds c) := by
  apply Classical.byContradiction
  intro safe
  exact bad ⟨[],g.map (image (folds c)),_,by
    intro t mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    exact kindOf (proper _ b),embed (typeWithoutCycle h safe)⟩

/-- One can check any certificate of the original term, including in a different
    valid source context, before performing any term reduction or representation. -/
theorem separationNeedsCycles : Target.Separation ↔
    ∃ m, Positive.Typable m ∧ (∀ {g c a}, Typed g c a → c.erase = m → GuardedCycle (folds c)) ∧
      ¬ Omega.Typable m := by
  constructor
  · rintro ⟨m,pos,bad⟩
    exact ⟨m,pos,fun h eq => everyCertificate h (eq.symm ▸ bad),bad⟩
  · rintro ⟨m,pos,_,bad⟩; exact ⟨m,pos,bad⟩

/-- A single proper target image per source type. Arrows and the folded
    equations agree up to the full constructor β-conversion of Fω at d. -/
def UniformFolds (d : List Kind) (keys : List Src) : Prop :=
  ∃ E : Src → Ty, (∀ a, HasKind d (E a) .star) ∧
    (∀ a b, Conv (E (.arr a b)) (.arr (E a) (E b))) ∧
    ∀ b ∈ keys, Conv (E (.mu b)) (E (Positive.unfoldBody b))

private theorem bodyBound (N : Src → Ty) (arr : ∀ a b, N (.arr a b) = .arr (N a) (N b))
    (a : Src) (mem : b ∈ bodies a) : Q022Callbacks.nodes (N (.mu b)) ≤ Q022Callbacks.nodes (N a) := by
  induction a with
  | var => cases mem
  | mu t _ => obtain rfl := List.mem_singleton.mp mem; exact Nat.le_refl _
  | arr x y hx hy =>
    rw [arr]
    simp only [Q022Callbacks.nodes]
    rcases List.mem_append.mp mem with left | right
    · have le := hx left; omega
    · have le := hy right; omega

private theorem excludesModel (N : Src → Ty) (arr : ∀ a b, N (.arr a b) = .arr (N a) (N b))
    (eqs : ∀ b ∈ keys, N (.mu b) = N (Positive.unfoldBody b)) : ¬ GuardedCycle keys := by
  let size := fun b => Q022Callbacks.nodes (N (.mu b))
  have weak {b c} (p : Path (Edge keys) b c) : size c ≤ size b := by
    have decrease {x y} (hit : Edge keys x y) : size y ≤ size x := by
      dsimp [size]; rw [eqs x hit.1]; exact bodyBound N arr _ hit.2.2
    induction p with
    | one e => exact decrease e
    | cons e _ ih => exact Nat.le_trans ih (decrease e)
  rintro ⟨x,⟨a,b,form⟩,loop⟩
  obtain ⟨y,hit,tail⟩ := firstStep loop
  have strict : size y < size x := by
    dsimp [size]; rw [eqs x hit.1,form,arr]
    simp only [Q022Callbacks.nodes]
    have child := hit.2.2; rw [form] at child
    rcases List.mem_append.mp child with left | right
    · have bound := bodyBound N arr _ left; omega
    · have bound := bodyBound N arr _ right; omega
  rcases tail with eq | rest
  · subst y; exact Nat.lt_irrefl _ strict
  · exact (Nat.not_lt_of_ge (weak rest)) strict

/-- Absence of a guarded fold cycle is also necessary for *any* such uniform
    interpretation, even with arbitrary finite kinds and constructor conversion. -/
theorem uniformIff (d : List Kind) (keys : List Src) : UniformFolds d keys ↔ ¬ GuardedCycle keys := by
  constructor
  · rintro ⟨E,kinds,arrows,equations⟩
    let N := fun a => (Q023Normalization.normalizeKind (kinds a)).choose
    have fact (a) : Q020Spine.BetaNormal (N a) ∧ Conv (E a) (N a) :=
      (Q023Normalization.normalizeKind (kinds a)).choose_spec
    have unique {t u : Ty} (nt : Q020Spine.BetaNormal t) (nu : Q020Spine.BetaNormal u) (eq : Conv t u) : t = u := by
      obtain ⟨v,lt,lu⟩ := Q006Confluence.convJoin eq
      exact (Q020Spine.normalStarEq nt lt).symm.trans (Q020Spine.normalStarEq nu lu)
    apply excludesModel N
    · intro a b
      exact unique (fact _).1 (.arr (fact a).1 (fact b).1)
        ((fact _).2.sym.trans ((arrows a b).trans (.arr (fact a).2 (fact b).2)))
    · intro b mem
      exact unique (fact _).1 (fact _).1 ((fact _).2.sym.trans ((equations b mem).trans (fact _).2))
  · intro safe
    refine ⟨image keys,fun a => kindOf (proper keys a),fun _ _ => .refl,?_⟩
    intro b member
    rw [foldEquation safe member]
    exact .refl

/-- The legal self-alias μX.X has a directed cycle with no arrow on it. -/
theorem aliasControl :
    let b := Positive.Ty.var 0
    Path (Edge [b]) b b ∧ ¬ GuardedCycle [b] := by
  intro b
  refine ⟨.one ⟨.head _,.head _,.head _⟩,?_⟩
  rintro ⟨x,⟨a,c,eq⟩,loop⟩
  obtain ⟨_,hit,_⟩ := firstStep loop
  obtain rfl : x = b := List.mem_singleton.mp hit.1
  cases eq

/-- Two different folded bodies can return via a μ alias and then an arrow. -/
theorem mutualControl :
    let dom := Positive.Ty.mu (.var 0)
    let outer := Positive.Ty.mu (.arr dom (.var 1))
    let inner := Positive.Ty.arr dom (.mu outer)
    outer ≠ inner ∧ Positive.valid (.mu outer) = true ∧ Positive.valid (.mu inner) = true ∧
      GuardedCycle [outer,inner] := by
  intro dom outer inner
  have ret : Edge [outer,inner] inner outer := by unfold Edge; decide
  have next : Edge [outer,inner] outer inner := by unfold Edge; decide
  exact ⟨by decide,by decide,by decide,inner,⟨dom,.mu outer,rfl⟩,.cons ret (.one next)⟩

/-- This arrow-headed fold was rejected by the uniform erasure. The acyclic
    interpretation gives the open variable a strict typing in its translated context. -/
theorem acyclicArrowFold :
    let o : Slot := ⟨true,.arr (.var 1) (.var 1),by decide⟩
    let c : Client := .call o (.var 0)
    Typed [o.input] c o.output ∧ Q086DirectionalSlots.arrowFold o = true ∧
      ¬ GuardedCycle (folds c) ∧
      SystemF [] [image (folds c) o.input] c.erase (image (folds c) o.output) := by
  intro o c
  have src : Typed [o.input] c o.output := .call o (.var rfl (by decide))
  have safe : ¬ GuardedCycle (folds c) := by
    rintro ⟨b,_,cycle⟩
    obtain ⟨z,hit,_⟩ := firstStep cycle
    obtain rfl : b = o.body := List.mem_singleton.mp hit.1
    exact List.not_mem_nil hit.2.2
  exact ⟨src,rfl,safe,typeWithoutCycle src safe⟩

/-- The blocked construction at a true stream cycle can still have a typable
    original subject. This certificate has an actual fold and a real self-edge. -/
theorem cyclicTypableControl :
    let o := Q005CanonicalForcing.foldStreamSlot
    let c : Client := .call o (.var 0)
    Typed [o.input] c o.output ∧ GuardedCycle (folds c) ∧ Omega.Typable c.erase := by
  intro o c
  have self : Edge (folds c) o.body o.body := by unfold Edge; decide
  exact ⟨.call o (.var rfl (by decide)),⟨o.body,⟨_,_,rfl⟩,.one self⟩,
    [],[bottom],bottom,by simp +contextual [bottom]; exact .all (.var rfl),.var rfl (.all (.var rfl))⟩

end Problem5.Work.Q087FoldCycles
