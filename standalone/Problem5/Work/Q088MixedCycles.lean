import Problem5.Work.Q087FoldCycles
import Problem5.Work.Q012RoleGraph

namespace Problem5.Work.Q088MixedCycles

open Omega Q087FoldCycles Q012RoleGraph
open Q016Identity (Slot Client Typed)

/-- A body is mixed only if both directions occur in this very certificate. -/
def unfolds (c : Client) := (c.slots.filter (fun o => !o.fold)).map Slot.body
def mixed (c : Client) := (folds c).filter (fun b => decide (b ∈ unfolds c))

private theorem mixedMem : b ∈ mixed c ↔ b ∈ folds c ∧ b ∈ unfolds c := by simp [mixed]

/-- An alias chain which ends outside the mixed set at a folded body must
    inherit that body's store shape. A closed loop of aliases has no such end. -/
private inductive Stores (keys marked : List Src) : Src → Prop where
  | leaf : b ∉ keys → b ∈ marked → Stores keys marked b
  | alias : b ∈ keys → Positive.unfoldBody b = .mu c → Stores keys marked c → Stores keys marked b

private noncomputable def leaf (keys marked : List Src) (b : Src) : Shape := by
  classical exact if Stores keys marked b then .store else .neverLam

private theorem leafOutside (off : b ∉ keys) : leaf keys marked b = (if b ∈ marked then .store else .neverLam) := by
  classical
  have eq : Stores keys marked b ↔ b ∈ marked := by
    constructor
    · intro h
      cases h with
      | leaf _ m => exact m
      | alias mem _ _ => exact (off mem).elim
    · exact fun mem => .leaf off mem
  simp [leaf,eq]

private theorem leafAlias (mem : b ∈ keys) (form : Positive.unfoldBody b = .mu c) :
    leaf keys marked b = leaf keys marked c := by
  classical
  have eq : Stores keys marked b ↔ Stores keys marked c := by
    constructor
    · intro h
      cases h with
      | leaf no _ => exact (no mem).elim
      | alias _ alias next => cases alias.symm.trans form; exact next
    · exact .alias mem form
  simp only [leaf,eq]

private theorem leafVar (mem : b ∈ keys) (form : Positive.unfoldBody b = .var i) :
    leaf keys marked b = .neverLam := by
  classical
  have off : ¬ Stores keys marked b := by
    intro h
    cases h with
    | leaf no _ => exact no mem
    | alias _ alias _ => cases alias.symm.trans form
  simp [leaf,off]

private def evaluate (μ : Src → Shape) : Src → Shape
  | .var _ => .neverLam
  | .mu b => μ b
  | .arr a b => .arr (evaluate μ a) (evaluate μ b)

private theorem locality (t : Src) (agree : ∀ b ∈ bodies t, f b = g b) : evaluate f t = evaluate g t := by
  induction t with
  | var => rfl
  | mu b _ => exact agree b (.head _)
  | arr a b x y =>
    simp only [evaluate,x (fun c m => agree c (List.mem_append_left _ m)),y (fun c m => agree c (List.mem_append_right _ m))]

private def layers (live : List Src) (boundary : Src → Shape) : Nat → Src → Shape
  | 0, b => boundary b
  | n+1, b => if b ∈ live then evaluate (layers live boundary n) (Positive.unfoldBody b) else boundary b

private theorem outside (off : b ∉ live) (n : Nat) : layers live boundary n b = boundary b := by
  cases n <;> simp [layers,off]

private theorem stable {rank : Src → Nat} (desc : ∀ {b c}, Edge live b c → rank c < rank b) (n : Nat) :
    ∀ b ∈ live, rank b < n → layers live boundary n b = layers live boundary (n+1) b := by
  induction n with
  | zero => intro _ _ lt; omega
  | succ n ih =>
    intro b mem lt
    simp only [layers,if_pos mem]
    apply locality
    intro c edge
    by_cases on : c ∈ live
    · have small := desc ⟨mem,on,edge⟩
      exact ih c on (by omega)
    · simp [outside on,on]

structure ShapeAssignment (keys marked : List Src) where
  F : Src → Shape
  arrow : ∀ a b, F (.arr a b) = .arr (F a) (F b)
  unfoldEq : ∀ b ∈ keys, F (.mu b) = F (Positive.unfoldBody b)
  terminal : ∀ b, b ∉ keys → F (.mu b) = (if b ∈ marked then .store else .neverLam)

private theorem assign (keys marked : List Src) (safe : ¬ GuardedCycle keys) : Nonempty (ShapeAssignment keys marked) := by
  obtain ⟨live,rank,subset,arrows,aliases,bound,desc⟩ := stratification keys safe
  let boundary := leaf keys marked
  let table := layers live boundary (live.length+1)
  refine ⟨⟨evaluate table, fun _ _ => rfl, ?_, ?_⟩⟩
  · intro b mem
    change table b = evaluate table (Positive.unfoldBody b)
    by_cases on : b ∈ live
    · exact (stable (@desc) _ b on (bound b)).trans (by simp only [layers,if_pos on]; rfl)
    · change layers live boundary _ b = _
      rw [outside on]
      cases h : Positive.unfoldBody b with
      | var i => exact leafVar mem h
      | arr a c => exact (on (arrows b mem ⟨a,c,h⟩)).elim
      | mu c =>
        have off : c ∉ live := fun hc => on (aliases b mem c h hc)
        exact (leafAlias mem h).trans (outside off _).symm
  · intro b off
    exact (outside (fun on => off (subset b on)) _).trans (leafOutside off)

private def Tagged (d : List Kind) (e : List Ty) (m : Term) (s : Shape) :=
  ∃ i, HasKind d i (indexKind s) ∧ HasType d e m (atIndex s i)

private theorem storeResult (h : Tagged d e m s) : Tagged d e m .store := by
  obtain ⟨i,ki,term⟩ := h
  have k := HasKind.app (familyKind s) ki
  exact ⟨_,k,.conv term (openStore _).sym (.app (familyKind .store) k)⟩

private theorem releaseResult (h : Tagged d e m .neverLam) (s : Shape) : Tagged d e m s := by
  obtain ⟨i,ki,term⟩ := h
  have empty : HasType d e m (.all .star (.var 0)) := .conv term .beta (.all (.var rfl))
  exact ⟨_,seedKind _,.inst empty (.app (familyKind s) (seedKind _))⟩

private theorem translation (h : Typed g c a) (ref : Client) (S : ShapeAssignment (mixed ref) (folds ref))
    (covers : ∀ o ∈ c.slots, o ∈ ref.slots) (hs : IndexAssignment d (g.map S.F) e) :
    Tagged d e c.erase (S.F a) := by
  induction h generalizing d e with
  | @var ctx n t loc _ =>
    obtain ⟨i,ki,found⟩ := hs n (S.F t) (by simp [loc])
    exact ⟨i,ki,.var found (.app (familyKind _) ki)⟩
  | lam _ _ ih =>
    rw [S.arrow]
    obtain ⟨j,kj,hb⟩ := ih covers (extendAssignment hs)
    exact ⟨_,.abs kj,closeArrow kj hb⟩
  | app _ _ f u =>
    obtain ⟨j,kj,hf⟩ := f (fun o mem => covers o (List.mem_append_left _ mem)) hs
    rw [S.arrow] at kj hf
    obtain ⟨i,ki,hu⟩ := u (fun o mem => covers o (List.mem_append_right _ mem)) hs
    exact ⟨_,.app kj ki,useArrow hf kj hu ki⟩
  | call o _ ih =>
    have allowed := covers o (.head _)
    have ht := ih (fun z mem => covers z (.tail o mem)) hs
    obtain ⟨direction,b,v⟩ := o
    cases direction with
    | true =>
      change Tagged _ _ _ (S.F (Positive.unfoldBody b)) at ht
      change Tagged _ _ _ (S.F (.mu b))
      by_cases both : b ∈ mixed ref
      · rw [S.unfoldEq b both]; exact ht
      · have present : b ∈ folds ref := List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨allowed,rfl⟩,rfl⟩
        rw [S.terminal b both,if_pos present]; exact storeResult ht
    | false =>
      change Tagged _ _ _ (S.F (.mu b)) at ht
      change Tagged _ _ _ (S.F (Positive.unfoldBody b))
      by_cases both : b ∈ mixed ref
      · rw [S.unfoldEq b both] at ht; exact ht
      · have present : b ∈ unfolds ref := List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨allowed,rfl⟩,rfl⟩
        have off : b ∉ folds ref := fun h => both (mixedMem.mpr ⟨h,present⟩)
        rw [S.terminal b both,if_neg off] at ht
        exact releaseResult ht _

/-- Cycles outside the mixed set impose no restriction. Every tag has its actual
    finite kind. A binder uses one shape and one tag across all its occurrences. -/
theorem typeWithoutMixedCycle (h : Typed g c a) (safe : ¬ GuardedCycle (mixed c)) : Typable c.erase := by
  obtain ⟨S⟩ := assign (mixed c) (folds c) safe
  let entry := fun t => atIndex t (seed (indexKind t))
  let shapes := g.map S.F
  have hs : IndexAssignment [] shapes (shapes.map entry) := by
    intro n t loc
    exact ⟨_,seedKind _,by simp [entry,loc]⟩
  obtain ⟨_,_,ht⟩ := translation h c S (fun _ mem => mem) hs
  refine ⟨[],shapes.map entry,_,?_,ht⟩
  intro t mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact .app (familyKind b) (seedKind _)

/-- This necessary condition holds separately in every certificate of an excluded raw term. -/
theorem everyCertificate (h : Typed g c a) (bad : ¬ Typable c.erase) : GuardedCycle (mixed c) :=
  Classical.byContradiction (fun safe => bad (typeWithoutMixedCycle h safe))

theorem separationNeedsMixedCycles : Target.Separation ↔
    ∃ m, Positive.Typable m ∧ (∀ {g c a}, Typed g c a → c.erase = m → GuardedCycle (mixed c)) ∧
      ¬ Typable m := by
  constructor
  · rintro ⟨m,pos,bad⟩
    exact ⟨m,pos,fun h eq => everyCertificate h (eq.symm ▸ bad),bad⟩
  · rintro ⟨m,pos,_,bad⟩; exact ⟨m,pos,bad⟩

/-- Erase only casts above the first application. A prefix of lambdas is
    rebuilt in the same source context at its recovered result type. -/
def core : Client → Client
  | .var i => .var i
  | .app t u => .app t u
  | .lam t => .lam (core t)
  | .call _ t => core t

private theorem recover (h : Typed g c a) : ∃ b, Typed g (core c) b ∧ (core c).erase = c.erase := by
  induction h with
  | var loc ok => exact ⟨_,.var loc ok,rfl⟩
  | app hf hu _ _ => exact ⟨_,.app hf hu,rfl⟩
  | lam ok _ ih =>
    obtain ⟨b,hb,same⟩ := ih
    exact ⟨_,.lam ok hb,congrArg Term.lam same⟩
  | call o _ ih => exact ih

/-- All necessary mixed-cycle casts already occur in the two premise trees
    of the first application under the outer lambdas and casts. -/
theorem firstApplication (h : Typed g c a) (safe : ¬ GuardedCycle (mixed (core c))) : Typable c.erase := by
  obtain ⟨_,hc,same⟩ := recover h
  exact same ▸ typeWithoutMixedCycle hc safe

theorem everyCore (h : Typed g c a) (bad : ¬ Typable c.erase) : GuardedCycle (mixed (core c)) :=
  Classical.byContradiction (fun safe => bad (firstApplication h safe))

private def code : Shape → Ty
  | .neverLam => .all .star (.var 0)
  | .store => .arr (.all .star (.var 0)) (.all .star (.var 0))
  | .arr a b => .arr (code a) (code b)

private theorem codeKind (s : Shape) : HasKind d (code s) .star := by
  induction s with
  | neverLam => exact .all (.var rfl)
  | store => exact .arr (.all (.var rfl)) (.all (.var rfl))
  | arr _ _ x y => exact .arr x y

/-- A finite solution for prescribed terminal shapes exists exactly when the mixed graph passes. -/
theorem shapeIff (keys marked : List Src) : Nonempty (ShapeAssignment keys marked) ↔ ¬ GuardedCycle keys := by
  constructor
  · rintro ⟨S⟩
    apply (uniformIff [] keys).mp
    refine ⟨fun t => code (S.F t),fun t => codeKind _,?_,?_⟩
    · intro a b; dsimp only; rw [S.arrow]; exact .refl
    · intro b mem; dsimp only; rw [S.unfoldEq b mem]; exact .refl
  · exact assign keys marked

private def pairUses (f u : Slot) : Client :=
  .lam (.lam (.lam (.app (.app (.var 2) (.call f (.var 1))) (.call u (.var 0)))))

private def observer (f u : Slot) := Positive.Ty.arr f.output (.arr u.output (.var 0))

private theorem validEnds (o : Slot) : Positive.valid o.input = true ∧ Positive.valid o.output = true := by
  obtain ⟨direction,b,v⟩ := o
  cases direction with
  | true => exact ⟨Q001Basis.unfoldValid v,v⟩
  | false => exact ⟨v,Q001Basis.unfoldValid v⟩

private theorem sourcePair (f u : Slot) : Typed [] (pairUses f u) (.arr (observer f u) (.arr f.input (.arr u.input (.var 0)))) := by
  have v : Positive.valid (observer f u) = true := by simp [observer,Positive.valid,(validEnds f).2,(validEnds u).2]
  exact .lam v (.lam (validEnds f).1 (.lam (validEnds u).1
    (.app (.app (.var rfl v) (.call f (.var rfl (validEnds f).1))) (.call u (.var rfl (validEnds u).1)))))

private theorem noEmpty : ¬ GuardedCycle [] := by
  rintro ⟨_,_,path⟩
  cases path with
  | one h => exact List.not_mem_nil h.1
  | cons h _ => exact List.not_mem_nil h.1

/-- Both one-sided graphs have a real arrow self-cycle. A single raw observer
    receives the outputs of the actual fold and unfold of different streams. -/
theorem differentStreams :
    let f := Q005CanonicalForcing.foldStreamSlot
    let u : Slot := ⟨false,.arr (.arr (.var 1) (.var 1)) (.var 0),by decide⟩
    let c := pairUses f u
    Typed [] c (.arr (observer f u) (.arr f.input (.arr u.input (.var 0)))) ∧
      GuardedCycle (folds c) ∧ GuardedCycle (unfolds c) ∧ mixed c = [] ∧ Typable c.erase := by
  intro f u c
  have hf : Edge (folds c) f.body f.body := by unfold Edge; decide
  have hu : Edge (unfolds c) u.body u.body := by unfold Edge; decide
  have empty : mixed c = [] := by decide
  exact ⟨sourcePair f u,⟨f.body,⟨_,_,rfl⟩,.one hf⟩,⟨u.body,⟨_,_,rfl⟩,.one hu⟩,empty,
    typeWithoutMixedCycle (sourcePair f u) (empty ▸ noEmpty)⟩

/-- The identical raw observer can also receive the two directions of one
    stream at different occurrences. That certificate has no finite shape assignment. -/
theorem sameStream :
    let f := Q005CanonicalForcing.foldStreamSlot
    let u : Slot := ⟨false,f.body,f.ok⟩
    let c := pairUses f u
    Typed [] c (.arr (observer f u) (.arr f.input (.arr u.input (.var 0)))) ∧
      GuardedCycle (mixed c) ∧ ¬ Nonempty (ShapeAssignment (mixed c) (folds c)) ∧ Typable c.erase := by
  intro f u c
  have edge : Edge (mixed c) f.body f.body := by unfold Edge; decide
  have cycle : GuardedCycle (mixed c) := ⟨f.body,⟨_,_,rfl⟩,.one edge⟩
  exact ⟨sourcePair f u,cycle,fun h => (shapeIff _ _).mp h cycle,differentStreams.2.2.2.2⟩

/-- Mixed aliases inherit distinct off-graph terminal choices even though
    their own one-step unfolding never exposes an arrow. -/
theorem aliasBoundary :
    let terminal : Src := .arr (.var 1) (.var 0)
    let b : Src := .mu (.arr (.var 2) (.var 0))
    Positive.unfoldBody b = .mu terminal ∧
      (∀ S : ShapeAssignment [b] [b,terminal], S.F (.mu b) = .store) ∧
      (∀ S : ShapeAssignment [b] [b], S.F (.mu b) = .neverLam) ∧
      Nonempty (ShapeAssignment [b] [b,terminal]) ∧ Nonempty (ShapeAssignment [b] [b]) := by
  intro t b
  have form : Positive.unfoldBody b = .mu t := rfl
  have off : t ∉ [b] := by decide
  have safe : ¬ GuardedCycle [b] := by
    rintro ⟨x,⟨a,c,arr⟩,loop⟩
    have member : x ∈ [b] := by cases loop with | one h => exact h.1 | cons h _ => exact h.1
    obtain rfl := List.mem_singleton.mp member
    cases form.symm.trans arr
  refine ⟨form,?_,?_,assign _ _ safe,assign _ _ safe⟩
  · intro S; rw [S.unfoldEq b (.head _),form,S.terminal t off,if_pos (by simp)]
  · intro S; rw [S.unfoldEq b (.head _),form,S.terminal t off,if_neg off]

end Problem5.Work.Q088MixedCycles
