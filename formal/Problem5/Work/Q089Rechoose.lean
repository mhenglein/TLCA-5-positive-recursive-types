import Problem5.Work.Q088MixedCycles

namespace Problem5.Work.Q089Rechoose

open Q012RoleGraph (Shape)
open Q016Identity (Slot Client Typed)
open Q087FoldCycles (Src folds GuardedCycle)
open Q088MixedCycles (ShapeAssignment mixed unfolds)

/-- The two terminal operations can only forget a type to store or release
    the empty leaf. There is no subtyping under a finite arrow. -/
def Flow (a b : Shape) : Prop := a = .neverLam ∨ b = .store ∨ a = b

private theorem compose (h : Flow a b) (k : Flow b c) : Flow a c := by
  rcases h with bot | top | eq
  · exact .inl bot
  · rcases k with bot | top' | eq <;> simp_all [Flow]
  · exact eq ▸ k

inductive Weak : List Shape → Term → Shape → Prop where
  | var : g[i]? = some a → Flow a b → Weak g (.var i) b
  | lam : Weak (a::g) m b → Flow (.arr a b) v → Weak g (.lam m) v
  | app : Weak g f (.arr a b) → Weak g u a → Flow b v → Weak g (.app f u) v

theorem relax (h : Weak g m a) (bigger : Flow a b) : Weak g m b := by
  cases h with
  | var loc fl => exact .var loc (compose fl bigger)
  | lam body fl => exact .lam body (compose fl bigger)
  | app f u fl => exact .app f u (compose fl bigger)

private theorem replay (h : Typed g c a) (ref : Client) (S : ShapeAssignment (mixed ref) (folds ref))
    (cover : ∀ o ∈ c.slots, o ∈ ref.slots) : Weak (g.map S.F) c.erase (S.F a) := by
  induction h with
  | @var ctx i t loc _ => exact .var (a := S.F t) (by simp [loc]) (.inr (.inr rfl))
  | lam _ _ body => rw [S.arrow]; exact .lam (body cover) (.inr (.inr rfl))
  | app _ _ fn arg =>
    have hf := fn fun o mem => cover o (List.mem_append_left _ mem)
    rw [S.arrow] at hf
    exact .app hf (arg fun o mem => cover o (List.mem_append_right _ mem)) (.inr (.inr rfl))
  | call o _ ih =>
    have allowed := cover o (.head _)
    have ht := ih fun z mem => cover z (.tail o mem)
    obtain ⟨d,b,v⟩ := o
    cases d with
    | true =>
      change Weak _ _ (S.F (Positive.unfoldBody b)) at ht
      change Weak _ _ (S.F (.mu b))
      by_cases mem : b ∈ mixed ref
      · rw [S.unfoldEq b mem]; exact ht
      · have inside : b ∈ folds ref := List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨allowed,rfl⟩,rfl⟩
        rw [S.terminal b mem,if_pos inside]; exact relax ht (.inr (.inl rfl))
    | false =>
      change Weak _ _ (S.F (.mu b)) at ht
      change Weak _ _ (S.F (Positive.unfoldBody b))
      by_cases mem : b ∈ mixed ref
      · rw [S.unfoldEq b mem] at ht; exact ht
      · have inside : b ∈ unfolds ref := List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨allowed,rfl⟩,rfl⟩
        have off : b ∉ folds ref := fun m => mem (by simp [mixed,m,inside])
        rw [S.terminal b mem,if_neg off] at ht
        exact relax ht (.inl rfl)

/-- A necessary syntactic test on the raw term, independent of its chosen
    source types, context, binder names and number of casts. -/
theorem weakOfSafe (h : Typed g c a) (safe : ¬ GuardedCycle (mixed c)) :
    ∃ ctx t, Weak ctx c.erase t := by
  obtain ⟨S⟩ := (Q088MixedCycles.shapeIff (mixed c) (folds c)).mpr safe
  exact ⟨_,_,replay h c S (fun _ mem => mem)⟩

private theorem lookupFlow (h : Weak g (.var i) t) (atI : g[i]? = some a) : Flow a t := by
  cases h with
  | var loc fl => cases Option.some.inj (loc.symm.trans atI); exact fl

private theorem exactFn (h : Weak g (.var i) (.arr a b)) (atI : g[i]? = some t) (nb : t ≠ .neverLam) :
    t = .arr a b := by
  rcases lookupFlow h atI with empty | top | eq
  · exact (nb empty).elim
  · cases top
  · exact eq

private theorem appParts (h : Weak g (.app f u) t) :
    ∃ a b, Weak g f (.arr a b) ∧ Weak g u a ∧ Flow b t := by
  cases h with | app hf hu fl => exact ⟨_,_,hf,hu,fl⟩

private theorem lamParts (h : Weak g (.lam m) t) :
    ∃ a b, Weak (a::g) m b ∧ Flow (.arr a b) t := by
  cases h with | lam hb fl => exact ⟨_,_,hb,fl⟩

theorem lamBody (h : Weak g (.lam m) (.arr a b)) : Weak (a::g) m b := by
  obtain ⟨x,y,h,fl⟩ := lamParts h
  rcases fl with bot | top | eq
  · cases bot
  · cases top
  · cases eq; exact h

private theorem lamNonempty (h : Weak g (.lam m) t) : t ≠ .neverLam := by
  obtain ⟨_,_,_,fl⟩ := lamParts h
  rintro rfl
  rcases fl with bot | top | eq <;> cases ‹_ = _›

private theorem appliedNonstore (h : Weak g (.var i) (.arr a b)) (atI : g[i]? = some t) : t ≠ .store := by
  rintro rfl
  rcases lookupFlow h atI with bot | top | eq <;> cases ‹_ = _›

private theorem noSelf (a b : Shape) : Shape.arr a b ≠ b := by
  intro eq
  have sizes := congrArg sizeOf eq
  simp at sizes

private theorem noPair (k : Weak g Term.kestrel (.arr t t))
    (peel : Weak h (.lam (.app (.var 0) arg)) (.arr t t)) : False := by
  have inner := lamBody k
  obtain ⟨p,q,receiver,_,out⟩ := appParts (lamBody peel)
  obtain rfl := exactFn receiver rfl (lamNonempty inner)
  have keep := lookupFlow (lamBody inner) (show (p :: Shape.arr p q :: g)[1]? = some (.arr p q) from rfl)
  rcases keep with bot | top | eq
  · cases bot
  · cases top
    rcases out with bot | top | eq <;> cases ‹_ = _›
  · exact noSelf _ _ eq

/-- A single numeral cannot be passed both K and a peel at its finite shape.
    Both s calls in Church two enforce codomain-to-domain flow for its parameter. -/
private theorem sharedCalls (num : Weak g (.lam (.lam (.app (.var 1) (.app (.var 1) tail)))) n)
    (callK : Weak q (.app (.var i) Term.kestrel) y) (atK : q[i]? = some n)
    (callP : Weak h (.app (.var j) (.lam (.app (.var 0) arg))) z) (atP : h[j]? = some n) : False := by
  obtain ⟨a,b,headK,k,_⟩ := appParts callK
  obtain rfl := exactFn headK atK (lamNonempty num)
  obtain ⟨a',b',headP,peel,_⟩ := appParts callP
  obtain ⟨rfl,rfl⟩ := Shape.arr.inj (exactFn headP atP (by intro eq; cases eq))
  obtain ⟨zTy,_,twice,_⟩ := lamParts (lamBody num)
  obtain ⟨u,v,outer,once,_⟩ := appParts twice
  obtain rfl := exactFn outer (show (zTy::a::g)[1]? = some a from rfl) (lamNonempty k)
  obtain ⟨u',v',inside,_,back⟩ := appParts once
  obtain ⟨rfl,rfl⟩ := Shape.arr.inj (exactFn inside (show (zTy::Shape.arr u v::g)[1]? = some _ from rfl)
    (by intro eq; cases eq))
  rcases back with bot | top | eq
  · exact lamNonempty (lamBody k) bot
  · obtain ⟨_,_,recv,_,_⟩ := appParts (lamBody peel)
    exact appliedNonstore recv rfl top
  · cases eq; exact noPair k peel

/-- λa.(λn.(λz.n K) (n (λr.r a))) m. The two uses share exactly one binder. -/
def use (m : Term) : Term :=
  .lam (.app (.lam (.app (.lam (.app (.var 1) Term.kestrel))
    (.app (.var 0) (.lam (.app (.var 0) (.var 2)))))) m)

abbrev subject := use Term.two

/-- The test excludes every finite shape typing in every ambient context. -/
theorem noWeakDouble (tail : Term) :
    ¬ Weak g (use (.lam (.lam (.app (.var 1) (.app (.var 1) tail))))) t := by
  intro h
  obtain ⟨_,_,outer,_⟩ := lamParts h
  obtain ⟨_,_,head,num,_⟩ := appParts outer
  obtain ⟨_,_,inner,peel,_⟩ := appParts (lamBody head)
  exact sharedCalls num (lamBody inner) rfl peel rfl

theorem noWeak : ¬ Weak g subject t := noWeakDouble (.var 0)

theorem useSourceIn (hn : Positive.HasType (Q012.atom :: g) m
    (Positive.Ty.arr (.arr Q012.stream Q012.stream) (.arr Q012.stream Q012.stream))) : Positive.HasType g (use m)
    (.arr Q012.atom (.arr Q012.stream Q012.stream)) := by
  let R := Q012.stream
  let E := Positive.Ty.arr R R
  let N := Positive.Ty.arr E E
  have k : Positive.HasType (E::N::Q012.atom::g) Term.kestrel E :=
    .lam rfl (.fold (b := Q012.body) rfl (.lam rfl (.var rfl rfl)))
  have peel : Positive.HasType (N::Q012.atom::g) (.lam (.app (.var 0) (.var 2))) E :=
    .lam rfl (.app (.unfold (b := Q012.body) (.var rfl rfl)) (.var rfl rfl))
  exact .lam rfl (.app (.lam rfl (.app (.lam rfl (.app (.var rfl rfl) k)) (.app (.var rfl rfl) peel))) hn)

theorem useSource (hn : Positive.HasType [Q012.atom] m
    (Positive.Ty.arr (.arr Q012.stream Q012.stream) (.arr Q012.stream Q012.stream))) : Positive.HasType [] (use m)
    (.arr Q012.atom (.arr Q012.stream Q012.stream)) := useSourceIn hn

theorem numeralPositive (n : Nat) : Positive.HasType [] (use (Q010.numeral n))
    (.arr Q012.atom (.arr Q012.stream Q012.stream)) := by
  let R := Q012.stream
  let E := Positive.Ty.arr R R
  let N := Positive.Ty.arr E E
  have loop (j : Nat) : Positive.HasType [R,E,Q012.atom] (Q010.iterTerm (.var 1) (.var 0) j) R := by
    induction j with
    | zero => exact .var rfl rfl
    | succ _ ih => exact .app (.var rfl rfl) ih
  have num : Positive.HasType [Q012.atom] (Q010.numeral n) N := .lam rfl (.lam rfl (loop n))
  exact useSource num

theorem source : Positive.HasType [] subject (.arr Q012.atom (.arr Q012.stream Q012.stream)) :=
  numeralPositive 2

theorem unavoidableDouble (tail : Term) (h : Typed g c a)
    (same : c.erase = use (.lam (.lam (.app (.var 1) (.app (.var 1) tail))))) :
    GuardedCycle (mixed c) := by
  apply Classical.byContradiction
  intro safe
  obtain ⟨_,_,typed⟩ := weakOfSafe h safe
  exact noWeakDouble tail (same ▸ typed)

/-- Unlike a failure on one chosen proof, this covers all possible positive certificates. -/
theorem unavoidable (h : Typed g c a) (same : c.erase = subject) : GuardedCycle (mixed c) := by
  apply Classical.byContradiction
  intro safe
  obtain ⟨_,_,typed⟩ := weakOfSafe h safe
  exact noWeak (same ▸ typed)

/-- A fresh positive proof may choose any source context, result, intermediate types and casts. -/
def SafeTerm (m : Term) : Prop :=
  ∃ (g : List Src) (c : Client) (a : Src), Typed g c a ∧ c.erase = m ∧ ¬ GuardedCycle (mixed c)

private abbrev doubleBody := Positive.Ty.arr (.var 1) (.arr (.var 1) (.var 0))
private abbrev doubleStream := Positive.Ty.mu doubleBody
private abbrev forward := Positive.Ty.arr doubleStream (.arr Q012.atom doubleStream)
private def markedUse (n : Client) : Client :=
  let u : Slot := ⟨false,doubleBody,by decide⟩
  let k : Client := .lam (.lam (.var 1))
  let p : Client := .lam (.app (.call u (.var 0)) (.var 2))
  .lam (.app (.lam (.app (.lam (.app (.var 1) k)) (.app (.var 0) p))) n)

private theorem markedTyped (v : Positive.valid t = true)
    (hn : Typed [doubleStream,forward,Q012.atom] body t) :
    Typed [] (markedUse (.lam (.lam body))) (.arr Q012.atom (.arr doubleStream t)) := by
  let res := Positive.Ty.arr doubleStream t
  let step := Positive.Ty.arr forward res
  have vr : Positive.valid res = true := by simp [res,Positive.valid,v]; decide
  have vn : Positive.valid step = true := by simp [step,Positive.valid,vr]; decide
  have k : Typed [res,step,Q012.atom] (.lam (.lam (.var 1))) forward :=
    .lam rfl (.lam rfl (.var rfl rfl))
  let sl : Slot := ⟨false,doubleBody,by decide⟩
  have p : Typed [step,Q012.atom] (.lam (.app (.call sl (.var 0)) (.var 2))) forward :=
    .lam rfl (.app (.call sl (.var rfl rfl)) (.var rfl rfl))
  exact .lam rfl (.app (.lam vn (.app (.lam vr (.app (.var rfl vn) k)) (.app (.var rfl vn) p)))
    (.lam rfl (.lam rfl hn)))

private theorem noneAtEmpty : ¬ GuardedCycle [] := by
  rintro ⟨_,_,loop⟩
  cases loop with
  | one hit => exact List.not_mem_nil hit.1
  | cons hit _ => exact List.not_mem_nil hit.1

/-- The stack with period two lets K and peel share one source step using just
    one unfold, for zero or one application of that step. -/
theorem smallControls : SafeTerm (use (Q010.numeral 0)) ∧ SafeTerm (use (Q010.numeral 1)) := by
  constructor
  · exact ⟨_,_,_,markedTyped (t := doubleStream) rfl (.var (i := 0) rfl rfl),rfl,noneAtEmpty⟩
  · exact ⟨_,_,_,markedTyped (t := .arr Q012.atom doubleStream) rfl
      (.app (.var (i := 1) rfl rfl) (.var (i := 0) rfl rfl)),rfl,noneAtEmpty⟩

/-- Exact over every possible positive typing, with an explicit one-unfold
    certificate at zero and one, and an unbounded family beyond the threshold. -/
theorem safeIff (n : Nat) : SafeTerm (use (Q010.numeral n)) ↔ n < 2 := by
  cases n with
  | zero => exact ⟨fun _ => by decide,fun _ => smallControls.1⟩
  | succ n =>
    cases n with
    | zero => exact ⟨fun _ => by decide,fun _ => smallControls.2⟩
    | succ n =>
      constructor
      · rintro ⟨g,c,a,h,same,safe⟩
        exact (safe (unavoidableDouble (Q010.iterTerm (.var 1) (.var 0) n) h same)).elim
      · omega

private def run : Nat → Client
  | 0 => .var 0
  | j+1 => .app (.var 1) (run j)

/-- The earlier doubled-peel control retypes at a different carrier for all
    counts. It passes the new test even when its original certificate failed. -/
theorem peelOnlyFamily (n : Nat) :
    SafeTerm (.app (.app (Q010.numeral n) (.lam (.app (.var 0) (.var 1)))) (.lam (.var 2))) := by
  let R := Q012.stream
  let U := Q012.step
  let E := Positive.Ty.arr U U
  let u : Slot := ⟨false,Q012.body,by decide⟩
  let p : Client := .lam (.call u (.app (.var 0) (.var 1)))
  have src (j) : Typed [U,E,Q012.atom,R] (run j) U := by
    induction j with
    | zero => exact .var rfl rfl
    | succ _ ih => exact .app (.var rfl rfl) ih
  have erase (j) : (run j).erase = Q010.iterTerm (.var 1) (.var 0) j := by
    induction j with
    | zero => rfl
    | succ _ ih => exact congrArg (Term.app (.var 1)) ih
  have slots (j) : (run j).slots = [] := by
    induction j with
    | zero => rfl
    | succ _ ih => exact ih
  have hp : Typed [Q012.atom,R] p E := .lam rfl (.call u (.app (.var rfl rfl) (.var rfl rfl)))
  let c : Client := .app (.app (.lam (.lam (run n))) p) (.lam (.var 2))
  have ht : Typed [Q012.atom,R] c U :=
    .app (.app (.lam rfl (.lam rfl (src n))) hp) (.lam rfl (.var rfl rfl))
  refine ⟨_,c,_,ht,?_,?_⟩
  · exact congrArg (fun z => Term.app (.app (.lam (.lam z)) (.lam (.app (.var 0) (.var 1)))) (.lam (.var 2))) (erase n)
  · have shape : mixed c = [] := by simp [c,mixed,folds,Client.slots,p,u,slots]
    rw [shape]; exact noneAtEmpty

end Problem5.Work.Q089Rechoose
