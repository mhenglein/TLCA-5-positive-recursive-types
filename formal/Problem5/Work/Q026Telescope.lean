import Problem5.Work.Q024OrderedInstances
import Problem5.Work.Q017IdentityTypes
import Problem5.Work.Q014Translation
import Problem5.Work.IdentitySpectrum

namespace Problem5.Work.Q026Telescope

open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q017IdentityTypes
open Problem5.Work.Q024OrderedInstances

/-!
This module isolates the rigid-head branch and the finite telescope-arrow
branch of the matching question.  The remaining full criterion must still
classify terminal flexible and bound heads after the telescope is stripped.
-/

/-- A constructor-only elimination path cannot instantiate a rigid input. -/
theorem rigidElim {d : List Kind} {u v : Ty}
    (h : Elim d u v) (rigid : NoUniversal u) : Conv u v := by
  induction h with
  | base => exact .refl
  | conv _ eq _ ih => exact ih.trans eq
  | inst _ _ ih => exact False.elim (rigid _ _ ih)

/-- At a rigid input, the finite matching certificate has length zero. -/
theorem rigidMatch {d : List Kind} {u a b : Ty}
    (hu : HasKind d u .star) (rigid : NoUniversal u)
    (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasType d [] Term.identity (.arr u (.arr a b)) ↔
      Conv u (.arr a b) := by
  rw [literalArrowElim hu]
  constructor
  · intro h
    exact rigidElim h rigid
  · intro h
    exact .conv .base h (by exact .arr ha hb)

private theorem selectorNeutralKind (_b : Ty) :
    HasKind (.star :: .star :: (.arr .star .star) :: d)
      (.app (.var 2) (.var 1)) .star :=
  .app (.var rfl) (.var rfl)

private theorem selectorNeutralNormal (_b : Ty) :
    Q020Spine.BetaNormal (.app (.var 2) (.var 1)) :=
  .app .var .var (by intro k t h; cases h)

private theorem selectorNeutralRigid (b : Ty) :
    NoUniversal (.app (.var 2) (.var 1)) := by
  intro k t eq
  obtain ⟨_, bad, _⟩ :=
    Q020Spine.normalAllView (selectorNeutralNormal b) eq
  cases bad

/-- The Q014 selector interface has no identity typing at any index. -/
theorem selectorInterfaceRejectsIdentity (b : Ty) :
    ¬HasType d [] Term.identity (Q014Translation.selectorTy b) := by
  intro h
  have opened := IdentitySpectrum.freshUniversal
    (IdentitySpectrum.freshUniversal
      (IdentitySpectrum.freshUniversal h))
  have hu := selectorNeutralKind (d := d) b
  have rigid := selectorNeutralRigid b
  have e := (literalArrowElim hu).mp opened
  have exact := rigidElim e rigid
  obtain ⟨_, _, bad, _⟩ :=
    Q020Spine.normalArrView (selectorNeutralNormal b) exact
  cases bad

/-! Genuine dependent telescopes are formed without shifting their body.
Shifts appear only when a selected outer argument is substituted under the
remaining binders. -/

/-- A telescope of outer universal binders, with no formation-time shifts. -/
def telescope (ks : List Kind) (t : Ty) : Ty := ks.foldr Ty.all t

/-- Iterate constructor substitution lifting under a telescope of binders. -/
def liftN : Nat → (Nat → Ty) → Nat → Ty
  | 0, s, i => s i
  | _n + 1, _s, 0 => .var 0
  | n + 1, s, i + 1 => (liftN n s i).rename Nat.succ

def instantiateSub (arg : Ty) : Nat → Ty
  | 0 => arg
  | i + 1 => .var i

private theorem outerUnshift (t arg : Ty) :
    (t.rename Nat.succ).subst (instantiateSub arg) = t := by
  simp [instantiateSub, tySR, tyIdentity]

private def renameN : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => (renameN n t).rename Nat.succ

private theorem liftN_prefix {n : Nat} {s : Nat → Ty} {i : Nat}
    (hi : i < n) : liftN n s i = .var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hi' : i < n := by omega
          simp [liftN, ih hi', Ty.rename]

private theorem liftN_boundary (n : Nat) (x : Ty) :
    liftN n (instantiateSub x) n = renameN n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [liftN, renameN, ih]

private theorem liftN_suffix (n : Nat) (s : Nat → Ty) (j : Nat) :
    liftN n s (n + j + 1) = renameN n (s (j + 1)) := by
  induction n generalizing j with
  | zero => simp [liftN, renameN]
  | succ n ih =>
      simpa [liftN, renameN, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        congrArg (Ty.rename Nat.succ) (ih (j := j))

private theorem renameN_var (n j : Nat) :
    renameN n (.var j) = .var (j + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [renameN, ih, Ty.rename]
      congr 1

/-! The recursive presentation above is extensionally the `n`-fold
`Omega.liftSub` iteration used by the substitution laws. -/
private theorem liftN_shift (n : Nat) (s : Nat → Ty) :
    liftN n (liftSub s) = liftN (n + 1) s := by
  funext i
  induction n generalizing i with
  | zero =>
      cases i <;> rfl
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => simp only [liftN, ih]

/-- Substitute while leaving `ks` residual binders open. -/
def substUnder (ks : List Kind) (s : Nat → Ty) (t : Ty) : Ty :=
  t.subst (liftN ks.length s)

/-- The shared finite matching certificate for a dependent telescope. -/
def Match (d : List Kind) : List Kind → Ty → Ty → Ty → Ty → Prop
  | [], a, b, c, e => Conv a c ∧ Conv b e
  | k :: ks, a, b, c, e =>
      ∃ x, HasKind d x k ∧
        Match d ks
          (substUnder ks (instantiateSub x) a)
          (substUnder ks (instantiateSub x) b) c e

private def bottom : Ty := .all .star (.var 0)

private theorem bottomKind : HasKind d bottom .star := .all (.var rfl)

/-- Closed constructors that return bottom at every kind. -/
private def constantBottom : Kind → Ty
  | .star => bottom
  | .arr k l => .abs k (constantBottom l)

private theorem constantKind (k : Kind) : HasKind d (constantBottom k) k := by
  induction k generalizing d with
  | star => exact bottomKind
  | arr k l _ ih => exact .abs ih

private theorem constantSub (k : Kind) (s : Nat → Ty) :
    (constantBottom k).subst s = constantBottom k := by
  induction k generalizing s with
  | star => rfl
  | arr _ _ _ ih => exact congrArg (Ty.abs _) (ih _)

private theorem constantRename (k : Kind) (r : Nat → Nat) :
    (constantBottom k).rename r = constantBottom k := by
  induction k generalizing r with
  | star => rfl
  | arr _ _ _ ih => exact congrArg (Ty.abs _) (ih _)

private theorem constantRenameN (k : Kind) (n : Nat) :
    renameN n (constantBottom k) = constantBottom k := by
  induction n with
  | zero => rfl
  | succ n ih => simp [renameN, ih, constantRename]

/-- The substitutions produced by instantiating the telescope outer-to-inner. -/
private def telescopeSub : List Kind → Nat → Ty
  | [], i => .var i
  | k :: ks, i =>
      (liftN ks.length (instantiateSub (constantBottom k)) i).subst
        (telescopeSub ks)

/-- Neutral spines whose head is one of the first `n` constructor variables. -/
inductive BoundNeutral (n : Nat) : Ty → Prop where
  | var {i : Nat} : i < n → BoundNeutral n (.var i)
  | app {f a : Ty} : BoundNeutral n f → BoundNeutral n (.app f a)

/-- Neutral spines whose head is an ambient constructor variable. -/
inductive AmbientNeutral (n : Nat) : Ty → Prop where
  | var {i : Nat} : n ≤ i → AmbientNeutral n (.var i)
  | app {f a : Ty} : AmbientNeutral n f → AmbientNeutral n (.app f a)

private theorem telescopeBodyKind {d : List Kind} (ks : List Kind) (t : Ty)
    (h : HasKind d (telescope ks t) .star) :
    HasKind (ks.reverse ++ d) t .star := by
  induction ks generalizing d t with
  | nil => simpa [telescope] using h
  | cons k ks ih =>
      cases h with
      | all hb =>
          simpa [telescope, List.reverse_cons, List.append_assoc] using
            ih (d := k :: d) (t := t) hb

private theorem telescopeSubBound {d : List Kind} (ks : List Kind) :
    ∀ {i : Nat} {j : Kind}, i < ks.length →
      (ks.reverse ++ d)[i]? = some j →
      Conv (telescopeSub ks i) (constantBottom j) := by
  induction ks generalizing d with
  | nil =>
      intro i j hi
      simp at hi
  | cons k ks ih =>
      intro i j hi loc
      simp only [List.length_cons] at hi
      have hle : i ≤ ks.length := by omega
      rcases Nat.lt_or_eq_of_le hle with ilt | rfl
      · have mapEq : telescopeSub (k :: ks) i = telescopeSub ks i := by
          cases ks with
          | nil => simp at ilt
          | cons k' ks =>
              have ilt' : i < ks.length + 1 := by simpa using ilt
              simp [telescopeSub, Ty.subst, liftN_prefix ilt']
        have loc' : (ks.reverse ++ (k :: d))[i]? = some j := by
          simpa [List.reverse_cons, List.append_assoc] using loc
        have ih' := ih (d := k :: d) ilt loc'
        rw [mapEq]
        exact ih'
      · have locK : k = j := by
          simpa [List.reverse_cons, List.append_assoc] using loc
        cases locK
        unfold telescopeSub
        rw [liftN_boundary, constantRenameN, constantSub]
        exact .refl

private theorem telescopeSubAmbient (ks : List Kind) (j : Nat) :
    telescopeSub ks (ks.length + j) = .var j := by
  induction ks with
  | nil => simp [telescopeSub]
  | cons k ks ih =>
      simp only [List.length_cons, telescopeSub]
      have indexEq : ks.length + 1 + j = ks.length + j + 1 := by omega
      rw [indexEq, liftN_suffix]
      simp only [instantiateSub, renameN_var, Ty.subst]
      rw [Nat.add_comm j ks.length]
      exact ih

private theorem ambientSpecializationNeutral (ks : List Kind) {t : Ty}
    (h : AmbientNeutral ks.length t) :
    AmbientNeutral 0 (t.subst (telescopeSub ks)) := by
  induction h with
  | var hge =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      change AmbientNeutral 0 (telescopeSub ks (ks.length + j))
      rw [telescopeSubAmbient]
      exact .var (Nat.zero_le _)
  | app h ih => exact .app ih

private theorem parAmbientNeutral {t u : Ty} (h : AmbientNeutral 0 t)
    (p : Par t u) : AmbientNeutral 0 u := by
  induction h generalizing u with
  | var =>
      cases p
      exact .var (Nat.zero_le _)
  | app h ih =>
      cases p with
      | app hf _ => exact .app (ih hf)
      | beta => cases h

private theorem starAmbientNeutral {t u : Ty} (p : Star t u)
    (h : AmbientNeutral 0 t) : AmbientNeutral 0 u := by
  induction p with
  | refl => exact h
  | tail _ step ih => exact parAmbientNeutral ih step

private theorem ambientNeutralNoUniversal {t : Ty} :
    AmbientNeutral 0 t → NoUniversal t := by
  intro h k b eq
  obtain ⟨w, left, right⟩ := convJoin eq
  obtain ⟨_, rfl, _⟩ := starAllInv right
  cases starAmbientNeutral left h

/-- Ambient-headed specializations stay neutral, so no leading universal can
be exposed after the telescope is instantiated with the bottom constants. -/
theorem ambientSpecializationRigid (ks : List Kind) {t : Ty}
    (h : AmbientNeutral ks.length t) :
    NoUniversal (t.subst (telescopeSub ks)) :=
  ambientNeutralNoUniversal (ambientSpecializationNeutral ks h)

private theorem boundNeutralBottom {d : List Kind} {p : List Kind}
    {t : Ty} {k : Kind} (h : BoundNeutral p.length t)
    (ht : HasKind (p ++ d) t k) (s : Nat → Ty)
    (hs : ∀ i j, i < p.length → (p ++ d)[i]? = some j →
      Conv (s i) (constantBottom j)) :
    Conv (t.subst s) (constantBottom k) := by
  induction h generalizing k with
  | var hlt =>
      cases ht with
      | var loc => exact hs _ _ hlt loc
  | app h ih =>
      cases ht with
      | app hf ha =>
          apply Conv.trans (Conv.app (ih hf) .refl)
          apply Conv.trans Conv.beta
          rw [instantiate, constantSub]
          exact .refl

theorem prefixSub (ks : List Kind) (t : Ty) (s : Nat → Ty) :
    (telescope ks t).subst s = telescope ks (t.subst (liftN ks.length s)) := by
  induction ks generalizing t s with
  | nil => rfl
  | cons k ks ih =>
      simp only [telescope, List.foldr, Ty.subst, List.length_cons]
      congr 1
      rw [← liftN_shift]
      change Ty.subst (liftSub s) (telescope ks t) =
        telescope ks (t.subst (liftN ks.length (liftSub s)))
      rw [ih (t := t) (s := liftSub s)]

private theorem kindInstantiateAny {d : List Kind} {k j : Kind}
    {body arg : Ty} (hb : HasKind (k :: d) body j)
    (ha : HasKind d arg k) :
    HasKind d (instantiate body arg) j := by
  apply Q001Basis.kindSub hb (d' := d) (s := instantiateSub arg)
  intro i l entry
  cases i with
  | zero =>
      have eq : k = l := by simpa using entry
      cases eq
      exact ha
  | succ i => exact .var (by simpa using entry)

private theorem elimAppend {d : List Kind} {u v w : Ty}
    (h₁ : Elim d u v) (h₂ : Elim d v w) : Elim d u w := by
  induction h₂ generalizing u with
  | base => exact h₁
  | conv _ eq hw ih => exact .conv (ih h₁) eq hw
  | inst _ ha ih => exact .inst (ih h₁) ha

/-! A first-instantiation view.  It separates conversion-only paths from the
first genuine instantiation while retaining the kind of a conversion endpoint.
-/
private theorem exposeInst {d : List Kind} {u v : Ty}
    (hu : HasKind d u .star) : Elim d u v →
    (Conv u v ∧ HasKind d v .star) ∨
      ∃ k body arg,
        Conv u (.all k body) ∧ HasKind d (.all k body) .star ∧
          HasKind d arg k ∧
          Elim d (instantiate body arg) v
  | .base => .inl ⟨.refl, hu⟩
  | .conv h eq hw =>
      match exposeInst hu h with
      | .inl ⟨hconv, _hkind⟩ => .inl ⟨hconv.trans eq, hw⟩
      | .inr ⟨k, body, arg, hstart, hbody, harg, rest⟩ =>
          .inr ⟨k, body, arg, hstart, hbody, harg,
            elimAppend rest (.conv .base eq hw)⟩
  | .inst h harg =>
      match exposeInst hu h with
      | .inl ⟨hconv, hkind⟩ => .inr ⟨_, _, _, hconv, hkind, harg, .base⟩
      | .inr ⟨k, body, arg, hstart, hbody, harg₀, rest⟩ =>
          .inr ⟨k, body, arg, hstart, hbody, harg₀,
            elimAppend rest (.inst .base harg)⟩

private theorem prefixSpecializeKind {d : List Kind} {k : Kind}
    (ks : List Kind) (t x : Ty)
    (ht : HasKind (k :: d) (telescope ks t) .star)
    (hx : HasKind d x k) :
    HasKind d (telescope ks (t.subst (liftN ks.length (instantiateSub x)))) .star := by
  have h := Q001Basis.kindSub ht (d' := d) (s := instantiateSub x) (by
    intro i j entry
    cases i with
    | zero =>
        have eq : k = j := by simpa using entry
        cases eq
        exact hx
    | succ i => exact .var (by simpa using entry))
  rw [prefixSub] at h
  exact h

private theorem telescopeInst {d : List Kind} (ks : List Kind) (t : Ty)
    (ht : HasKind d (telescope ks t) .star) :
    Elim d (telescope ks t) (t.subst (telescopeSub ks)) := by
  induction ks generalizing d t with
  | nil =>
      simpa [telescope, telescopeSub, tyIdentity] using
        (Elim.base (d := d) (u := t))
  | cons k ks ih =>
      have inner : HasKind (k :: d) (telescope ks t) .star := by
        cases ht with
        | all hb => exact hb
      let x := constantBottom k
      let r := liftN ks.length (instantiateSub x)
      have specialized : HasKind d (telescope ks (t.subst r)) .star := by
        simpa [r, x] using prefixSpecializeKind ks t x inner (constantKind k)
      have opened : Elim d (telescope (k :: ks) t)
          (telescope ks (t.subst r)) := by
        have one : Elim d (telescope (k :: ks) t)
            (instantiate (telescope ks t) x) := by
          exact .inst .base (constantKind k)
        have eq : instantiate (telescope ks t) x = telescope ks (t.subst r) := by
          change (telescope ks t).subst (instantiateSub x) = _
          rw [prefixSub]
        have eqConv : Conv (instantiate (telescope ks t) x)
            (telescope ks (t.subst r)) := by
          rw [eq]
          exact .refl
        exact .conv one eqConv specialized
      have rest := ih (d := d) (t := t.subst r) specialized
      have joined := elimAppend opened rest
      simpa [telescopeSub, r, x, tySS] using joined

/-- A neutral spine headed by one of the telescope binders can be collapsed
to the closed bottom constructor, then specialized to any proper ambient
result. -/
theorem boundHeadArrow {d : List Kind} (ks : List Kind) (t v : Ty)
    (ht : HasKind d (telescope ks t) .star)
    (hhead : BoundNeutral ks.length t)
    (hv : HasKind d v .star) :
    HasType d [] Term.identity (.arr (telescope ks t) v) := by
  apply (literalArrowOrdered ht).2
  have bodyKind := telescopeBodyKind ks t ht
  have toBottom : Elim d (telescope ks t) bottom := by
    have hhead' : BoundNeutral ks.reverse.length t := by
      simpa using hhead
    have subBound : ∀ i j, i < ks.reverse.length →
        (ks.reverse ++ d)[i]? = some j →
        Conv (telescopeSub ks i) (constantBottom j) := by
      intro i j hi loc
      apply telescopeSubBound (d := d) ks (i := i) (j := j)
      · simpa using hi
      · exact loc
    have specialized := boundNeutralBottom (p := ks.reverse) hhead' bodyKind
      (telescopeSub ks) subBound
    have opened := telescopeInst ks t ht
    have collapsed : Elim d (t.subst (telescopeSub ks)) bottom := by
      exact .conv .base specialized bottomKind
    exact elimAppend opened collapsed
  have bottomToV : Elim d bottom v := by
    simpa [bottom, instantiate, Ty.subst] using
      (Elim.inst (d := d) (u := bottom) (.base) hv)
  exact .elim (elimAppend toBottom bottomToV)

private theorem noVarArrConv {i : Nat} {a b : Ty} :
    ¬Conv (.var i) (.arr a b) := by
  intro h
  obtain ⟨_, _, bad, _⟩ := Q020Spine.normalArrView Q020Spine.BetaNormal.var h
  cases bad

private theorem noVarElimArr {d : List Kind} {i : Nat} {a b : Ty} :
    ¬Elim d (.var i) (.arr a b) := by
  intro h
  exact noVarArrConv (rigidElim h (neutralNoUniversal (.var i)))

/-! The index test is substantive: an ambient head is not collapsed by the
constant-bottom substitution used by `boundHeadArrow`. -/
theorem ambientHeadRejectsDistinct :
    ¬HasType [.star] [] Term.identity
      (.arr (telescope [.star] (.var 1))
        (.arr Q019FixedType.P (.arr Q019FixedType.P Q019FixedType.P))) := by
  intro h
  have hs : HasKind [.star]
      (telescope [.star] (.var 1)) .star := by
    exact .all (.var (by simp))
  have path := (literalArrowElim hs).mp h
  have view := exposeInst hs path
  cases view with
  | inl hconv => exact allNotArr hconv.1
  | inr hview =>
      obtain ⟨k, body, arg, hstart, hbody, harg, rest⟩ := hview
      have bodyConv : Conv (.var 1) body := (allBinderKind hstart).2
      have transported := Q001Basis.convSub bodyConv (instantiateSub arg)
      change Conv (.var 0) (instantiate body arg) at transported
      have bodyKind : HasKind (k :: [.star]) body .star := by
        cases hbody with
        | all hb => exact hb
      have instKind := kindInstantiateAny bodyKind harg
      have fromAmbient :
          Elim [.star] (.var 0)
            (.arr Q019FixedType.P (.arr Q019FixedType.P Q019FixedType.P)) :=
        elimAppend (.conv .base transported instKind) rest
      exact noVarElimArr fromAmbient

/-- An open higher-kinded example: the bound function head is collapsed even
when the ambient context supplies a separate function used as the result. -/
theorem boundHeadHigherKindOpen :
    HasType [.arr .star .star] [] Term.identity
      (.arr
        (telescope [.arr .star .star, .star]
          (.app (.var 1) (.var 0)))
        (.app (.var 0) Q019FixedType.P)) := by
  have hs : HasKind [.arr .star .star]
      (telescope [.arr .star .star, .star]
        (.app (.var 1) (.var 0))) .star := by
    exact .all (.all (.app (.var rfl) (.var rfl)))
  have hp : HasKind [.arr .star .star] Q019FixedType.P .star := by
    exact .all (.arr (.var rfl) (.var rfl))
  have hv : HasKind [.arr .star .star]
      (.app (.var 0) Q019FixedType.P) .star :=
    .app (.var rfl) hp
  exact boundHeadArrow [.arr .star .star, .star]
    (.app (.var 1) (.var 0)) (.app (.var 0) Q019FixedType.P)
    hs (.app (.var (by decide))) hv

private theorem matchConvLeft {d : List Kind} {ks : List Kind}
    {a b a' b' c e : Ty} (ha : Conv a a') (hb : Conv b b') :
    Match d ks a' b' c e → Match d ks a b c e := by
  induction ks generalizing a b a' b' with
  | nil =>
      intro h
      exact ⟨ha.trans h.1, hb.trans h.2⟩
  | cons k ks ih =>
      intro h
      rcases h with ⟨x, hx, rest⟩
      refine ⟨x, hx, ih ?_ ?_ rest⟩
      · exact Q001Basis.convSub ha (liftN ks.length (instantiateSub x))
      · exact Q001Basis.convSub hb (liftN ks.length (instantiateSub x))

private theorem elimToMatch {d : List Kind} {ks : List Kind}
    {a b c e : Ty}
    (h : Elim d (telescope ks (.arr a b)) (.arr c e))
    (hs : HasKind d (telescope ks (.arr a b)) .star) :
    Match d ks a b c e := by
  induction ks generalizing a b with
  | nil =>
      exact arrInjective (rigidElim h (arrowNoUniversal a b))
  | cons k ks ih =>
      have view := exposeInst hs h
      cases view with
      | inl hconv =>
          have first := hconv.1
          change Conv (.all k (telescope ks (.arr a b))) (.arr c e) at first
          exact False.elim (allNotArr first)
      | inr hview =>
          obtain ⟨k', body', x, hstart, hbody, hx, rest⟩ := hview
          have binders := allBinderKind hstart
          have same : k = k' := binders.1
          cases same
          have bodyConv : Conv (telescope ks (.arr a b)) body' := binders.2
          let a' := substUnder ks (instantiateSub x) a
          let b' := substUnder ks (instantiateSub x) b
          have startRest : Conv (telescope ks (.arr a' b'))
              (instantiate body' x) := by
            have transported := Q001Basis.convSub bodyConv (instantiateSub x)
            rw [prefixSub] at transported
            change Conv (telescope ks (.arr a' b')) (instantiate body' x) at transported
            exact transported
          have bodyKind : HasKind (k :: d) body' .star := by
            cases hbody with
            | all hb => exact hb
          have instKind : HasKind d (instantiate body' x) .star :=
            kindInstantiateAny bodyKind hx
          have residual : Elim d (telescope ks (.arr a' b')) (.arr c e) := by
            exact elimAppend (.conv .base startRest instKind) rest
          have innerKind : HasKind (k :: d) (telescope ks (.arr a b)) .star := by
            cases hs with
            | all hb => exact hb
          have residualKind : HasKind d (telescope ks (.arr a' b')) .star := by
            simpa [a', b', substUnder, Ty.subst] using
              prefixSpecializeKind ks (.arr a b) x innerKind hx
          exact ⟨x, hx, ih residual residualKind⟩

private theorem matchToElim {d : List Kind} {ks : List Kind}
    {a b c e : Ty}
    (hs : HasKind d (telescope ks (.arr a b)) .star)
    (hc : HasKind d c .star) (he : HasKind d e .star) :
    Match d ks a b c e → Elim d (telescope ks (.arr a b)) (.arr c e) := by
  induction ks generalizing a b with
  | nil =>
      intro h
      exact .conv .base (.arr h.1 h.2) (.arr hc he)
  | cons k ks ih =>
      intro h
      rcases h with ⟨x, hx, rest⟩
      let a' := substUnder ks (instantiateSub x) a
      let b' := substUnder ks (instantiateSub x) b
      have innerKind : HasKind (k :: d) (telescope ks (.arr a b)) .star := by
        cases hs with
        | all hb => exact hb
      have residualKind : HasKind d (telescope ks (.arr a' b')) .star := by
        simpa [a', b', substUnder, Ty.subst] using
          prefixSpecializeKind ks (.arr a b) x innerKind hx
      have residual := ih residualKind rest
      have openEq : Conv (instantiate (telescope ks (.arr a b)) x)
          (telescope ks (.arr a' b')) := by
        have eq : instantiate (telescope ks (.arr a b)) x =
            telescope ks (.arr a' b') := by
          change (telescope ks (.arr a b)).subst (instantiateSub x) = _
          rw [prefixSub]
          rfl
        rw [eq]
        exact .refl
      exact elimAppend (.conv (.inst .base hx) openEq residualKind) residual

/-- Arbitrarily many genuine dependent binders reduce to one shared tuple of
kinded endpoint choices and final conversion. -/
theorem manyArrow (d : List Kind) (ks : List Kind) (a b c e : Ty)
    (hs : HasKind d (telescope ks (.arr a b)) .star)
    (hc : HasKind d c .star) (he : HasKind d e .star) :
    HasType d [] Term.identity
        (.arr (telescope ks (.arr a b)) (.arr c e)) ↔
      Match d ks a b c e := by
  rw [literalArrowElim hs]
  constructor
  · intro h
    exact elimToMatch h hs
  · intro h
    exact matchToElim hs hc he h

/-- The genuinely dependent two-binder telescope can choose distinct endpoint
types, unlike the shared-endpoint control below. -/
theorem dependentTwoBinderArrow {d : List Kind} {a b : Ty}
    (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasType d [] Term.identity
      (.arr (telescope [.star, .star] (.arr (.var 1) (.var 0))) (.arr a b)) := by
  have hs : HasKind d (telescope [.star, .star] (.arr (.var 1) (.var 0))) .star := by
    exact .all (.all (.arr (.var rfl) (.var rfl)))
  apply (manyArrow d [.star, .star] (.var 1) (.var 0) a b hs ha hb).2
  refine ⟨a, ha, ⟨b, hb, ?_⟩⟩
  constructor
  · change Conv ((a.rename Nat.succ).subst (instantiateSub b)) a
    rw [outerUnshift]
    exact .refl
  · change Conv b b
    exact .refl

private theorem noAllArrConv :
    ¬Conv Q019FixedType.P (.arr Q019FixedType.P Q019FixedType.P) := by
  exact allNotArr

/-- The same dependent two-binder source cannot produce distinct endpoints
when both endpoints are the same bound variable. -/
theorem sharedTwoBinderRejectsDistinct :
    ¬HasType [] [] Term.identity
      (.arr (telescope [.star, .star] (.arr (.var 1) (.var 1)))
        (.arr Q019FixedType.P (.arr Q019FixedType.P Q019FixedType.P))) := by
  intro h
  have hs : HasKind [] (telescope [.star, .star] (.arr (.var 1) (.var 1))) .star := by
    exact .all (.all (.arr (.var rfl) (.var rfl)))
  have hm := (manyArrow [] [.star, .star] (.var 1) (.var 1)
    Q019FixedType.P (.arr Q019FixedType.P Q019FixedType.P) hs
    (.all (.arr (.var rfl) (.var rfl)))
    (.arr (.all (.arr (.var rfl) (.var rfl)))
      (.all (.arr (.var rfl) (.var rfl))))).1 h
  rcases hm with ⟨x, hx, ⟨y, hy, final⟩⟩
  have common :
      (Ty.subst (instantiateSub y) (liftSub (instantiateSub x) 1)) = x := by
    change (x.rename Nat.succ).subst (instantiateSub y) = x
    exact outerUnshift x y
  have final' := final
  change
    Conv (Ty.subst (instantiateSub y) (liftSub (instantiateSub x) 1))
        Q019FixedType.P ∧
      Conv (Ty.subst (instantiateSub y) (liftSub (instantiateSub x) 1))
        (.arr Q019FixedType.P Q019FixedType.P) at final'
  rw [common] at final'
  exact noAllArrConv ((Conv.sym final'.1).trans final'.2)

end Problem5.Work.Q026Telescope
