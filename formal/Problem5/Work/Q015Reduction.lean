import Problem5.Work.Q001Basis
import Problem5.Work.Q012

namespace Problem5.Work.Q015Reduction

open Problem5
open Problem5.Omega
open Problem5.Work.Q013
open Problem5.Work.Q006Confluence

def Good (d : List Kind) (g : List Ty) : Prop :=
  ∀ (i : Nat) (a : Ty), g[i]? = some a → HasKind d a .star

private theorem goodConsFull (ka : HasKind d a .star) (good : Good d g) :
    Good d (a :: g) := by
  intro i b entry
  cases i with
  | zero =>
    have eq : a = b := by simpa using entry
    cases eq
    exact ka
  | succ n => exact good n b (by simpa using entry)

/-! Full Curry-style Fω subject reduction. The proof first transports typing
through constructor substitution and term substitution, then inverts a
lambda typing derivation with a two-shape view. -/

private theorem typeRenameFull (h : HasType d g m a) (r : Nat → Nat)
    (g' : List Ty)
    (keep : ∀ i b, g[i]? = some b → g'[r i]? = some b) :
    HasType d g' (renameTerm r m) a := by
  induction h generalizing r g' with
  | var atI ka => exact .var (keep _ _ atI) ka
  | lam ka body ih =>
    apply HasType.lam ka
    apply ih (upRen r) _
    intro i b entry
    cases i with
    | zero => exact entry
    | succ n => exact keep n b entry
  | app hf hu ihf ihu => exact .app (ihf r g' keep) (ihu r g' keep)
  | @gen k d m b g ht ih =>
    apply HasType.gen
    apply ih
    intro i j entry
    simp only [List.getElem?_map] at entry
    cases hgi : g[i]? with
    | none => simp [hgi] at entry
    | some x =>
      have eq : Ty.rename Nat.succ x = j := by simpa [hgi] using entry
      subst j
      have kept := keep i x hgi
      simpa only [List.getElem?_map, Option.map] using
        congrArg (Option.map (Ty.rename Nat.succ)) kept
  | inst ht ka ih => exact .inst (ih r g' keep) ka
  | conv ht eq hk ih => exact .conv (ih r g' keep) eq hk

private theorem tyShiftFull (t : Ty) (r : Nat → Nat) :
    t.subst (fun i => .var (r i)) = t.rename r := by
  induction t generalizing r with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Ty.subst, Ty.rename, l, u]
  | all k b ih | abs k b ih =>
    simp only [Ty.subst, Ty.rename]
    have e : liftSub (fun i => .var (r i)) =
        (fun i => .var (upRen r i)) := by
      funext i
      cases i <;> rfl
    rw [e, ih]

private theorem mapShiftFull (g : List Ty) :
    g.map (Ty.subst (fun i => .var (Nat.succ i))) =
      g.map (Ty.rename Nat.succ) := by
  induction g with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map]
    rw [tyShiftFull x Nat.succ, ih]

private theorem typeLiftFull (h : HasType d g m a) (k : Kind) :
    HasType (k :: d) (g.map (Ty.rename Nat.succ)) m (a.rename Nat.succ) := by
  have shifted := Q001Basis.typeSub h
    (d' := k :: d) (s := fun i => .var (Nat.succ i))
    (fun i j entry => .var (by simpa using entry))
  rw [mapShiftFull g, tyShiftFull a Nat.succ] at shifted
  exact shifted

private def TypedTermSub (d : List Kind) (old new : List Ty) (s : Nat → Term) : Prop :=
  ∀ i a, old[i]? = some a → HasType d new (s i) a

private theorem termSubLift (a : Ty) (ka : HasKind d a .star)
    (hs : TypedTermSub d old new s) :
    TypedTermSub d (a :: old) (a :: new)
      (fun | 0 => .var 0 | i+1 => renameTerm Nat.succ (s i)) := by
  intro i b entry
  cases i with
  | zero =>
    have eq : a = b := by simpa using entry
    cases eq
    exact .var rfl ka
  | succ n =>
    apply typeRenameFull (hs n b (by simpa using entry)) Nat.succ (a :: new)
    intro j c found
    simpa using found

private theorem termSubFull (h : HasType d old m a)
    (hs : TypedTermSub d old new s) :
    HasType d new (substTerm s m) a := by
  induction h generalizing new s with
  | var atI ka => exact hs _ _ atI
  | lam ka body ih =>
    apply HasType.lam ka
    apply ih
    exact termSubLift _ ka hs
  | app hf hu ihf ihu => exact .app (ihf hs) (ihu hs)
  | @gen k d m b old ht ih =>
    apply HasType.gen
    apply ih
    intro i c entry
    simp only [List.getElem?_map] at entry
    cases hgi : old[i]? with
    | none => simp [hgi] at entry
    | some x =>
      have eq : Ty.rename Nat.succ x = c := by simpa [hgi] using entry
      subst c
      exact typeLiftFull (hs i x hgi) k
  | inst ht ka ih => exact .inst (ih hs) ka
  | conv ht eq hk ih => exact .conv (ih hs) eq hk

private theorem betaSubTyping (harg : HasType d g arg a) (good : Good d g) :
    TypedTermSub d (a :: g) g (fun | 0 => arg | i+1 => .var i) := by
  intro i c entry
  cases i with
  | zero =>
    have eq : a = c := by simpa using entry
    cases eq
    exact harg
  | succ n =>
    exact .var (by simpa using entry) (good n c (by simpa using entry))

theorem fullBetaRoot
    (hbody : HasType d (a :: g) body b)
    (harg : HasType d g arg a) (good : Good d g) :
    HasType d g (substTerm (fun | 0 => arg | i+1 => .var i) body) b :=
  termSubFull hbody (betaSubTyping harg good)

/-! `LambdaView` records the only two shapes that a typing derivation of a
lambda can expose after constructor generalization and instantiation have
been peeled. The arrow branch is exactly what beta needs; the all branch is
what lets the induction continue through `inst`. -/

inductive LambdaView : List Kind → List Ty → Term → Ty → Prop where
  | arrow : HasKind d a .star → HasType d (a :: g) m b →
      LambdaView d g m (.arr a b)
  | all : LambdaView (k :: d) (g.map (Ty.rename Nat.succ)) m b →
      LambdaView d g m (.all k b)

private theorem tyRenameInstFull (t arg : Ty) :
    (t.rename Nat.succ).subst (fun | 0 => arg | i+1 => .var i) = t := by
  calc
    (t.rename Nat.succ).subst (fun | 0 => arg | i+1 => .var i) =
        t.subst (fun i => (fun | 0 => arg | i+1 => .var i) (Nat.succ i)) :=
      tySR t Nat.succ (fun | 0 => arg | i+1 => .var i)
    _ = t.subst Ty.var := by
      congr 1
    _ = t := tyIdentity t

private theorem mapRenameInstFull (g : List Ty) (arg : Ty) :
    (g.map (Ty.rename Nat.succ)).map
        (fun t => t.subst (fun | 0 => arg | i+1 => .var i)) = g := by
  induction g with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map]
    rw [tyRenameInstFull, ih]

private theorem viewSubFull (h : LambdaView d g m a)
    (keep : ∀ i k, d[i]? = some k → HasKind d' (s i) k) :
    LambdaView d' (g.map (Ty.subst s)) m (a.subst s) := by
  induction h generalizing d' s with
  | arrow ka ht =>
    exact .arrow (Q001Basis.kindSub ka keep) (Q001Basis.typeSub ht keep)
  | @all k d m b g h ih =>
    apply LambdaView.all
    have inner := ih (d' := k :: d') (s := liftSub s) (keep := by
      intro i j entry
      cases i with
      | zero => exact .var entry
      | succ i => exact Q001Basis.kindRen (keep i j entry) (fun _ _ eq => eq))
    have mapped :
        (g.map (Ty.rename Nat.succ)).map (Ty.subst (liftSub s)) =
          (g.map (Ty.subst s)).map (Ty.rename Nat.succ) := by
      simp only [List.map_map]
      congr 1
      funext t
      simp [tySR, tyRS, liftSub]
    rw [mapped] at inner
    exact inner

private theorem lambdaViewAux
    (h : HasType d g m t) (hm : m = .lam body) :
    ∃ v, Conv t v ∧ LambdaView d g body v := by
  induction h generalizing body with
  | var atI ka => cases hm
  | lam ka hbody =>
    cases hm
    exact ⟨_, .refl, .arrow ka hbody⟩
  | app hf hu => cases hm
  | @gen k d m b g ht ih =>
    obtain ⟨v, hv, view⟩ := ih hm
    exact ⟨.all k v, .all hv, .all view⟩
  | inst ht ka ih =>
    rename_i d0 g0 m0 k0 b0 arg
    obtain ⟨v, hv, view⟩ := ih hm
    cases view with
    | arrow ka' hbody => exact False.elim (allNotArr hv)
    | all inner =>
      have eqk := allBinderKind hv
      cases eqk.1
      have hb := allInjective hv
      let s : Nat → Ty := fun | 0 => arg | i+1 => .var i
      have view' := viewSubFull inner (d' := d0) (s := s) (fun i j entry => by
        cases i with
        | zero =>
          have eq : k0 = j := by simpa using entry
          cases eq
          exact ka
        | succ i => exact .var (by simpa using entry))
      have mapEq :
          (g0.map (Ty.rename Nat.succ)).map (Ty.subst s) = g0 := by
        simpa [s] using mapRenameInstFull g0 arg
      rw [mapEq] at view'
      exact ⟨_, Q001Basis.convSub hb s, by
        change LambdaView d0 g0 body _ at view'
        exact view'⟩
  | conv ht eq hk ih =>
    obtain ⟨v, hv, view⟩ := ih hm
    exact ⟨v, .trans (.sym eq) hv, view⟩

theorem lambdaView
    (h : HasType d g (.lam body) t) :
    ∃ v, Conv t v ∧ LambdaView d g body v :=
  lambdaViewAux h rfl

private theorem genGoodFull (good : Good d g) (k : Kind) :
    Good (k :: d) (g.map (Ty.rename Nat.succ)) := by
  intro i a entry
  simp only [List.getElem?_map] at entry
  cases hgi : g[i]? with
  | none => simp [hgi] at entry
  | some b =>
    have eq : Ty.rename Nat.succ b = a := by simpa [hgi] using entry
    cases eq
    exact Q001Basis.kindRen (good i b hgi) (fun _ _ h => h)

theorem subjectReduction
    (ht : HasType d g m a) (good : Good d g)
    (hred : Beta m n) : HasType d g n a := by
  induction ht generalizing n with
  | var atI ka => cases hred
  | lam ka body ih =>
    cases hred with
    | lam step => exact .lam ka (ih (goodConsFull ka good) step)
  | app hf hu ihf ihu =>
    cases hred with
    | root =>
      obtain ⟨v, hv, view⟩ := lambdaView hf
      cases view with
      | all inner => exact False.elim (arrNotAll hv)
      | arrow ka' hbody =>
        obtain ⟨hdom, hcod⟩ := arrInjective hv
        have harg' := HasType.conv hu hdom ka'
        have reduced := fullBetaRoot hbody harg' good
        exact .conv reduced (.sym hcod) (by
          cases Q012.resultKind hf with
          | arr _ hb => exact hb)
    | left step => exact .app (ihf good step) hu
    | right step => exact .app hf (ihu good step)
  | @gen k d m b g ht ih =>
    exact .gen (ih (genGoodFull good k) hred)
  | inst ht ka ih => exact .inst (ih good hred) ka
  | conv ht eq hk ih => exact .conv (ih good hred) eq hk

private theorem goodFromMembership
    (ok : ∀ t ∈ g, HasKind d t .star) : Good d g := by
  intro i a entry
  induction g generalizing i with
  | nil => simp at entry
  | cons b g ih =>
    cases i with
    | zero =>
      have eq : b = a := by simpa using entry
      cases eq
      exact ok a (by simp)
    | succ i =>
      apply ih
      · intro t ht
        exact ok t (by simp [ht])
      · simpa using entry

theorem typableSubjectReduction {m n : Term} (hred : Beta m n)
    (ht : Omega.Typable m) : Omega.Typable n := by
  obtain ⟨d, g, a, ok, typed⟩ := ht
  exact ⟨d, g, a, ok, subjectReduction typed (goodFromMembership ok) hred⟩

theorem q001BasisSeparation : Target.Separation ↔
    ∃ t a, Q001Basis.SK [] t a ∧ ¬ Omega.Typable t.term :=
  Q001Basis.basisSeparation typableSubjectReduction

theorem q001ClosedDomainCriterion : Target.Separation ↔
    ∃ f u b c, Q001Basis.SK [] f (.arr b c) ∧
      Q001Basis.SK [] u b ∧ Omega.Typable f.term ∧ Omega.Typable u.term ∧
      ¬ ∃ a z, Omega.HasType [] [] f.term (.arr a z) ∧
        Omega.HasType [] [] u.term a :=
  Q001Basis.closedDomainCriterion typableSubjectReduction

end Problem5.Work.Q015Reduction
