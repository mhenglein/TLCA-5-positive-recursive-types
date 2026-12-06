import Problem5.Work.Q053IndexedClients
import Problem5.Work.Q063IteratedSupplier
import Problem5.Work.Q090IteratedMethod

namespace Problem5.Work.Q102PureIterator

open Omega
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)
open Q053IndexedClients (sourceType indexKind realizes)
open Q090NumeralTrees (iterTy)

/-- Constructor indices built from the three forms of pure lambda syntax. -/
inductive Pure : Ty → Prop where
  | var : Pure (.var n)
  | abs : Pure t → Pure (.abs k t)
  | app : Pure f → Pure a → Pure (.app f a)

private theorem Pure.rename (h : Pure t) (r : Nat → Nat) : Pure (t.rename r) := by
  induction h generalizing r with
  | var => exact .var
  | abs _ ih => exact .abs (ih _)
  | app _ _ f u => exact .app (f _) (u _)

private def Fits (d : List Kind) (g : List SimpleTy) (e : List Ty) : Prop :=
  ∀ (i : Nat) a, g[i]? = some a → ∃ j, Pure j ∧ HasKind d j (indexKind a) ∧ e[i]? = some (realizes a j)

private theorem extend (ok : Fits d g e) (a : SimpleTy) :
    Fits (indexKind a :: d) (a :: g)
      (realizes a (.var 0) :: e.map (Ty.rename Nat.succ)) := by
  intro i b loc
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at loc
    subst b
    exact ⟨_, .var, .var rfl, rfl⟩
  | succ i =>
    obtain ⟨j,p,k,found⟩ := ok i b loc
    exact ⟨_,p.rename Nat.succ,Q001Basis.kindRen (r := Nat.succ) k (fun _ _ h => h),
      by simp [found,realizes,Q012.atIndex,Ty.rename,Q012.familyRen]⟩

private theorem indexed (h : SimplyTyped g m a) (ok : Fits d g e) :
    ∃ j, Pure j ∧ HasKind d j (indexKind a) ∧ HasType d e m (realizes a j) := by
  induction h generalizing d e with
  | var loc =>
    obtain ⟨j,p,k,found⟩ := ok _ _ loc
    exact ⟨j,p,k,.var found (.app (Q012.familyKind _) k)⟩
  | lam _ ih =>
    obtain ⟨j,p,k,body⟩ := ih (extend ok _)
    exact ⟨_,.abs p,.abs k,Q012.closeArrow k body⟩
  | app _ _ ihf ihu =>
    obtain ⟨f,pf,kf,hf⟩ := ihf ok
    obtain ⟨u,pu,ku,hu⟩ := ihu ok
    exact ⟨_,.app pf pu,.app kf ku,.app (Q012.indexedArrowAt hf kf ku) hu⟩

/-- The indexed translation of a closed simply typed term can use a pure constructor. -/
theorem pureIndex (h : SimplyTyped [] m a) :
    ∃ j, Pure j ∧ HasKind [] j (indexKind a) ∧ HasType [] [] m (realizes a j) :=
  indexed h (fun _ _ loc => by simp at loc)

private def Action (f x : Ty) : Kind → Ty → Prop
  | .star, t => ∃ n, Conv t (iterTy f x n)
  | .arr a b, t => ∀ u, Action f x a u → Action f x b (.app t u)

private theorem actionConv (k : Kind) (h : Action f x k t) (eq : Conv t v) :
    Action f x k v := by
  induction k generalizing t v with
  | star =>
    obtain ⟨n,cn⟩ := h
    exact ⟨n,eq.sym.trans cn⟩
  | arr a b _ ih =>
    intro u hu
    exact ih (h u hu) (.app eq .refl)

private theorem actionSub (k : HasKind d t a) (pure : Pure t)
    (ok : ∀ i b, d[i]? = some b → Action f x b (s i)) : Action f x a (t.subst s) := by
  induction k generalizing s with
  | var loc => exact ok _ _ loc
  | all | arr => cases pure
  | app _ _ ihf ihu =>
    cases pure with
    | app pf pu => exact ihf pf ok _ (ihu pu ok)
  | @abs j d b l kb ih =>
    cases pure with
    | abs p =>
      intro u hu
      let next : Nat → Ty := fun | 0 => u | i+1 => s i
      have body := ih p (s := next) (by
        intro i z entry
        cases i with
        | zero => simp at entry; subst z; exact hu
        | succ i => exact ok i z entry)
      apply actionConv _ body
      apply Conv.sym
      apply Conv.trans (Conv.beta (k := j) (b := b.subst (liftSub s)) (a := u))
      have eq : instantiate (b.subst (liftSub s)) u = b.subst next := by
        unfold instantiate
        rw [Q006Confluence.tySS]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i => simp [next,liftSub,Q006Confluence.tySR,Q006Confluence.tyIdentity]
      rw [eq]
      exact .refl

/-- After applying a closed pure Church index to a step and seed, its only
    possible action is finite iteration. No constructor eta rule is used. -/
theorem numeralAction (pure : Pure h) (hk : HasKind [] h (.arr Q010.unary Q010.unary))
    (f x : Ty) (r : Nat → Nat) :
    ∃ n, Conv (.app (.app (h.rename r) f) x) (iterTy f x n) := by
  have lift := actionSub (f := f) (x := x) hk pure (s := fun i => .var (r i))
    (by intro i b loc; simp at loc)
  rw [Q023Normalization.substVarRename] at lift
  apply lift f _ x
  · exact ⟨0,.refl⟩
  · intro u hu
    obtain ⟨n,c⟩ := hu
    exact ⟨n+1,.app .refl c⟩

open Q014Translation (StreamTy Source streamCode sourcePositive prefixTy prefixKind)
open Q057SimpleStream (element elementProper)
open Q043ConsumerSets (Proper SystemF embed kindOf)
open Q053IndexedClients (endo push supplier kestrelSupplier)

/-- The ordinary type of a Church iterator over one atomic type. -/
def church (i : Nat) : SimpleTy := .arr (endo i) (endo i)

def asStream : SimpleTy → StreamTy
  | .atom _ => .stream
  | .arr a b => .arr (asStream a) (asStream b)

private theorem toSource (h : SimplyTyped g m a) (d : SimpleTy) (tail : List StreamTy := []) :
    Source d (g.map asStream ++ tail) m (asStream a) := by
  induction h with
  | @var g i a loc =>
    have found : (g.map asStream)[i]? = some (asStream a) := by simp [loc]
    exact .var (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose])
  | lam _ ih => exact .lam ih
  | app _ _ hf hu => exact .app hf hu

theorem closedSource (h : SimplyTyped [] m a) (d : SimpleTy) (tail : List StreamTy) :
    Source d tail m (asStream a) := toSource h d tail

private theorem specialize {i : Ty} {n : Nat}
    (c : Conv (.app (.app (i.rename (fun j => j + 2)) (.var 1)) (.var 0))
      (iterTy (.var 1) (.var 0) n)) (f : Ty) :
    Conv (.app (.app (i.rename Nat.succ) f) (.var 0)) (iterTy f (.var 0) n) := by
  let s : Nat → Ty
    | 0 => .var 0
    | 1 => f
    | j+2 => .var (j+1)
  have applied := Q001Basis.convSub c s
  simpa only [Ty.subst, Q006Confluence.tySR, Q023Normalization.substVarRename,
    Q090NumeralTrees.iterTySubst, s] using applied

private theorem pushIter (d : SimpleTy) (n : Nat) (x : Ty) :
    Conv (iterTy ((push (element d)).rename Nat.succ) x n) (prefixTy (element d) n x) := by
  have closed (r : Nat → Nat) : (element d).rename r = element d := by
    rw [← Q023Normalization.substVarRename, Q057SimpleStream.elementSub]
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply (Conv.app .refl ih).trans
    simpa [push, Ty.rename, upRen, closed, instantiate, Ty.subst,
      Q057SimpleStream.elementSub, prefixTy] using
      (Conv.beta (k := .star) (b := .arr (element d) (.var 0))
        (a := prefixTy (element d) n x))

/-- The number of stack layers depends only on the closed ordinary program.
    The same numeral action serves every simple stream element. -/
theorem supplierScheme (ordinary : SimplyTyped [] m (church i)) :
    ∃ n, ∀ d : SimpleTy,
      HasType [] [] (.app m Term.kestrel) (Q063IteratedSupplier.scheme d n) := by
  obtain ⟨tag,pure,hk,typed⟩ := pureIndex ordinary
  obtain ⟨n,count⟩ := numeralAction pure hk (.var 1) (.var 0) (fun j => j+2)
  refine ⟨n,?_⟩
  intro d
  let f := push (element d)
  have kf : HasKind [] f Q010.unary :=
    .abs (.arr (Q001Basis.kindRen (r := Nat.succ) (kindOf (elementProper d)) (fun _ _ h => h)) (.var rfl))
  have dom : Conv (realizes (endo i) f) (supplier (element d)) :=
    (Q012.openArrow _ _ _).trans (.all (.arr .beta (.trans .beta (Q053IndexedClients.freshBeta .star _))))
  have k := (kestrelSupplier (e := []) (d := []) (kindOf (elementProper d))).conv dom.sym
    (.app (Q012.familyKind _) kf)
  have app := HasType.app (Q012.indexedArrowAt typed hk kf) k
  have result : Conv (realizes (endo i) (.app tag f)) (Q063IteratedSupplier.scheme d n) := by
    apply (Q012.openArrow _ _ _).trans
    apply Conv.all
    apply Conv.arr .beta
    exact Conv.trans .beta ((specialize count (f.rename Nat.succ)).trans (pushIter d n _))
  exact app.conv result
    (.all (.arr (.var rfl) (prefixKind (kindOf (elementProper d)) (.var rfl) n)))

/-- Any normal positive stream client accepts W K for every closed simply
    typed Church program W. Both judgments are on the original application. -/
theorem normalClient (ordinary : SimplyTyped [] m (church i)) (d : SimpleTy)
    (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (.arr (.arr (streamCode d) (streamCode d)) a)) :
    Positive.HasType [] (.app h (.app m Term.kestrel)) a ∧
      ∃ z, Proper [] z ∧ HasType [] [] (.app h (.app m Term.kestrel)) z := by
  obtain ⟨n,accept⟩ := supplierScheme ordinary
  obtain ⟨z,proper,op⟩ := Q063IteratedSupplier.operator d n hn hp
  have srcK : Source d [] Term.kestrel (.arr .stream .stream) :=
    .lam (.fold (.lam (.var rfl)))
  exact ⟨.app hp (sourcePositive (Source.app (toSource ordinary d) srcK)),z,proper,
    .app (embed op) (accept d)⟩

/-- An ordinary program that erases a call to its step at positive depth.
    This syntax is outside the literal numeral-tree grammar. -/
def hidden (n : Nat) : Term :=
  .lam (.lam (.app (.lam (.var 1)) (Q010.iterTerm (.var 1) (.var 0) n)))

theorem hiddenOrdinary (n : Nat) : SimplyTyped [] (hidden n) (church 0) := by
  apply SimplyTyped.lam
  apply SimplyTyped.lam
  have iter : SimplyTyped [.atom 0,endo 0] (Q010.iterTerm (.var 1) (.var 0) n) (.atom 0) := by
    induction n with
    | zero => exact .var rfl
    | succ n ih => exact .app (.var rfl) ih
  exact .app (.lam (.var rfl)) iter

theorem shortIdentityOrdinary : SimplyTyped [] Term.identity (church 0) := .lam (.var rfl)

end Problem5.Work.Q102PureIterator
