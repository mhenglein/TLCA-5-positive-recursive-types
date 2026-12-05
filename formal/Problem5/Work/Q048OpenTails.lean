import Problem5.Work.Q046CofinalSpines
import Problem5.Work.Q006Confluence

namespace Problem5.Work.Q048OpenTails

open Omega Q043ConsumerSets
open Q006Confluence (tyRR tyRS tySR tyIdentity)
open Q042SingleConsumer (spine)

def prefixTy : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => .all .star (.arr (.var 0) ((prefixTy n t).rename Nat.succ))

def packageTy (n : Nat) := Ty.all .star (prefixTy n (.var 0))

private theorem prefixRen (n : Nat) (t : Ty) (r : Nat → Nat) :
    (prefixTy n t).rename r = prefixTy n (t.rename r) := by
  induction n generalizing t r with
  | zero => rfl
  | succ n ih => simp [prefixTy,Ty.rename,← ih t r,tyRR,upRen]

private theorem prefixSub (n : Nat) (t : Ty) (s : Nat → Ty) :
    (prefixTy n t).subst s = prefixTy n (t.subst s) := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [prefixTy,Ty.subst,liftSub,tySR,←ih t s,tyRS]

private theorem properLift (p : Proper d t) : Proper (.star :: d) (t.rename Nat.succ) :=
  properRen p (fun _ h => h)

theorem properPrefix (n : Nat) (p : Proper d t) : Proper d (prefixTy n t) := by
  induction n with
  | zero => exact p
  | succ n ih => exact .all (.arr (.var rfl) (properLift ih))

theorem properPackage (n : Nat) : Proper d (packageTy n) := .all (properPrefix n (.var rfl))

private theorem pop {n : Nat} (f : SystemF d e m (prefixTy (n+1) t))
    (u : SystemF d e b a) (p : Proper d a) : SystemF d e (.app m b) (prefixTy n t) := by
  have openFn := SystemF.inst f p
  simpa [prefixTy,instantiate,Ty.subst,tySR,tyIdentity] using openFn.app u

/-- One proof for each tail in its actual kind context. -/
theorem atTail (colored : Colored S g m a) (selected : S a) (ctx : Inputs S d g e)
    (ht : Proper d t) (large : Q046CofinalSpines.demand m ≤ n) :
    SystemF d e m (prefixTy n t) := by
  induction colored generalizing d e n t with
  | var loc =>
    obtain ⟨u,whereAt,hu,selectedVar⟩ := ctx _ _ loc
    rw [selectedVar selected] at whereAt
    exact .inst (.var whereAt (pureSpine 0)) (properPrefix n ht)
  | @lam c a b _ body rule _ ih =>
    obtain ⟨outside,inside⟩ := rule selected
    cases n with
    | zero => simp [Q046CofinalSpines.demand] at large
    | succ n =>
      have bodyCtx := extendInputs (liftInputs ctx) (t := .var 0) (.var rfl)
        (fun bad => False.elim (outside bad))
      have bound : Q046CofinalSpines.demand body ≤ n :=
        Nat.le_of_succ_le_succ large
      have typed := ih inside bodyCtx (properLift ht) bound
      exact .gen (.lam (.var rfl) (by simpa only [prefixRen] using typed))
  | @app c _ f u _ _ yes _ arg ih _ =>
    have bound : Q046CofinalSpines.demand f ≤ n+1 := by
      change Q046CofinalSpines.demand f - 1 ≤ n at large
      omega
    obtain ⟨_,p,typed,_⟩ := Q043ConsumerSets.synthesize arg ctx
    exact pop (ih yes ctx ht bound) typed p

/-- The same expression has one declaration with a universally quantified tail. -/
theorem packaged (colored : Colored S g m a) (selected : S a) (ctx : Inputs S d g e)
    (large : Q046CofinalSpines.demand m ≤ n) : SystemF d e m (packageTy n) :=
  .gen (atTail colored selected (liftInputs ctx) (.var rfl) large)

theorem openPackage (h : SystemF d e m (packageTy n)) (p : Proper d t) :
    SystemF d e m (prefixTy n t) := by
  simpa only [packageTy,instantiate,prefixSub,Ty.subst] using h.inst p

private theorem spineRen (k : Nat) (r : Nat → Nat) : (spine k).rename r = spine k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [spine,Ty.rename,upRen,ih]

theorem prefixSpine (n k : Nat) : prefixTy n (spine k) = spine (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixTy,ih,spineRen,spine]

theorem reusable (h : e[i]? = some (packageTy n)) (large : n ≤ j) :
    SystemF d e (.var i) (spine j) := by
  have atJ := openPackage (.var h (properPackage (d := d) n)) (pureSpine (j-n))
  simpa only [prefixSpine,Nat.sub_add_cancel large] using atJ

theorem finitePackages {V : Type} {S : V → Prop} (xs : List (Q046CofinalSpines.SelectedWitness S)) :
    ∃ n, ∀ w, w ∈ xs → SystemF w.d w.e w.term (packageTy n) := by
  apply Q046CofinalSpines.finiteCommonRung xs (fun w n => SystemF w.d w.e w.term (packageTy n))
  exact fun w _ => ⟨_,fun _ big => packaged w.colored w.selected w.context big⟩

/-- Consume an actual argument at the one declaration used throughout the client. -/
theorem applyAtPackage (body : SystemF d (packageTy n :: e) b t)
    (colored : Colored S g u a) (sel : S a) (ctx : Inputs S d g e)
    (bound : Q046CofinalSpines.demand u ≤ n) : SystemF d e (.app (.lam b) u) t :=
  .app (.lam (properPackage n) body) (packaged colored sel ctx bound)

namespace Control
private abbrev B := spine 0
private abbrev combine := Ty.arr B (.arr B B)

-- λy h x.(λp.h (p x) ((p x) x)) (λa.y)
private def client : Term := .app (.app (.var 2) (.app (.var 0) (.var 1)))
  (.app (.app (.var 0) (.var 1)) (.var 1))
def duplicated : Term := .lam (.lam (.lam (.app (.lam client) (.lam (.var 3)))))

theorem twoUses : SystemF [] [] duplicated (.arr B (.arr combine (.arr B B))) := by
  let ctx := [packageTy 1, B, combine, B]
  have b : Proper [] B := pureSpine 0
  have k := Proper.arr b (.arr b b)
  have x : SystemF [] ctx (.var 1) B := .var rfl b
  have h : SystemF [] ctx (.var 2) combine := .var rfl k
  have p1 : SystemF [] ctx (.var 0) (spine 1) := reusable (n := 1) rfl (by decide)
  have p2 : SystemF [] ctx (.var 0) (spine 2) := reusable (n := 1) rfl (by decide)
  have left := consume p1 x b
  have right := consume (consume p2 x b) x b
  have use : SystemF [] ctx client B := .app (.app h left) right
  have arg : SystemF [] [B,combine,B] (.lam (.var 3)) (packageTy 1) := by
    apply SystemF.gen
    apply SystemF.gen
    apply SystemF.lam (.var rfl)
    exact .inst (b := .var 0) (a := .var 1) (.var (t := B) rfl (pureSpine 0)) (.var rfl)
  exact .lam b (.lam k (.lam b (.app (.lam (properPackage 1) use) arg)))

end Control

end Problem5.Work.Q048OpenTails
