import Problem5.Work.Q089Numeral
import Problem5.Work.Q018JointObserver

namespace Problem5.Work.Q090ShapeReduction

open Q012RoleGraph (Shape)
open Q089Rechoose (Flow Weak use)
open Q013 (renameTerm substTerm Beta)
open Q001Basis (Steps)
open Q062PrincipalGraph (Occ)
open Q016Identity (Typed)
open Q087FoldCycles (GuardedCycle)
open Q088MixedCycles (mixed)

private theorem rename (h : Weak g m t) (r : Nat → Nat)
    (ok : ∀ i a, g[i]? = some a → g'[r i]? = some a) : Weak g' (renameTerm r m) t := by
  induction h generalizing g' r with
  | var loc fl => exact .var (ok _ _ loc) fl
  | lam _ fl ih =>
    apply Weak.lam (b := _) _ fl
    apply ih (upRen r)
    intro i a loc
    cases i with
    | zero => exact loc
    | succ j => exact ok j a loc
  | app _ _ fl f u => exact .app (f r ok) (u r ok) fl

private theorem substitute (h : Weak g m t) (s : Nat → Term)
    (ok : ∀ i a, g[i]? = some a → Weak g' (s i) a) : Weak g' (substTerm s m) t := by
  induction h generalizing g' s with
  | var loc fl => exact Q089Rechoose.relax (ok _ _ loc) fl
  | lam _ fl ih =>
    apply Weak.lam (b := _) _ fl
    apply ih
    intro i a loc
    cases i with
    | zero => cases Option.some.inj loc; exact .var rfl (.inr (.inr rfl))
    | succ j => exact rename (ok j a loc) Nat.succ (fun _ _ loc => loc)
  | app _ _ fl f u => exact .app (f s ok) (u s ok) fl

/-- Full compatible β-reduction preserves the finite shape and every
    surrounding declaration, including below lambdas. -/
theorem step (red : Beta m n) (h : Weak g m t) : Weak g n t := by
  induction red generalizing g t with
  | root =>
    cases h with
    | app fn arg fl =>
      apply Q089Rechoose.relax _ fl
      apply substitute (Q089Rechoose.lamBody fn)
      intro i a loc
      cases i with
      | zero => cases Option.some.inj loc; exact arg
      | succ j => exact .var loc (.inr (.inr rfl))
  | lam _ ih => cases h with | lam hb fl => exact .lam (ih hb) fl
  | left _ ih => cases h with | app fn arg fl => exact .app (ih fn) arg fl
  | right _ ih => cases h with | app fn arg fl => exact .app fn (ih arg) fl

theorem steps (red : Steps m n) (h : Weak g m t) : Weak g n t := by
  induction red with
  | refl => exact h
  | next red _ ih => exact ih (step red h)

private theorem part (p : Occ m u) (h : Weak g m t) : ∃ e s, Weak e u s := by
  induction p with
  | here => exact ⟨_,_,h⟩
  | body _ ih => obtain ⟨_,_,p⟩ := ih; cases p with | lam hb _ => exact ⟨_,_,hb⟩
  | fn _ ih => obtain ⟨_,_,p⟩ := ih; cases p with | app hf _ _ => exact ⟨_,_,hf⟩
  | arg _ ih => obtain ⟨_,_,p⟩ := ih; cases p with | app _ hu _ => exact ⟨_,_,hu⟩

/-- Inspecting any literal subterm of any reduct can rule out every passing
    certificate of the original, in any source context. -/
theorem hereditary (h : Typed g c a) (start : c.erase = m) (red : Steps m n)
    (p : Occ n u) (impossible : ∀ e t, ¬ Weak e u t) : GuardedCycle (mixed c) := by
  apply Classical.byContradiction
  intro safe
  obtain ⟨e,t,ht⟩ := Q089Rechoose.weakOfSafe h safe
  obtain ⟨e',t',hu⟩ := part p (steps red (start ▸ ht))
  exact impossible e' t' hu

theorem doubleInReduct (h : Typed g c a) (start : c.erase = m) (red : Steps m n)
    (p : Occ n (use (.lam (.lam (.app (.var 1) (.app (.var 1) tail)))))) :
    GuardedCycle (mixed c) :=
  hereditary h start red p (fun _ _ => Q089Rechoose.noWeakDouble tail)

/-- An operand may compute its two calls. This proves the obstruction on
    the actual unreduced input without assuming target subject expansion. -/
theorem computedOperand (h : Typed g c a) (start : c.erase = use W)
    (red : Steps W (.lam (.lam (.app (.var 1) (.app (.var 1) tail))))) : GuardedCycle (mixed c) :=
  doubleInReduct h start (Q001Basis.lamSteps (Q001Basis.appSteps .refl red)) .here

open Q010 (numeral iterTerm)
open Q012 (NumeralTree)
open Q001Basis (appendSteps appSteps lamSteps)

def value : NumeralTree → Nat
  | .numeral n => n
  | .app f a => value a ^ value f

private theorem iterMap (F : Term → Term) (ok : ∀ f u, F (.app f u) = .app (F f) (F u))
    (f x : Term) (n : Nat) : F (iterTerm f x n) = iterTerm (F f) (F x) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [iterTerm,ok,ih]

private theorem iterSub (s : Nat → Term) (f z : Term) (n : Nat) :
    substTerm s (iterTerm f z n) = iterTerm (substTerm s f) (substTerm s z) n :=
  iterMap (substTerm s) (fun _ _ => rfl) f z n

private theorem iterRen (s : Nat → Nat) (f z : Term) (n : Nat) :
    renameTerm s (iterTerm f z n) = iterTerm (renameTerm s f) (renameTerm s z) n :=
  iterMap (renameTerm s) (fun _ _ => rfl) f z n

private theorem iterAdd (f z : Term) (a b : Nat) :
    iterTerm f (iterTerm f z a) b = iterTerm f z (a+b) := by
  induction b with
  | zero => rfl
  | succ _ ih => exact congrArg (Term.app f) ih

private theorem multiplyRuns (op f : Term) (a : Nat)
    (one : ∀ z, Steps (.app op z) (iterTerm f z a)) (z : Term) (n : Nat) :
    Steps (iterTerm op z n) (iterTerm f z (a*n)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply appendSteps (appSteps (f := op) .refl ih)
    simpa only [iterAdd,Nat.mul_succ] using one (iterTerm f z (a*n))

private theorem powerRun (base : Nat) (f z : Term) (n : Nat) :
    Steps (.app (iterTerm (numeral base) f n) z) (iterTerm f z (base^n)) := by
  induction n generalizing z with
  | zero => exact .refl
  | succ n ih =>
    exact appendSteps (Q018JointObserver.numeralRuns base _ z) (by
      simpa only [Nat.pow_succ] using multiplyRuns _ f (base^n) ih z base)

private theorem numeralHead (n : Nat) (f : Term) :
    Steps (.app (numeral n) f) (.lam (iterTerm (renameTerm Nat.succ f) (.var 0) n)) := by
  apply Steps.next Beta.root
  simp only [substTerm,iterSub]
  exact .refl

private theorem closedNum (n : Nat) (r : Nat → Nat) : renameTerm r (numeral n) = numeral n := by
  simp only [numeral,renameTerm,iterRen]
  rfl

private theorem positivePower (n m : Nat) :
    Steps (.app (numeral (m+1)) (numeral n)) (numeral (n^(m+1))) := by
  apply appendSteps (numeralHead _ _)
  rw [closedNum]
  apply lamSteps
  apply appendSteps (numeralHead n _)
  have ren : renameTerm Nat.succ (iterTerm (numeral n) (.var 0) m) = iterTerm (numeral n) (.var 1) m := by
    rw [iterRen,closedNum]; rfl
  rw [ren]
  apply lamSteps
  simpa only [Nat.pow_succ] using multiplyRuns _ (.var 1) (n^m) (fun z => powerRun n (.var 1) z m) (.var 0) n

/-- β alone can leave the identity as the short representative of one. -/
private inductive Rep : Nat → Term → Prop where
  | num (n) : Rep n (numeral n)
  | id : Rep 1 Term.identity

private theorem combine (lf : Rep m f) (rt : Rep n u) :
    ∃ v, Steps (.app f u) v ∧ Rep (n^m) v := by
  cases lf with
  | id =>
    exact ⟨u,.next Beta.root .refl,by simpa using rt⟩
  | num m =>
    cases rt with
    | num n =>
      cases m with
      | zero => exact ⟨_,.next Beta.root .refl,.id⟩
      | succ k => exact ⟨_,positivePower _ _,.num _⟩
    | id =>
      have rest := multiplyRuns Term.identity (.var 0) 0 (fun _ => .next Beta.root .refl) (.var 0) m
      exact ⟨Term.identity,appendSteps (numeralHead m _) (lamSteps (by simpa [iterTerm,Term.identity,renameTerm,upRen] using rest)),by simpa using Rep.id⟩

private theorem leafTerm (n : Nat) : (NumeralTree.numeral n).term = numeral n := by
  have same : Q012.iterateVar n = iterTerm (.var 1) (.var 0) n := by
    induction n with
    | zero => rfl
    | succ _ ih => exact congrArg (Term.app (.var 1)) ih
  exact congrArg (fun t => Term.lam (.lam t)) same

private theorem evaluate (t : NumeralTree) : ∃ v, Steps t.term v ∧ Rep (value t) v := by
  induction t with
  | numeral n => exact ⟨_,by rw [leafTerm]; exact .refl,.num _⟩
  | app f a hf ha =>
    obtain ⟨u,su,ru⟩ := hf
    obtain ⟨v,sv,rv⟩ := ha
    obtain ⟨w,sw,rw⟩ := combine ru rv
    exact ⟨w,appendSteps (appSteps su sv) sw,rw⟩

theorem treeReduction (t : NumeralTree) (big : 2 ≤ value t) : Steps t.term (numeral (value t)) := by
  obtain ⟨v,r,rep⟩ := evaluate t
  have same {k v} (form : Rep k v) (large : 2 ≤ k) : v = numeral k := by
    cases form with
    | num => rfl
    | id => omega
  exact same rep big ▸ r

theorem treeSource (t : NumeralTree) : Positive.Typable (use t.term) :=
  ⟨[],_,by simp,Q089Rechoose.useSource (Q012.numeralTreeSource t Q012.stream rfl)⟩

/-- Every positive certificate, even for a different source context, is
    blocked at every unreduced tree with arithmetic value at least two. -/
theorem everyTree (t : NumeralTree) (big : 2 ≤ value t) (h : Typed g c a) (same : c.erase = use t.term) :
    GuardedCycle (mixed c) := by
  have eq : value t = (value t - 2) + 2 := (Nat.sub_add_cancel big).symm
  have red := treeReduction t big
  rw [eq] at red
  exact computedOperand (tail := iterTerm (.var 1) (.var 0) (value t-2)) h same red

/-- Zero applied to zero is β-short identity. Two applied to two is the
    literal four at full β-reduction. The third tree checks exponent order. -/
theorem treeControls :
    Steps (NumeralTree.app (.numeral 0) (.numeral 0)).term Term.identity ∧
    Steps (NumeralTree.app (.numeral 2) (.numeral 2)).term (numeral 4) ∧
    value (.app (.app (.numeral 2) (.numeral 3)) (.numeral 2)) = 512 := by
  refine ⟨.next Beta.root .refl,treeReduction _ (by decide),rfl⟩

end Problem5.Work.Q090ShapeReduction
