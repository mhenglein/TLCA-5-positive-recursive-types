import Problem5.Work.Q090ShapeReduction

namespace Problem5.Work.Q018SharedInterface

open Omega
open Q010 (iterTerm numeral)
open Q013 (Beta substTerm renameTerm)
open Q001Basis (Steps appSteps lamSteps)
open Q015Reduction (Good subjectReduction)
open Q089Rechoose (use)
open Q090ShapeReduction (closedNum value treeReduction)

/-- λm.λa.(λs.(λz.s K) (s (λr.r a))) m. -/
def observer : Term := .lam (use (.var 1))

/-- λn f x.f (n f x). -/
def successor : Term := .lam (.lam (.lam
  (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))

private abbrev E := Positive.Ty.arr Q012.stream Q012.stream
private abbrev N := Positive.Ty.arr E E

/-- The shared positive interface types all three unchanged raw terms. -/
theorem positiveInterface :
    Positive.HasType [] observer (.arr N (.arr Q012.atom E)) ∧
    Positive.HasType [] (numeral 0) N ∧ Positive.HasType [] successor (.arr N N) :=
  ⟨.lam rfl (Q089Rechoose.useSourceIn (.var rfl rfl)), .lam rfl (.lam rfl (.var rfl rfl)),
   .lam rfl (.lam rfl (.lam rfl (.app (.var rfl rfl)
      (.app (.app (.var rfl rfl) (.var rfl rfl)) (.var rfl rfl)))))⟩

/-- The same count-dependent result works with arbitrary older term declarations. -/
theorem observerFor (n : Nat) :
    ∃ b, ∀ g, HasType [] g observer (.arr (Q089Numeral.common n) b) := by
  have proper := Q012.resultKind (Q089Numeral.numeralCommon (d := []) (g := []) n)
  exact ⟨_,fun _ => .lam proper (Q089Numeral.useAt n (.var rfl proper))⟩

/-- Each numeral separately has a common input with the same observer. -/
theorem atEveryCount (n : Nat) : ∃ theta out, HasType [] [] observer (.arr theta out) ∧
    HasType [] [] (numeral n) theta := by
  let theta := Q089Numeral.common n
  have num := Q089Numeral.numeralCommon (d := []) (g := []) n
  have proper := Q012.resultKind num
  exact ⟨theta,_,.lam proper (Q089Numeral.useAt n (.var rfl proper)),num⟩

theorem numeralAt (A : Positive.Ty) (valid : Positive.valid A = true) (n : Nat) :
    Positive.HasType g (numeral n) (.arr (.arr A A) (.arr A A)) := by
  have arrow : Positive.valid (.arr A A) = true := by simp [Positive.valid,valid]
  apply Positive.HasType.lam arrow
  apply Positive.HasType.lam valid
  induction n with
  | zero => exact .var rfl valid
  | succ n ih => exact .app (.var rfl arrow) ih

/-- For any pair of counts, the positive observer input accepts the first numeral and
    the second numeral acts on that very input. This includes using the same literal twice. -/
theorem positivePowerInterface (seed step : Nat) :
    Positive.HasType [] observer (.arr N (.arr Q012.atom E)) ∧
    Positive.HasType [] (numeral seed) N ∧
    Positive.HasType [] (numeral step) (.arr N N) :=
  ⟨positiveInterface.1,numeralAt Q012.stream rfl seed,numeralAt E rfl step⟩

private theorem observerRuns (n : Nat) : Beta (.app observer (numeral n)) (use (numeral n)) := by
  have step : Beta (.app observer (numeral n)) (use (renameTerm Nat.succ (numeral n))) := .root
  simpa only [closedNum] using step

theorem successorRuns (n : Nat) : Steps (.app successor (numeral n)) (numeral (n+1)) := by
  apply Steps.next Beta.root
  change Steps (.lam (.lam (.app (.var 1) (.app (.app
    (renameTerm Nat.succ (renameTerm Nat.succ (numeral n))) (.var 1)) (.var 0)))))
    (.lam (.lam (.app (.var 1) (iterTerm (.var 1) (.var 0) n))))
  rw [closedNum,closedNum]
  exact lamSteps (lamSteps (appSteps .refl (Q018JointObserver.numeralRuns n _ _)))

private theorem keep (s : Steps m m') (good : Good d g) (h : HasType d g m t) : HasType d g m' t := by
  induction s with
  | refl => exact h
  | next step _ ih => exact ih (subjectReduction h good step)

/-- One actual observer arrow can accept numerals only up to a finite bound,
    even if the declarations in the context have arbitrary finite kinds. -/
theorem inputBound (obs : HasType d g observer (.arr theta out)) (good : Good d g) :
    ∃ bound, ∀ n, HasType d g (numeral n) theta → n+2 ≤ bound := by
  have cod : HasKind d out .star := by cases Q012.resultKind obs with | arr _ k => exact k
  obtain ⟨bound,lim⟩ := Q089Numeral.boundedAtType cod
  exact ⟨bound,fun n h => lim n good (subjectReduction (.app obs h) good (observerRuns n))⟩

/-- Even a finite catalogue of actual input arrows for the observer misses some numeral. -/
theorem noFiniteCover (arrows : List (Ty × Ty)) (good : Good d g)
    (typed : ∀ p ∈ arrows, HasType d g observer (.arr p.1 p.2)) :
    ∃ n, ∀ p ∈ arrows, ¬ HasType d g (numeral n) p.1 := by
  have bounded (xs : List (Ty × Ty))
      (ok : ∀ p ∈ xs, HasType d g observer (.arr p.1 p.2)) :
      ∃ b, ∀ p ∈ xs, ∀ n, HasType d g (numeral n) p.1 → n ≤ b := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons a xs ih =>
      obtain ⟨b,hb⟩ := ih (fun p mem => ok p (List.mem_cons_of_mem _ mem))
      obtain ⟨k,hk⟩ := inputBound (ok a (by simp)) good
      refine ⟨max b k,?_⟩
      intro p mem n h
      rcases List.mem_cons.mp mem with rfl | rest
      · have bound := hk n h; omega
      · exact Nat.le_trans (hb p rest n h) (Nat.le_max_left _ _)
  obtain ⟨b,h⟩ := bounded arrows typed
  exact ⟨b+1,fun p mem term => Nat.not_succ_le_self b (h p mem _ term)⟩

/-- The same input also bounds the arithmetic values of all numeral trees that it admits. -/
theorem treeInputBound (obs : HasType d g observer (.arr theta out)) (good : Good d g) :
    ∃ bound, ∀ t : Q012.NumeralTree, HasType d g t.term theta → value t ≤ bound := by
  obtain ⟨b,lim⟩ := inputBound obs good
  refine ⟨max 1 b,fun t typed => ?_⟩
  by_cases big : 2 ≤ value t
  · have h := lim _ (keep (treeReduction t big) good typed)
    omega
  · omega

private def powers (seed step : Nat) : Nat → Q012.NumeralTree
  | 0 => .numeral seed
  | n+1 => .app (.numeral step) (powers seed step n)

private theorem powerGrows (hx : 2 ≤ x) (hm : 2 ≤ m) : x+1 ≤ x^m := by
  have sq := Nat.pow_le_pow_right (by omega : 0 < x) hm
  have prod := Nat.mul_le_mul_left x hx
  rw [Nat.pow_two] at sq
  omega

/-- Two ordinary numerals suffice to recreate the obstruction. An accepted numeral of
    value at least two and any numeral of value at least two acting as an endomorphism
    would give larger and larger powers in the same observer input. -/
theorem noPowerInterface {q m : Nat} (seedLarge : 2 ≤ q) (stepLarge : 2 ≤ m) (good : Good d g)
    (obs : HasType d g observer (.arr theta out)) (seed : HasType d g (numeral q) theta)
    (step : HasType d g (numeral m) (.arr theta theta)) : False := by
  obtain ⟨b,lim⟩ := treeInputBound obs good
  have rows (n : Nat) : HasType d g (powers q m n).term theta ∧
      n+2 ≤ value (powers q m n) := by
    induction n with
    | zero =>
      exact ⟨by simpa only [powers,Q090ShapeReduction.leafTerm] using seed,seedLarge⟩
    | succ n ih =>
      have pushed : HasType d g (Q012.NumeralTree.numeral m).term (.arr theta theta) := by
        rw [Q090ShapeReduction.leafTerm]; exact step
      refine ⟨.app pushed ih.1,?_⟩
      have prev := ih.2
      have grow := powerGrows (x := value (powers q m n)) (by omega) stepLarge
      change n+1+2 ≤ value (powers q m n)^m
      omega
  have row := rows b
  have hi := lim _ row.1
  omega

/-- The literal Church two cannot be both a member and an endomorphism of any
    usable target input of the observer, at any finite constructor kinds. -/
theorem noSharedTwo : ¬ ∃ (d : List Kind) (g : List Ty) (theta out : Ty), Good d g ∧
    HasType d g observer (.arr theta out) ∧ HasType d g Term.two theta ∧
    HasType d g Term.two (.arr theta theta) := by
  rintro ⟨_,_,_,_,good,obs,seed,step⟩
  exact noPowerInterface (q := 2) (m := 2) (by decide) (by decide) good obs seed step

/-- Any step term that actually advances the numerals is incompatible with the observer and
    zero at one shared target interface. The judgment ranges over unrestricted Fω. -/
theorem noAdvancingInterface (step : Term)
    (advances : ∀ n, Steps (.app step (numeral n)) (numeral (n+1))) (good : Good d g)
    (obs : HasType d g observer (.arr theta out)) (seed : HasType d g (numeral 0) theta)
    (update : HasType d g step (.arr theta theta)) : False := by
  obtain ⟨b,lim⟩ := inputBound obs good
  have allCounts (n : Nat) : HasType d g (numeral n) theta := by
    induction n with
    | zero => exact seed
    | succ n ih => exact keep (advances n) good (.app update ih)
  have bound := lim b (allCounts b)
  omega

private abbrev bot := Ty.all .star (.var 0)
private abbrev endo (a : Ty) := Ty.arr a a
private abbrev both := Ty.arr bot (endo bot)
private theorem botKind : HasKind d bot .star := .all (.var rfl)
private theorem bothKind : HasKind d both .star := .arr botKind (.arr botKind botKind)

private theorem twoAt (h : HasKind d a .star) : HasType d g Term.two (endo (endo a)) :=
  .lam (.arr h h) (.lam h (.app (.var rfl (.arr h h)) (.app (.var rfl (.arr h h)) (.var rfl h))))

private theorem observerArrow : HasType [] g observer (.arr (endo both) (.arr bot both)) := by
  let a := endo both
  have kA : HasKind [] a .star := .arr bothKind bothKind
  have yesK : HasType [] (both::a::bot::a::g) Term.kestrel both :=
    .lam botKind (.lam botKind (.var rfl botKind))
  have r : HasType [] (bot::a::bot::a::g) (.var 0) bot := .var rfl botKind
  have get : HasType [] (bot::a::bot::a::g) (.var 0) both := .inst r bothKind
  have peel : HasType [] (a::bot::a::g) (.lam (.app (.var 0) (.var 2))) both :=
    .lam botKind (.app get (.var rfl botKind))
  exact .lam kA (.lam botKind (.app (.lam kA (.app
    (.lam bothKind (.app (.var rfl kA) yesK)) (.app (.var rfl kA) peel))) (.var rfl kA)))

/-- The three incompatible target judgments are inclusion-minimal: every pair can be
    met in empty contexts, and the actual observer and Church two stay unchanged. -/
theorem properSubsets :
    (∃ a b, HasType [] [] observer (.arr a b) ∧ HasType [] [] Term.two a) ∧
    (∃ a, HasType [] [] Term.two a ∧ HasType [] [] Term.two (.arr a a)) ∧
    (∃ a b, HasType [] [] observer (.arr a b) ∧ HasType [] [] Term.two (.arr a a)) := by
  refine ⟨atEveryCount 2,⟨_,twoAt botKind,twoAt (.arr botKind botKind)⟩,?_⟩
  exact ⟨_,_,observerArrow,twoAt bothKind⟩

/-- No Fω kind context, well-formed term context or choice of the two types satisfies
    the three positive judgments with the same sharing pattern. -/
theorem noTargetInterface :
    ¬ ∃ (d : List Kind) (g : List Ty) (theta out : Ty), Good d g ∧
      HasType d g observer (.arr theta out) ∧ HasType d g (numeral 0) theta ∧
      HasType d g successor (.arr theta theta) := by
  rintro ⟨_,_,_,_,good,obs,zero,step⟩
  exact noAdvancingInterface successor successorRuns good obs zero step

/-- λk.k observer two two. The two occurrences are the identical Church numeral. -/
def bundle : Term := .lam (.app (.app (.app (.var 0) observer) Term.two) Term.two)

private abbrev handler (a b c r : Ty) := Ty.arr a (.arr b (.arr c r))

/-- The ordinary Church type of a triple, with three independently specified field types. -/
def tripleType (a b c : Ty) :=
  Ty.all .star (.arr (handler (a.rename Nat.succ) (b.rename Nat.succ)
    (c.rename Nat.succ) (.var 0)) (.var 0))

private abbrev pick (i : Nat) : Term := .lam (.lam (.lam (.var i)))
private abbrev proj (i : Nat) : Term := .app bundle (pick i)

private theorem projection (i : Nat) (bound : i < 3) :
    Steps (proj i) (if i = 2 then observer else Term.two) := by
  have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases split with rfl | rfl | rfl <;>
    exact .next Beta.root (.next (.left (.left Beta.root)) (.next (.left Beta.root) (.next Beta.root .refl)))

private theorem cancel (a r : Ty) : instantiate (a.rename Nat.succ) r = a := by
  unfold instantiate
  rw [Q006Confluence.tySR]
  exact Q006Confluence.tyIdentity _

private theorem specialize (h : HasType d g bundle (tripleType a b c)) (kr : HasKind d r .star) :
    HasType d g bundle (.arr (handler a b c r) r) := by
  have x := h.inst kr
  change HasType d g bundle (.arr (handler (instantiate (a.rename Nat.succ) r)
    (instantiate (b.rename Nat.succ) r) (instantiate (c.rename Nat.succ) r) r) r) at x
  simpa only [cancel] using x

/-- The one literal bundle has no Church-triple type with the three fields sharing
    one observer input. Projecting at each field type would recover the impossible interface. -/
theorem noSharedBundle (good : Good d g) (ka : HasKind d a .star) (kb : HasKind d b .star) :
    ¬ HasType d g bundle (tripleType (.arr a b) a (.arr a a)) := by
  intro pkg
  let f := Ty.arr a b
  let h := Ty.arr a a
  have kf : HasKind d f .star := .arr ka kb
  have kh : HasKind d h .star := .arr ka ka
  have first : HasType d g (pick 2) (handler f a h f) := .lam kf (.lam ka (.lam kh (.var rfl kf)))
  have second : HasType d g (pick 1) (handler f a h a) := .lam kf (.lam ka (.lam kh (.var rfl ka)))
  have third : HasType d g (pick 0) (handler f a h h) := .lam kf (.lam ka (.lam kh (.var rfl kh)))
  apply noSharedTwo
  exact ⟨d,g,a,b,good,keep (projection 2 (by decide)) good (.app (specialize pkg kf) first),
    keep (projection 1 (by decide)) good (.app (specialize pkg ka) second),
    keep (projection 0 (by decide)) good (.app (specialize pkg kh) third)⟩

/-- The bundle has the corresponding ordinary positive continuation type for every valid answer. -/
theorem bundlePositive (valid : Positive.valid ans = true) :
    Positive.HasType [] bundle (.arr (.arr (.arr N (.arr Q012.atom E))
      (.arr N (.arr (.arr N N) ans))) ans) := by
  apply Positive.HasType.lam (by simp [Positive.valid,Positive.sameSign,valid])
  apply Positive.HasType.app (a := .arr N N)
  · apply Positive.HasType.app (a := N)
    · exact .app (.var rfl (by simp [Positive.valid,Positive.sameSign,valid]))
        (.lam rfl (Q089Rechoose.useSourceIn (.var rfl rfl)))
    · exact numeralAt Q012.stream rfl 2
  · exact numeralAt E rfl 2

/-- Keeping the fields independent gives the very same closed bundle an actual Fω typing. -/
theorem bundleTarget : Omega.Typable bundle := by
  let f := Ty.arr (endo both) (.arr bot both)
  let n := endo (endo bot)
  let k := handler f n n bot
  have kf : HasKind [] f .star := .arr (.arr bothKind bothKind) (.arr botKind bothKind)
  have kn : HasKind [] n .star := .arr (.arr botKind botKind) (.arr botKind botKind)
  have kk : HasKind [] k .star := .arr kf (.arr kn (.arr kn botKind))
  exact ⟨[],[],_,by simp,.lam kk (.app (.app (.app (.var rfl kk) observerArrow) (twoAt botKind)) (twoAt botKind))⟩

end Problem5.Work.Q018SharedInterface
