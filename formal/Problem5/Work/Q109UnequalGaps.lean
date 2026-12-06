import Problem5.Work.Q109GapSpines

namespace Problem5.Work.Q109UnequalGaps

open Omega Q109GapSpines
open Q031FixedObserver (SimplyTyped)
open Q055PushPeel (D endo wordTy supplied scheme)
open Q104RigidReserve (probe SeedShape)

/-- Under [x,l,p], the shared argument is λg y.g (p (g (g y))). -/
def callback : Term := .lam (.lam (.app (.var 1) (.app (.var 4)
  (.app (.var 1) (.app (.var 1) (.var 0))))))

/-- λp l x.(λf.(f l)((f p)x)) (λg y.g (p (g (g y)))). -/
def client : Term := .lam (.lam (.lam (.app
  (.lam (.app (.app (.var 0) (.var 2)) (.app (.app (.var 0) (.var 3)) (.var 1))))
  callback)))

theorem ordinary : SimplyTyped [] client wordTy := by
  apply SimplyTyped.lam
  apply SimplyTyped.lam
  apply SimplyTyped.lam
  apply SimplyTyped.app (a := .arr endo endo)
  · exact .lam (.app (.app (.var rfl) (.var rfl))
      (.app (.app (.var rfl) (.var rfl)) (.var rfl)))
  · exact .lam (.lam (.app (.var rfl) (.app (.var rfl)
      (.app (.var rfl) (.app (.var rfl) (.var rfl))))))

theorem positive : Positive.Typable (supplied client) :=
  ⟨[],_,by simp,Q055PushPeel.positive ordinary⟩

/-- Keep the callback unspecialized and contract only its captured K.
    The indices refer to the immediate context [y,g,…]. -/
def capturedBody := Term.app (.var 1) (.app Term.kestrel (.app (.var 1) (.app (.var 1) (.var 0))))
def gapBody := Term.app (.var 1) (.lam (.app (.var 2) (.app (.var 2) (.var 1))))

/-- Hold the duplicating f-redex in place after supplying the two outer operators.
    Under f,x,a the argument of the peel lambda is the third enclosing variable. -/
def sharingBody := Term.app (.app (.var 0) (.lam (.app (.var 0) (.var 3))))
  (.app (.app (.var 0) Term.kestrel) (.var 1))

def held := Term.lam (.lam (.app (.lam sharingBody) (.lam (.lam capturedBody))))

theorem exposeSharing : Q001Basis.Steps (supplied client) held :=
  Q001Basis.lamSteps (.next (.left Q013.Beta.root) (.next Q013.Beta.root .refl))

theorem exposeGaps : Q013.Beta capturedBody gapBody := .right .root

theorem twoGaps : Gap 1 0 gapBody ∧ Gap 1 1 gapBody :=
  ⟨.arg (.binder (.use .call)),.use (.binder .call)⟩

/-- No single declaration of the internally bound g with two fixed ambient
    right-spine heights types its actual callback body after capturing K. -/
theorem excludesFixed (good : Q015Reduction.Good d g) (loc : g[1]? = some y)
    (entry : Interface s t fixed y) : ¬ HasType d g capturedBody z := by
  intro h
  have hit := Q015Reduction.subjectReduction h good exposeGaps
  have absurd := equalGaps hit twoGaps.1 twoGaps.2 loc entry
  contradiction

open Q013 (Beta)

/-- Full ordinary beta-reduction of the original program on two fresh variables. -/
theorem probeReduces : Q001Basis.Steps (probe (supplied client)) (.lam (.lam (.var 2))) := by
  refine .next (Beta.left Beta.root) ?_
  refine .next (Beta.left (Beta.left Beta.root)) ?_
  refine .next (Beta.left Beta.root) ?_
  refine .next Beta.root ?_
  refine .next Beta.root ?_
  refine .next (Beta.left Beta.root) ?_
  refine .next Beta.root ?_
  refine .next Beta.root ?_
  refine .next (Beta.left Beta.root) ?_
  refine .next Beta.root ?_
  refine .next Beta.root ?_
  refine .next (Beta.left Beta.root) ?_
  refine .next (Beta.left (Beta.left (Beta.left Beta.root))) ?_
  refine .next (Beta.left (Beta.left Beta.root)) ?_
  refine .next (Beta.left (Beta.left Beta.root)) ?_
  refine .next (Beta.left Beta.root) ?_
  refine .next (Beta.left Beta.root) ?_
  refine .next Beta.root ?_
  refine .next Beta.root ?_
  refine .next (Beta.lam Beta.root) ?_
  exact .refl

/-- Every rigid typing of this specific original raw term adds exactly two layers. -/
theorem rigidDifference (typed : HasType [] [] (supplied client) (.arr D (scheme ⟨s,t⟩))) : t=s+2 := by
  have shape : SeedShape 0 0 2 (.lam (.lam (.var 2))) := .binder (.binder (.seed .start))
  obtain ⟨b,hs,ht⟩ := Q104RigidReserve.necessaryReserve typed probeReduces shape
  omega

end Problem5.Work.Q109UnequalGaps
