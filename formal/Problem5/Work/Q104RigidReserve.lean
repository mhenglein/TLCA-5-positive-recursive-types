import Problem5.Work.Q103JointFamily
import Problem5.Work.Q090NumeralTrees

namespace Problem5.Work.Q104RigidReserve

open Omega Q055PushPeel Q103JointFamily
open Q020Spine (BetaNormal arrowSpine)
open Q006Confluence (arrInjective arrNotAll)
open Q001Basis (Steps)

/-- Strip v leading lambdas. The remaining term has u ordinary arguments
    at the designated seed variable; the arguments themselves are arbitrary. -/
inductive SeedShape : Nat → Nat → Nat → Term → Prop where
  | seed : Calls i u m → SeedShape i u 0 m
  | binder : SeedShape (i+1) u v m → SeedShape i u (v+1) (.lam m)

private theorem stackSpine (n i : Nat) (b : Bool) :
    Spine b (fun _ => True) (stack n (.var i)) n := by
  induction n with
  | zero => exact .head (.var trivial)
  | succ _ ih => exact .arr ih

private theorem stackNormal (n i : Nat) : BetaNormal (stack n (.var i)) := by
  induction n with
  | zero => exact .var
  | succ _ ih => exact .arr (.all (.arr .var .var)) ih

private theorem stackHeight (n i : Nat) : arrowSpine (stack n (.var i)) = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (· + 1) ih

/-- The common residual height is forced in every Curry Fω derivation.
    The two terminal constructor variables may live in any kind context. -/
theorem rigidBalance (shape : SeedShape i u v m)
    (seed : g[i]? = some (stack s (.var α))) (typed : HasType d g m (stack t (.var β))) :
    ∃ b, s = u+b ∧ t = v+b := by
  induction shape generalizing g t with
  | seed calls =>
    obtain ⟨b,len,res⟩ := callBound typed calls seed (stackSpine s α false)
    have exactHeight := res.normalCount (stackNormal t β) Conv.refl
    rw [stackHeight] at exactHeight
    exact ⟨b,len.symm,by omega⟩
  | binder inner ih =>
    cases t with
    | zero =>
      have bound := lambdaBound (stackSpine 0 β true) typed
      simp [Q020Spine.leadingLambdas] at bound
    | succ t =>
      obtain ⟨_,cv,view⟩ := Q015Reduction.lambdaView typed
      cases view with
      | all _ => exact (arrNotAll cv).elim
      | arrow _ body =>
        have kc : HasKind d (stack t (.var β)) .star := by
          cases Q012.resultKind typed with
          | arr _ k => exact k
        have innerTyped := body.conv (arrInjective cv).2.sym kc
        obtain ⟨b,hs,ht⟩ := ih (by simpa only [List.getElem?_cons_succ] using seed) innerTyped
        exact ⟨b,hs,by omega⟩

/-- The same necessary condition applies to any unreduced term that reaches
    the displayed shape while retaining the input and result declarations. -/
theorem reductBalance (red : Steps start normal) (shape : SeedShape i u v normal)
    (good : Q015Reduction.Good d g) (seed : g[i]? = some (stack s (.var α)))
    (typed : HasType d g start (stack t (.var β))) : ∃ b, s = u+b ∧ t = v+b := by
  have finalType : HasType d g normal (stack t (.var β)) := by
    clear shape
    induction red with
    | refl => exact typed
    | next one _ ih => exact ih (Q015Reduction.subjectReduction typed good one)
  exact rigidBalance shape seed finalType

private abbrev seedCtx (s : Nat) : List Ty := [stack s (.var 0),D]
private theorem dKind : HasKind d D .star := .all (.arr (.var rfl) (.var rfl))

private theorem seedKind (s : Nat) : HasKind (.star :: d) (stack s (.var 0)) .star := by
  induction s with
  | zero => exact .var rfl
  | succ _ ih => exact .arr dKind ih

/-- Probe the actual program with fresh variables a (index 1) and x (index 0). -/
def probe (m : Term) : Term := .app (.app m (.var 1)) (.var 0)

theorem probeTyping (typed : HasType [] [] m (.arr D (scheme ⟨s,t⟩))) :
    HasType [.star] [stack s (.var 0),D] (probe m) (stack t (.var 0)) := by
  have lift : HasType [.star] [] m (.arr D (scheme ⟨s,t⟩)) := by
    have raised := Q015Reduction.typeLiftFull typed .star
    change HasType [.star] [] m (.arr (D.rename Nat.succ) ((scheme ⟨s,t⟩).rename Nat.succ)) at raised
    have stable : D.rename Nat.succ = D := rfl
    rwa [stable,schemeRen] at raised
  have atA := HasType.app (Q090NumeralTrees.appendWeak lift (seedCtx s)) (.var (i := 1) rfl dKind)
  have openAt : HasType [.star] (seedCtx s) (.app m (.var 1))
      (.arr (stack s (.var 0)) (stack t (.var 0))) := by
    simpa only [List.nil_append,scheme,instantiate,Ty.subst,stackSub] using atA.inst (a := .var 0) (HasKind.var (i := 0) rfl)
  cases Q012.resultKind openAt with
  | arr domain _ => exact .app openAt (.var rfl domain)

theorem probeGood (s : Nat) : Q015Reduction.Good [.star] [stack s (.var 0),D] :=
  Q015Reduction.goodConsFull (seedKind s)
    (Q015Reduction.goodConsFull dKind (by simp [Q015Reduction.Good]))

/-- Any closed program at a rigid-tail scheme must supply one common spare
    height at both ends of every canonical action that its probe reaches. -/
theorem necessaryReserve (typed : HasType [] [] m (.arr D (scheme ⟨s,t⟩)))
    (red : Steps (probe m) normal) (shape : SeedShape 0 u v normal) :
    ∃ b, s = u+b ∧ t = v+b := by
  have use := probeTyping typed
  exact reductBalance red shape (probeGood s) rfl use

private theorem raiseScheme (typed : HasType d g m (scheme e)) (n : Nat) :
    HasType d g m (scheme ⟨e.take+n,e.give+n⟩) := by
  apply HasType.gen
  have shifted := Q015Reduction.typeLiftFull typed .star
  rw [schemeRen] at shifted
  have inst := shifted.inst (seedKind n)
  simpa only [scheme,instantiate,Ty.subst,stackSub,stackAdd] using inst

/-- Replacing the quantified tail by n further arrows preserves the same raw lambda.
    Constructor conversion at the outer arrow can choose a different body context. -/
theorem addReserve (typed : HasType d g (.lam body) (.arr D (scheme e))) (n : Nat) :
    HasType d g (.lam body) (.arr D (scheme ⟨e.take+n,e.give+n⟩)) := by
  obtain ⟨_,cv,view⟩ := Q015Reduction.lambdaView typed
  cases view with
  | all _ => exact (arrNotAll cv).elim
  | arrow ka hbody =>
    obtain ⟨dom,cod⟩ := arrInjective cv
    have base := hbody.conv cod.sym (Q043ConsumerSets.kindOf (schemeProper _))
    have shifted := raiseScheme base n
    exact (HasType.lam ka shifted).conv (.arr dom.sym .refl)
      (.arr dKind (Q043ConsumerSets.kindOf (schemeProper _)))

private theorem leastMember {p : Nat → Prop} (existsP : ∃ n, p n) :
    ∃ c, p c ∧ ∀ b, p b → c ≤ b := by
  obtain ⟨n,atN⟩ := existsP
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m, m < n ∧ p m
    · obtain ⟨m,lt,ok⟩ := earlier
      exact ih m lt ok
    · refine ⟨n,atN,?_⟩
      intro b ok
      exact Nat.le_of_not_gt (fun lt => earlier ⟨b,lt,ok⟩)

/-- The complete set of rigid-tail schemes is empty or a diagonal ray
    with a least reserve, for every raw lambda whose probe reaches a seed shape. -/
theorem spectrum (red : Steps (probe (.lam body)) normal) (shape : SeedShape 0 u v normal) :
    (∀ s t, ¬ HasType [] [] (.lam body) (.arr D (scheme ⟨s,t⟩))) ∨
    ∃ c, ∀ s t, HasType [] [] (.lam body) (.arr D (scheme ⟨s,t⟩)) ↔
      ∃ b, c ≤ b ∧ s = u+b ∧ t = v+b := by
  let accepts := fun s t => HasType [] [] (.lam body) (.arr D (scheme ⟨s,t⟩))
  by_cases h : ∃ s t, accepts s t
  · obtain ⟨s,t,typed⟩ := h
    obtain ⟨b,rfl,rfl⟩ := necessaryReserve typed red shape
    obtain ⟨c,first,least⟩ := leastMember
      (p := fun j => accepts (u+j) (v+j)) ⟨b,typed⟩
    refine .inr ⟨c,?_⟩
    intro s t
    constructor
    · intro hit
      obtain ⟨j,rfl,rfl⟩ := necessaryReserve hit red shape
      exact ⟨j,least j hit,rfl,rfl⟩
    · rintro ⟨j,ge,rfl,rfl⟩
      have next := addReserve first (j-c)
      have eq : c+(j-c) = j := by omega
      simpa only [Nat.add_assoc,eq] using next
  · exact .inl (fun s t hit => h ⟨s,t,hit⟩)

end Problem5.Work.Q104RigidReserve
