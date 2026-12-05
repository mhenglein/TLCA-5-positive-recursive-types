import Problem5.Work.Q039LinearExpansion
import Problem5.Work.Q057SimpleStream

namespace Problem5.Work.Q061AliasExpansion

open Omega Q013 Q039LinearExpansion

def alias (i : Nat) : Nat → Nat
  | 0 => i
  | j+1 => j

private theorem substVariables (b : Term) (r : Nat → Nat) (s : Nat → Term)
    (variables : ∀ i, s i = .var (r i)) : substTerm s b = renameTerm r b := by
  induction b generalizing r s with
  | var i => exact variables i
  | app _ _ f u => simp only [substTerm, renameTerm, f r s variables, u r s variables]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih (upRen r)
    intro i
    cases i with
    | zero => rfl
    | succ i => simp only [variables, renameTerm, upRen]

theorem contractAlias (b : Term) (i : Nat) : contract b (.var i) = renameTerm (alias i) b :=
  substVariables b _ _ (fun j => by cases j <;> rfl)

/-- Every occurrence refers back to the original declaration, including under fresh type binders. -/
theorem aliasExpansion (loc : g[i]? = some a) (ka : HasKind d a .star)
    (typed : HasType d g (contract b (.var i)) t) : HasType d g (redex b (.var i)) t := by
  have body := undoRen (g := a :: g) typed b (alias i) (contractAlias b i) (by
    intro j
    cases j with
    | zero => exact loc
    | succ => rfl)
  exact .app (.lam ka body) (.var loc ka)

/-- Depth counts the available term variables. The scope premise matters for an unused alias. -/
inductive AliasStep : Nat → Term → Term → Prop where
  | root : i < k → AliasStep k (redex b (.var i)) (contract b (.var i))
  | lam : AliasStep (k+1) b b' → AliasStep k (.lam b) (.lam b')
  | left : AliasStep k f f' → AliasStep k (.app f u) (.app f' u)
  | right : AliasStep k u u' → AliasStep k (.app f u) (.app f u')

theorem AliasStep.beta (s : AliasStep k m n) : Beta m n := by
  induction s with
  | root => exact .root
  | lam _ ih => exact .lam ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem AliasStep.size (s : AliasStep k m n) : nodes m = nodes n + 3 := by
  induction s with
  | root => simp [contractAlias, nodes, nodesRen]
  | lam _ ih => simp only [nodes]; omega
  | left _ ih => simp only [nodes]; omega
  | right _ ih => simp only [nodes]; omega

private theorem rebuild (s : AliasStep k m n) (within : k ≤ g.length) (ok : Q015Reduction.Good d g)
    (typed : HasType d g n t)
    (cong : (∀ b b', m = .lam b → n = .lam b' → AliasStep (k+1) b b' → HasType d g m t) ∧
      (∀ f f' u, m = .app f u → n = .app f' u → AliasStep k f f' → HasType d g m t) ∧
      (∀ f u u', m = .app f u → n = .app f u' → AliasStep k u u' → HasType d g m t)) :
    HasType d g m t := by
  cases s with
  | @root i _ _ lt =>
    have bound : i < g.length := by omega
    have loc : g[i]? = some g[i] := List.getElem?_eq_getElem bound
    exact aliasExpansion loc (ok _ _ loc) typed
  | lam sub => exact cong.1 _ _ rfl rfl sub
  | left sub => exact cong.2.1 _ _ _ rfl rfl sub
  | right sub => exact cong.2.2 _ _ _ rfl rfl sub

theorem contextExpansion (typed : HasType d g n t) (s : AliasStep k m n)
    (within : k ≤ g.length) (ok : Q015Reduction.Good d g) : HasType d g m t := by
  induction typed generalizing m k with
  | gen _ ih => exact .gen (ih s (by simpa) (Q015Reduction.genGoodFull ok _))
  | inst _ arg ih => exact .inst (ih s within ok) arg
  | conv _ eq kt ih => exact .conv (ih s within ok) eq kt
  | var loc kt =>
    apply rebuild s within ok (.var loc kt)
    exact ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
  | lam ka body ih =>
    apply rebuild s within ok (.lam ka body)
    refine ⟨?_,by intros; contradiction,by intros; contradiction⟩
    rintro b b' rfl e st
    cases e
    exact .lam ka (ih st (by simpa) (Q015Reduction.goodConsFull ka ok))
  | app fn arg ihf ihu =>
    apply rebuild s within ok (.app fn arg)
    refine ⟨by intros; contradiction,?_,?_⟩
    · rintro f f' u rfl e st
      cases e
      exact .app (ihf st within ok) arg
    · rintro f u u' rfl e st
      cases e
      exact .app fn (ihu st within ok)

theorem contextIff (s : AliasStep k m n) (within : k ≤ g.length) (ok : Q015Reduction.Good d g) :
    HasType d g m t ↔ HasType d g n t :=
  ⟨fun h => Q015Reduction.subjectReduction h ok s.beta,fun h => contextExpansion h s within ok⟩

theorem typableIff (s : AliasStep k m n) : Omega.Typable m ↔ Omega.Typable n := by
  refine ⟨Q015Reduction.typableSubjectReduction s.beta,?_⟩
  rintro ⟨d,g,t,_,ht⟩
  let len := max k g.length
  obtain ⟨u,small⟩ := bottomAt (n := len) ht (Nat.le_max_right ..)
  have good : Q015Reduction.Good [] (List.replicate len Q025UniversalDomains.bottom) := by
    intro i a loc
    have mem := List.mem_of_getElem? loc
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    exact Q025UniversalDomains.bottomKind
  exact ⟨[], _, u, (by intro a mem; obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem; exact Q025UniversalDomains.bottomKind),
    contextExpansion small s (by simpa only [List.length_replicate] using Nat.le_max_left k g.length) good⟩

private theorem inContext (c : Context) (hi : i < k) :
    AliasStep k (c.fill (redex b (.var i))) (c.fill (contract b (.var i))) := by
  induction c generalizing k with
  | hole => exact .root hi
  | lam _ ih => exact .lam (ih (by omega))
  | left _ _ ih => exact .left (ih hi)
  | right _ _ ih => exact .right (ih hi)

/-- Even a proper erased site under a lambda cannot have a single variable as its argument. -/
theorem minimalNoAlias (c : Context) (b : Term) (i : Nat) : ¬ Minimal (c.fill (redex b (.var i))) := by
  intro least
  have s := inContext (b := b) c (Nat.lt_succ_self i)
  obtain ⟨g,t,good,h⟩ := least.1.1
  have small : Separates (c.fill (contract b (.var i))) :=
    ⟨⟨g,t,good,Source.reduction h s.beta⟩, fun ht => least.1.2 ((typableIff s).mpr ht)⟩
  have := least.2 _ small
  have := s.size
  omega

/-- A finite sequence may mix aliases with Q039's linear or uniformly safe erased steps. -/
inductive Path : Term → Term → Prop where
  | refl : Path m m
  | next : (AliasStep 0 m u ∨ Q039LinearExpansion.Step m u) → Path u n → Path m n

theorem fixedStreamPath (d : Q014Translation.SimpleTy) (steps : Path h v) (normal : Q029NormalSpine.Normal v)
    (hp : Positive.HasType [] h (.arr (.arr (Q014Translation.streamCode d) (Q014Translation.streamCode d)) a)) :
    ∃ t, HasType [] [] h (.arr (Q057SimpleStream.selector d) t) ∧
      HasType [] [] (.app h Term.kestrel) t := by
  have k : HasType [] [] Term.kestrel (Q057SimpleStream.selector d) := Q043ConsumerSets.embed (Q057SimpleStream.kSelector d)
  induction steps with
  | refl =>
    obtain ⟨t,_,op,_⟩ := Q057SimpleStream.normalClient d normal hp
    exact ⟨_,Q043ConsumerSets.embed op,.app (Q043ConsumerSets.embed op) k⟩
  | next first _ ih =>
    have beta := first.elim AliasStep.beta Q039LinearExpansion.Step.beta
    obtain ⟨t,op,_⟩ := ih normal (Source.reduction hp beta)
    have back := first.elim (fun s => contextExpansion op s (by simp) (by intro i a e; simp at e))
      (fun s => compatibleExpansion op s)
    exact ⟨t,back,.app back k⟩

namespace Control

/-- λk.(λp x.p (p x)) k duplicates the alias in its only contracted site. -/
def twice : Term := .lam (.app Term.two (.var 0))

theorem nonlinear : AliasStep 0 twice Term.two ∧
    Q031FixedObserver.occurrences 0 (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) = 2 :=
  ⟨.lam (.root (by decide)),rfl⟩

theorem accepts : ∃ t, HasType [] [] twice (.arr (Q057SimpleStream.selector (.atom 0)) t) ∧
    HasType [] [] (.app twice Term.kestrel) t := by
  apply fixedStreamPath (.atom 0) (a := .arr Q049KCycle.stream Q049KCycle.stream)
    (.next (.inl nonlinear.1) .refl) (by simp [Term.two,Q029NormalSpine.Normal])
  exact .lam rfl (.app (.lam rfl (.lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))))
    (.var rfl rfl))

end Control

end Problem5.Work.Q061AliasExpansion
