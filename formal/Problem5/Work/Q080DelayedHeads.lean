import Problem5.Work.Q080DelayedOriginal
import Problem5.Work.Q078UnaryPackage

namespace Problem5.Work.Q080DelayedHeads

open Omega Q043ConsumerSets Q048OpenTails Q071ProducerEdges
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex)
open Q072CanonicalCut (Laws)
open Q078IdentityTyping (PackageCaller firstInputOfSelected identityScheme identityCaller identityAtScheme)
open Q080DelayedTyping (Route)
open Q080DelayedOriginal (PathAt supplierLaws delayedOriginal)

/-- Outside-in form of the repository's iterated lambda. -/
def leading : Nat → Term → Term
  | 0, b => b
  | k+1, b => .lam (leading k b)

theorem leadingNest (n : Nat) (b : Term) : leading n b = Q016Identity.nest n b := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.lam ih

theorem leading_eq_closeTerm (k : Nat) (b : Term) : leading k b = Q001Basis.closeTerm k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have commute (n : Nat) (m : Term) : leading n (.lam m) = .lam (leading n m) := by
      induction n with
      | zero => rfl
      | succ _ hi => exact congrArg Term.lam hi
    exact (commute k b).symm.trans (ih (.lam b))

/-- The indicated variable occurs as the head with zero or more operands. -/
inductive Head (i : Nat) : Term → Prop where
  | var : Head i (.var i)
  | app : Head i f → Head i (.app f u)

private theorem headSelected (head : Head i b) (laws : Laws edge prod use g b l)
    (loc : g[i]? = some q) (rules : Split edge prod use S L) (sel : S (l .result)) : S q := by
  induction head with
  | var => exact Option.some.inj (laws.symm.trans loc) ▸ sel
  | app _ ih => exact ih laws.2.2.1 (rules.called laws.1)

private theorem underLeading (k i : Nat) (head : Head (i+k) b) {l : Site (leading k b) → V}
    (laws : Laws edge prod use g (leading k b) l)
    (loc : g[i]? = some q) (rules : Split edge prod use S L) (sel : S (l .result)) : S q := by
  induction k generalizing g i with
  | zero => exact headSelected head laws loc rules sel
  | succ k ih =>
    apply ih (i+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using head)
      laws.2.2 (by exact loc) (rules.body laws.1 sel laws.2.1)

/-- For any leading binder that heads the neutral body, the literal incidence laws alone
    give the entire delayed route. This also covers later formal parameters after that binder. -/
theorem headRoute (before after : Nat) (head : Head after b) {l : Site (leading before (.lam (leading after b))) → V}
    (laws : Laws edge prod use g (leading before (.lam (leading after b))) l)
    (det : FunctionalOn edge prod) :
    Route edge prod use before (l .result) := by
  induction before generalizing g with
  | zero =>
    apply Route.last
    intro S L rules sel
    apply firstInputOfSelected laws.1 laws.2.1 det _ rules sel
    intro S' L' r selected
    exact underLeading after 0 (by simpa using head) laws.2.2 rfl r (r.body laws.1 selected laws.2.1)
  | succ n ih => exact .prior laws.1 laws.2.1 (ih laws.2.2)

/-- Once the actual supplier has its delayed declaration, the principal graph premise
    follows from the position of its head variable. -/
theorem headOriginal (c : Context) (before after : Nat) (head : Head after b)
    (pos : Positive.HasType [] (c.fill (redex client (leading before (.lam (leading after b))))) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex client (leading before (.lam (leading after b))))))
    (needed : Q071Principal.Selected _ (Q076Contraction.operand c client (leading before (.lam (leading after b)))))
    (scheme : PackageCaller t)
    (value : ∀ {d g}, SystemF d g (leading before (.lam (leading after b))) (prefixTy before t)) :
    ∃ out, Proper [] out ∧ SystemF [] [] (c.fill (redex client (leading before (.lam (leading after b))))) out := by
  apply delayedOriginal c pos two needed scheme value
  obtain ⟨g,laws⟩ := supplierLaws c pos
  exact headRoute before after head laws (fun made => Q071Principal.deterministic _ made.1)

/-- Prepend arbitrarily many ignored binders to any uniformly typed literal supplier. -/
theorem ignoredPrefix (k : Nat) (value : ∀ {d g}, SystemF d g u t) (closed : t.rename Nat.succ = t) :
    SystemF d g (leading k u) (prefixTy k t) := by
  induction k generalizing g d with
  | zero => exact value
  | succ k ih =>
    apply SystemF.gen
    apply SystemF.lam (.var rfl)
    simpa only [prefixRen,closed] using ih (d := .star :: d) (g := Ty.var 0 :: g.map (Ty.rename Nat.succ))

/-- Includes λa b.b at k=1 and every last projection at larger delays. -/
theorem projectionOriginal (c : Context) (k : Nat)
    (pos : Positive.HasType [] (c.fill (redex b (leading k Term.identity))) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b (leading k Term.identity))))
    (needed : Q071Principal.Selected _ (Q076Contraction.operand c b (leading k Term.identity))) :
    ∃ t, Proper [] t ∧ SystemF [] [] (c.fill (redex b (leading k Term.identity))) t :=
  headOriginal (b := .var 0) c k 0 .var pos two needed identityCaller
    (ignoredPrefix k identityAtScheme identityCaller.stable)

/-- λa b.b a uses the earlier arbitrary argument as a value. -/
def forward : Term := .lam (.lam (.app (.var 0) (.var 1)))

theorem forwardScheme : SystemF d g forward (prefixTy 1 (Q078UnaryPackage.scheme 1 1)) := by
  apply SystemF.gen
  apply SystemF.lam (.var rfl)
  change SystemF _ _ _ (Q078UnaryPackage.scheme 1 1)
  apply SystemF.gen
  apply SystemF.lam (properPrefix 1 (.var rfl))
  refine SystemF.app (a := Ty.var 1) ?_ (.var rfl (.var rfl))
  exact SystemF.inst (a := Ty.var 1) (b := .arr (.var 0) (.var 1))
    (.var rfl (properPrefix 1 (.var rfl))) (.var rfl)

theorem forwardOriginal (c : Context) (pos : Positive.HasType [] (c.fill (redex b forward)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b forward)))
    (needed : Q071Principal.Selected _ (Q076Contraction.operand c b forward)) :
    ∃ t, Proper [] t ∧ SystemF [] [] (c.fill (redex b forward)) t :=
  headOriginal (b := .app (.var 0) (.var 1)) c 1 0 (.app .var) pos two needed
    (Q078UnaryPackage.packageCaller 1 1) forwardScheme

end Problem5.Work.Q080DelayedHeads
