import Problem5.Work.Q075Origin
import Problem5.Work.Q048OpenTails

namespace Problem5.Work.Q081QuietBody

open Omega
open Q038SourceSemantics (Site)
open Q043ConsumerSets (Proper SystemF)
open Q062PrincipalGraph (Occ RawBounded RawScope embedSite)
open Q071Principal (Literal vertex Selected)
open Q006Confluence (tySR tyRS tyIdentity)
open Q075Origin (pending)
open Q048OpenTails (prefixTy properPrefix)
open Q025UniversalDomains (bottom)

/-! ### A type-level spine process

`Q075OriginTrees` records a finite tree for every syntactic producer and
consumes a list of finite trees.  The relation below is the same process at
the System F type level.  Its two non-arrow steps are deliberately explicit:
`bottom` accepts any proper argument and stays bottom, while a `D`-prefix
accepts at most `D` proper arguments and exposes the shorter prefix.
-/

inductive StepTy (R : Ty) : Ty → Ty → Ty → Prop where
  | arrow : StepTy R (.arr a b) a b
  | bottom : StepTy R bottom a bottom
  | pref : StepTy R (prefixTy (n + 1) R) a (prefixTy n R)

inductive ConsumeTy (R : Ty) : Ty → List Ty → Ty → Prop where
  | done : ConsumeTy R t [] t
  | more : StepTy R t a t' → ConsumeTy R t' rest out →
      ConsumeTy R t (a :: rest) out

theorem properBottom : Proper d bottom := by
  exact .all (.var rfl)

theorem stepTyping {d : List Kind} {g : List Ty} {R t a t' : Ty}
    {f u : Term}
    (hf : SystemF d g f t) (hu : SystemF d g u a) (pa : Proper d a)
    (step : StepTy R t a t') : SystemF d g (.app f u) t' := by
  cases step with
  | arrow => exact .app hf hu
  | bottom =>
      exact .app (.inst hf (.arr pa properBottom)) hu
  | pref =>
      simpa [prefixTy, instantiate, Ty.subst, liftSub, tySR, tyRS, tyIdentity] using
        (SystemF.app (SystemF.inst hf pa) hu)

theorem stepProper {d : List Kind} {R t a t' : Ty}
    (pr : Proper d t) (prR : Proper d R) (step : StepTy R t a t') :
    Proper d t' := by
  cases step with
  | arrow =>
      cases pr with
      | arr _ out => exact out
  | bottom => exact properBottom
  | pref => exact properPrefix _ prR

private theorem bottomConsumes (R : Ty) (args : List Ty)
    (proper : ∀ a, a ∈ args → Proper d a) :
    ConsumeTy R bottom args bottom := by
  induction args with
  | nil => exact .done
  | cons a args ih =>
      exact .more .bottom (ih (fun b hb => proper b (by simp [hb])))

private theorem prefixConsumes (R : Ty) (n : Nat) (args : List Ty)
    (bound : args.length ≤ n)
    (proper : ∀ a, a ∈ args → Proper d a) :
    ConsumeTy R (prefixTy n R) args (prefixTy (n - args.length) R) := by
  induction n generalizing args with
  | zero =>
      have : args = [] := by
        cases args with
        | nil => rfl
        | cons a args => simp at bound
      subst this
      exact .done
  | succ n ih =>
      cases args with
      | nil => exact .done
      | cons a args =>
          have tailBound : args.length ≤ n := by simpa using bound
          have tailProper : ∀ b, b ∈ args → Proper d b := by
            intro b hb
            exact proper b (by simp [hb])
          have tail := ih args tailBound tailProper
          simpa [Nat.succ_sub_succ_eq_sub] using
            (ConsumeTy.more (R := R) (t' := prefixTy n R) .pref tail)

/-! `QuietContext` is the only environment assumption needed by the
    structural synthesis.  Every raw binder has a proper type.  A binder that
    is selected by a pending call is restricted to the two types with a
    finite spine: bottom and the distinguished prefix.  Unselected binders
    may retain any proper type, including the exact type of an arbitrary
    non-normal argument.
-/

def QuietContext (M : Term) (ss : List (Site M)) (d : List Kind)
    (g : List Ty) (D : Nat) (R : Ty) : Prop :=
  ∀ (i : Nat) (s : Site M), ss[i]? = some s →
    ∃ t, g[i]? = some t ∧ Proper d t ∧
      (Selected M (vertex (Literal M) s) →
        t = bottom ∨ t = prefixTy D R)

theorem extendContext {M : Term} {ss : List (Site M)} {d : List Kind}
    {g : List Ty} {D : Nat} {R : Ty} {s : Site M} {a : Ty}
    (ctx : QuietContext M ss d g D R) (pa : Proper d a)
    (capacity : Selected M (vertex (Literal M) s) →
      a = bottom ∨ a = prefixTy D R) :
    QuietContext M (s :: ss) d (a :: g) D R := by
  intro i q loc
  cases i with
  | zero =>
      cases loc
      exact ⟨a, rfl, pa, capacity⟩
  | succ i =>
      exact ctx i q loc

theorem extendBottom {M : Term} {ss : List (Site M)} {d : List Kind}
    {g : List Ty} {D : Nat} {R : Ty} {s : Site M}
    (ctx : QuietContext M ss d g D R) :
    QuietContext M (s :: ss) d (bottom :: g) D R := by
  exact extendContext ctx properBottom (fun _ => Or.inl rfl)

theorem pendingSelected {M : Term} {m : Term} (p : Occ M m)
    (live : 0 < pending p) :
    Selected M (vertex (Literal M) (embedSite p .result)) := by
  induction p with
  | here | arg => contradiction
  | fn p => exact .call ⟨_, _, p, rfl⟩
  | body p ih =>
      have prev : 0 < pending p := by
        change 0 < (pending p).pred at live
        simp only [Nat.pred_eq_sub_one] at live
        omega
      exact .result (ih prev)
        ⟨_, ⟨_, p, rfl⟩, rfl⟩
        (.site (Q062PrincipalGraph.liftArrowAt p .lam))

/-! The result carries both a proper System F type and a proof that this type
    consumes the pending stack.  `argProper` is kept separate so that the
    process can be replayed by `stepTyping` without guessing properties of
    types synthesized by a caller.
-/

theorem synthAt
    {M : Term} {d : List Kind} {D : Nat} {R : Ty} {m : Term}
    (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (q : Occ M (.lam b)), 0 < pending q →
      ¬ Selected M (vertex (Literal M) (embedSite q .binder)))
    (pendingBound : ∀ {u} (q : Occ M u), pending q ≤ D)
    (properR : Proper d R)
    (p : Occ M m) {ss : List (Site M)} {g : List Ty}
    (scope : RawScope M p ss) (ctx : QuietContext M ss d g D R)
    (args : List Ty) (count : args.length = pending p)
    (argProper : ∀ a, a ∈ args → Proper d a) :
    ∃ t, Proper d t ∧ SystemF d g m t ∧
      ∃ out, ConsumeTy R t args out := by
  induction m generalizing ss g args with
  | var i =>
      obtain ⟨s, loc⟩ := Q062PrincipalGraph.rawScopeVarLookup bounded scope
      obtain ⟨t, found, pt, capacity⟩ := ctx i s loc
      refine ⟨t, pt, .var found pt, ?_⟩
      cases args with
      | nil =>
          exact ⟨t, .done⟩
      | cons a rest =>
          have live : 0 < pending p := by
            rw [← count]
            simp
          have selected : Selected M (vertex (Literal M) s) := by
            have sel := pendingSelected p live
            have same : vertex (Literal M) (embedSite p .result) =
                vertex (Literal M) s :=
              Quotient.sound (Q071Principal.Same.binder
                ⟨i, p, ss, scope, loc, rfl⟩)
            exact same ▸ sel
          obtain (rfl | rfl) := capacity selected
          · exact ⟨bottom, bottomConsumes R (a :: rest) argProper⟩
          · have bound : (a :: rest).length ≤ D := by
              simpa [count] using pendingBound p
            exact ⟨prefixTy (D - (a :: rest).length) R,
              prefixConsumes R D (a :: rest) bound argProper⟩
  | app f u ihf ihu =>
      obtain ⟨a, pa, typedArg, consumeArg⟩ :=
        ihu (.arg p) (.arg scope) ctx [] (by simp [pending])
          (by simp)
      obtain ⟨t, pt, typedFn, consumeFn⟩ :=
        ihf (.fn p) (.fn scope) ctx (a :: args)
          (by simp [pending, count])
          (fun b hb => by
            cases hb with
            | head => exact pa
            | tail _ hb => exact argProper b hb)
      obtain ⟨out, consumeFn⟩ := consumeFn
      cases consumeFn with
      | more step tail =>
          exact ⟨_, stepProper pt properR step,
            stepTyping typedFn typedArg pa step, ⟨_, tail⟩⟩
  | lam b ih =>
      cases args with
      | nil =>
          have pzero : pending p = 0 := by
            have count' : (0 : Nat) = pending p := by simpa using count
            omega
          have bodyCount : (0 : Nat) = pending (.body p) := by
            simp [pending, pzero]
          obtain ⟨t, pt, typedBody, consumeBody⟩ :=
            ih (.body p) (.body scope)
              (extendBottom ctx (s := embedSite p .binder)) []
              bodyCount (by simp)
          obtain ⟨out, _consumeBody⟩ := consumeBody
          exact ⟨.arr bottom t, .arr properBottom pt,
            .lam properBottom typedBody, ⟨_, .done⟩⟩
      | cons a rest =>
          have live : 0 < pending p := by
            rw [← count]
            simp
          have pa : Proper d a := argProper a (by simp)
          have tailProper : ∀ c, c ∈ rest → Proper d c := by
            intro c hc
            exact argProper c (by simp [hc])
          have bodyCount : rest.length = pending (.body p) := by
            have count' : rest.length + 1 = pending p := by
              simpa using count
            simp only [pending, Nat.pred_eq_sub_one]
            omega
          obtain ⟨t, pt, typedBody, consumeBody⟩ :=
            ih (.body p) (.body scope)
              (extendContext ctx pa (fun selected => (quiet p live selected).elim)
                (s := embedSite p .binder)) rest
              bodyCount tailProper
          obtain ⟨out, consumeBody⟩ := consumeBody
          exact ⟨.arr a t, .arr pa pt, .lam pa typedBody,
            ⟨_, .more .arrow consumeBody⟩⟩

/-! Closed-root convenience form.  It is useful to clients that already know
    the root environment is empty; arbitrary open leading formals use
    `synthAt` directly with their `QuietContext` instance.
-/

theorem synthClosed
    {M : Term} {d : List Kind} {D : Nat} {R : Ty}
    (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (q : Occ M (.lam b)), 0 < pending q →
      ¬ Selected M (vertex (Literal M) (embedSite q .binder)))
    (pendingBound : ∀ {u} (q : Occ M u), pending q ≤ D)
    (properR : Proper d R)
    (empty : QuietContext M [] d [] D R) :
    ∃ t, Proper d t ∧ SystemF d [] M t := by
  obtain ⟨t, pt, typed, _⟩ := synthAt bounded quiet pendingBound properR
    (.here : Occ M M) .root empty [] (by rfl) (by simp)
  exact ⟨t, pt, typed⟩

end Problem5.Work.Q081QuietBody
