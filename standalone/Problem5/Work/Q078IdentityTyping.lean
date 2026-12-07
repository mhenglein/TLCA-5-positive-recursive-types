import Problem5.Work.Q080DelayedTyping

namespace Problem5.Work.Q078IdentityTyping

open Omega Q043ConsumerSets Q048OpenTails Q062OneConflict Q071ProducerEdges
open Q013 (renameTerm)
open Q062SpineReplay (apps liftGen spineReplay)

abbrev PackageCaller := Q078PackageInterface.PackageCaller
abbrev FirstInput {V : Type} (edge : V → V → V → Prop) (prod use : V → Prop) (q : V) :=
  Q078PackageInterface.FirstInput edge prod use q

/-- Ordinary incidence at all nodes except a supplied lambda, whose binder keeps one closed scheme. -/
inductive Marked {V : Type} (edge : V → V → V → Prop) (prod use : V → Prop) :
    List V → Term → V → Prop where
  | var : g[i]? = some v → Marked edge prod use g (.var i) v
  | lam : prod v → edge v a b → Marked edge prod use (a::g) m b →
      Marked edge prod use g (.lam m) v
  | app : use v → edge v a b → Marked edge prod use g f v → Marked edge prod use g u a →
      Marked edge prod use g (.app f u) b
  | supply : PackageCaller t → (∀ {d g}, SystemF d g u t) → FirstInput edge prod use q →
      Marked edge prod use (q::g) m v → Marked edge prod use g (.app (.lam m) u) v

abbrev identityScheme := Ty.all .star (.arr (.var 0) (.var 0))

theorem identityCaller : PackageCaller identityScheme :=
  ⟨rfl,.all (.arr (.var rfl) (.var rfl)),fun hf hu => ⟨_,.app (.inst hf (properPackage _)) hu⟩⟩

theorem identityAtScheme : SystemF d g Term.identity identityScheme :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

/-- To verify a supplier's graph premise, it suffices to propagate selection to
    its declared domain. The split gives both bounds and functionality covers every call. -/
theorem firstInputOfSelected (made : prod q) (decl : edge q a b) (det : FunctionalOn edge prod)
    (selectedInput : ∀ {S L}, Split edge prod use S L → S q → S a) :
    FirstInput edge prod use q := by
  intro S L rules selected
  have yes := selectedInput rules selected
  have bounds := rules.input made selected decl yes
  refine ⟨bounds.1,?_⟩
  intro i o call
  obtain ⟨rfl,_⟩ := det made call decl
  exact ⟨yes,bounds.2⟩

theorem diagonalInput (made : prod q) (diagonal : edge q a a) (det : FunctionalOn edge prod) :
    FirstInput edge prod use q := by
  intro S L rules yes
  exact firstInputOfSelected made diagonal det (fun r h => r.body made h diagonal) rules yes

/-- An immediate supplier is the zero-delay instance of the general consumer. -/
private theorem immediate (h : Marked e p u g m v) : Q080DelayedTyping.Marked e p u g m v := by
  induction h with
  | var loc => exact .var loc
  | lam made edge _ ih => exact .lam made edge ih
  | app used edge _ _ fn arg => exact .app used edge fn arg
  | supply scheme value first _ ih => exact .supply (k := 0) scheme value (.last first) ih

theorem typing (source : Marked edges prod use g m v) (determ : FunctionalOn edges prod)
    (rules : Split edges prod use S L) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t :=
  Q080DelayedTyping.typing (immediate source) determ rules

end Problem5.Work.Q078IdentityTyping
