import Problem5.Omega

namespace Problem5.Work.Q004

/-- Finite target types using arrows and the closed System F type ∀X.X. -/
inductive FType where
  | bot
  | arr (dom cod : FType)
  deriving DecidableEq, Repr

def FType.type : FType → Omega.Ty
  | .bot => .all .star (.var 0)
  | .arr a b => .arr a.type b.type

private theorem proper (a : FType) : Omega.HasKind d a.type .star := by
  induction a with
  | bot => exact .all (.var rfl)
  | arr _ _ left right => exact .arr left right

/-- A certificate assigns finite types to the *literal* variable, lambda and
    application nodes. A variable declared ∀X.X may be instantiated at its occurrence. -/
inductive Certificate where
  | var (index : Nat) (atType : FType)
  | lam (input : FType) (body : Certificate)
  | app (result : FType) (fn arg : Certificate)
  deriving Repr

def Certificate.term : Certificate → Term
  | .var i _ => .var i
  | .lam _ m => .lam m.term
  | .app _ f u => .app f.term u.term

def Certificate.result : Certificate → FType
  | .var _ a => a
  | .lam d m => .arr d m.result
  | .app a _ _ => a

def Certificate.accept (g : List FType) : Certificate → Bool
  | .var i a => decide (g[i]? = some a ∨ g[i]? = some .bot)
  | .lam d m => m.accept (d :: g)
  | .app a f u => f.accept g && u.accept g && decide (f.result = .arr u.result a)

/-- The checker is sound using only System F instantiation at kind *. -/
theorem certificateSound (c : Certificate) (h : c.accept g = true) :
    Omega.HasType d (g.map FType.type) c.term c.result.type := by
  induction c generalizing g with
  | var i a =>
    change Omega.HasType d (g.map FType.type) (.var i) a.type
    change decide (_ ∨ _) = true at h
    rcases of_decide_eq_true h with found | found
    · exact .var (by simp [found]) (proper a)
    · have hv : Omega.HasType d (g.map FType.type) (.var i) FType.bot.type :=
        .var (by simp [found]) (proper .bot)
      exact .inst hv (proper a)
  | lam a m ih => exact .lam (proper a) (ih h)
  | app a f u left right =>
    simp only [Certificate.accept, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hu⟩, eq⟩ := h
    have fn := left hf
    rw [eq] at fn
    exact .app fn (right hu)

theorem closedCertificate (c : Certificate) (same : c.term = m) (h : c.accept [] = true) :
    Omega.Typable m := by
  subst m
  exact ⟨[], [], _, by simp, certificateSound (d := []) c h⟩

end Problem5.Work.Q004
