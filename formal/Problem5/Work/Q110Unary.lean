import Problem5.Work.Q001Basis
import Problem5.Work.Q012

namespace Problem5.Work.Q110Unary
open Omega

/-- Information retained about a synthesized type. Plain permits any type. -/
inductive Role where
  | plain
  | uniform
  | shared (result : Role)
  deriving DecidableEq, Repr

/-- Roles describe existing operations on the original pure term. -/
inductive Derive : List Role → Term → Role → Prop where
  | var : Γ[i]? = some r → Derive Γ (.var i) r
  | lam : Derive (.uniform :: Γ) m r → Derive Γ (.lam m) .plain
  | uniform : Derive (.plain :: Γ) m r → Derive Γ (.lam m) .uniform
  | shared : Derive (.uniform :: Γ) m r → Derive Γ (.lam m) (.shared r)
  | call : Derive Γ f .uniform → Derive Γ u r → Derive Γ (.app f u) .plain
  | feed : Derive Γ f (.shared r) → Derive Γ u .uniform → Derive Γ (.app f u) r
  | bind : Derive Γ u s → Derive (s :: Γ) m r → Derive Γ (.app (.lam m) u) r

private abbrev K : Kind := .arr .star .star
private abbrev U (b : Ty) := Ty.all .star (.arr (.var 0) b)
private abbrev G (t : Ty) := U (.app (t.rename Nat.succ) (.var 0))

private def Fits : Role → Ty → Prop
  | .plain, _ => True
  | .uniform, a => ∃ b, a = U b
  | .shared r, a => ∃ b, a = .all K (.arr (G (.var 0)) b) ∧ Fits r b

private theorem ren (h : Fits r a) (ρ : Nat → Nat) : Fits r (a.rename ρ) := by
  induction r generalizing a ρ with
  | plain => trivial
  | uniform =>
    obtain ⟨b,rfl⟩ := h
    exact ⟨_,rfl⟩
  | shared r ih =>
    obtain ⟨b,rfl,hb⟩ := h
    exact ⟨_,rfl,ih hb (upRen ρ)⟩

private theorem sub (h : Fits r a) (σ : Nat → Ty) : Fits r (a.subst σ) := by
  induction r generalizing a σ with
  | plain => trivial
  | uniform =>
    obtain ⟨b,rfl⟩ := h
    exact ⟨_,rfl⟩
  | shared r ih =>
    obtain ⟨b,rfl,hb⟩ := h
    exact ⟨_,rfl,ih hb (liftSub σ)⟩

private def Env (d : List Kind) (g : List Ty) (Γ : List Role) :=
  ∀ (i : Nat) r, Γ[i]? = some r → ∃ a, g[i]? = some a ∧ HasKind d a .star ∧ Fits r a

private theorem extend (ok : Env d g Γ) (ka : HasKind d a .star) (ha : Fits r a) :
    Env d (a :: g) (r :: Γ) := by
  intro i s e
  cases i with
  | zero =>
    have eq : r = s := Option.some.inj e
    exact ⟨a,rfl,ka,eq ▸ ha⟩
  | succ i => exact ok i s e

private theorem shift (ok : Env d g Γ) (k : Kind) :
    Env (k :: d) (g.map (Ty.rename Nat.succ)) Γ := by
  intro i r e
  obtain ⟨a,atI,ka,ha⟩ := ok i r e
  exact ⟨_,by simp [atI],Q001Basis.kindRen ka (fun _ _ h => h),ren ha Nat.succ⟩

/-- Abstract the actual result expression, even if it mentions the new X. -/
private theorem convert (h : HasType d g m (U b)) :
    HasType d g m (G (.abs .star b)) := by
  have kb : HasKind (.star :: d) b .star := by
    cases Q012.resultKind h with
    | all ha => cases ha with | arr _ hb => exact hb
  have kt : HasKind (.star :: d) ((Ty.abs .star b).rename Nat.succ) K :=
    Q001Basis.kindRen (.abs kb) (fun _ _ e => e)
  have e : instantiate (b.rename (upRen Nat.succ)) (.var 0) = b := by
    unfold instantiate
    rw [Q006Confluence.tySR]
    refine Eq.trans ?_ (Q006Confluence.tyIdentity b)
    congr 1
    funext i
    cases i <;> rfl
  have c : Conv (.app ((Ty.abs .star b).rename Nat.succ) (.var 0)) b :=
    by have step := Conv.beta (k := .star) (b := b.rename (upRen Nat.succ)) (a := .var 0)
       rw [e] at step
       exact step
  exact .conv h (.all (.arr .refl c.sym)) (.all (.arr (.var rfl) (.app kt (.var rfl))))

private theorem realize (h : Derive Γ m r) (ok : Env d g Γ) :
    ∃ a, HasType d g m a ∧ Fits r a := by
  induction h generalizing d g with
  | var e =>
    obtain ⟨a,atI,k,t⟩ := ok _ _ e
    exact ⟨_,.var atI k,t⟩
  | lam _ ih =>
    have k : HasKind d (U (.var 0)) .star := .all (.arr (.var rfl) (.var rfl))
    obtain ⟨_,t,_⟩ := ih (extend ok k ⟨_,rfl⟩)
    exact ⟨_,.lam k t,True.intro⟩
  | uniform _ ih =>
    have k : HasKind (.star :: d) (.var 0) .star := .var rfl
    obtain ⟨_,t,_⟩ := ih (extend (shift ok .star) k True.intro)
    exact ⟨_,.gen (.lam k t),⟨_,rfl⟩⟩
  | shared _ ih =>
    have k : HasKind (K :: d) (G (.var 0)) .star :=
      .all (.arr (.var rfl) (.app (.var rfl) (.var rfl)))
    obtain ⟨_,t,b⟩ := ih (extend (shift ok K) k ⟨_,rfl⟩)
    exact ⟨_,.gen (.lam k t),⟨_,rfl,b⟩⟩
  | call _ _ left right =>
    obtain ⟨_,f,⟨_,rfl⟩⟩ := left ok
    obtain ⟨_,u,_⟩ := right ok
    exact ⟨_,.app (f.inst (Q012.resultKind u)) u,True.intro⟩
  | feed _ _ left right =>
    obtain ⟨_,f,⟨_,rfl,b⟩⟩ := left ok
    obtain ⟨_,u,⟨_,rfl⟩⟩ := right ok
    have k := Q012.resultKind u
    cases k with
    | all ha =>
      cases ha with
      | arr _ kb =>
        exact ⟨_,.app (f.inst (.abs kb)) (convert u),sub b _⟩
  | bind _ _ arg body =>
    obtain ⟨_,u,a⟩ := arg ok
    have k := Q012.resultKind u
    obtain ⟨_,t,b⟩ := body (extend ok k a)
    exact ⟨_,.app (.lam k t) u,b⟩

/-- The raw subject is unchanged, including every redex. -/
theorem sound (h : Derive [] m r) : Typable m := by
  obtain ⟨a,t,_⟩ := realize h (d := []) (g := []) (by intro i r e; simp at e)
  exact ⟨[],[],a,by simp,t⟩

end Problem5.Work.Q110Unary
