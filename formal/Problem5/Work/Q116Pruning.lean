import Problem5.Work.Q110Identity

namespace Problem5.Work.Q116Pruning

/-- Delete a single application by retaining its function or its argument. -/
inductive Drop : Term → Term → Prop where
  | left : Drop (.app f u) f
  | right : Drop (.app f u) u
  | under : Drop b b' → Drop (.lam b) (.lam b')
  | fn : Drop f f' → Drop (.app f u) (.app f' u)
  | arg : Drop u u' → Drop (.app f u) (.app f u')

/-- Zero or more deletions, allowed at any depth. -/
inductive Reach (m : Term) : Term → Prop where
  | refl : Reach m m
  | step : Reach m a → Drop a b → Reach m b

/-- All subtrees retained by independently keeping or deleting each application. -/
def terms : Term → List Term
  | .var i => [.var i]
  | .lam b => (terms b).map Term.lam
  | .app f u =>
    let fs := terms f
    let us := terms u
    (fs ++ us ++ fs.flatMap (fun l => us.map (Term.app l))).eraseDups

private theorem appMem : m ∈ terms (.app f u) ↔
    m ∈ terms f ∨ m ∈ terms u ∨ ∃ l ∈ terms f, ∃ r ∈ terms u, Term.app l r = m := by
  simp [terms, List.mem_eraseDups]

private theorem containsSelf (m : Term) : m ∈ terms m := by
  induction m with
  | var i => simp [terms]
  | lam b hb => exact List.mem_map.mpr ⟨b, hb, rfl⟩
  | app f u hf hu => exact appMem.mpr (Or.inr (Or.inr ⟨f,hf,u,hu,rfl⟩))

private theorem appMono (hf : ∀ t ∈ terms f', t ∈ terms f)
    (hu : ∀ t ∈ terms u', t ∈ terms u) (member : t ∈ terms (.app f' u')) :
    t ∈ terms (.app f u) := by
  apply appMem.mpr
  rcases appMem.mp member with l | r | ⟨x,hx,y,hy,eq⟩
  · exact Or.inl (hf _ l)
  · exact Or.inr (Or.inl (hu _ r))
  · exact Or.inr (Or.inr ⟨x,hf _ hx,y,hu _ hy,eq⟩)

private theorem dropSub (step : Drop a b) (member : t ∈ terms b) : t ∈ terms a := by
  induction step generalizing t with
  | left => exact appMem.mpr (Or.inl member)
  | right => exact appMem.mpr (Or.inr (Or.inl member))
  | under _ ih =>
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨b,ih hb,rfl⟩
  | fn _ ih => exact appMono (fun _ h => ih h) (fun _ h => h) member
  | arg _ ih => exact appMono (fun _ h => h) (fun _ h => ih h) member

/-- Each sequence of application deletions occurs in the list. -/
theorem covers (steps : Reach m n) : n ∈ terms m := by
  have sub : ∀ t ∈ terms n, t ∈ terms m := by
    induction steps with
    | refl => exact fun _ h => h
    | step _ next ih => exact fun t member => ih t (dropSub next member)
  exact sub n (containsSelf n)

private theorem trans (first : Reach m n) (second : Reach n t) : Reach m t := by
  induction second with
  | refl => exact first
  | step _ next ih => exact .step ih next

private theorem underReach (h : Reach m n) : Reach (.lam m) (.lam n) := by
  induction h with
  | refl => exact .refl
  | step _ next ih => exact .step ih (.under next)

private theorem fnReach (h : Reach m n) : Reach (.app m u) (.app n u) := by
  induction h with
  | refl => exact .refl
  | step _ next ih => exact .step ih (.fn next)

private theorem argReach (h : Reach m n) : Reach (.app f m) (.app f n) := by
  induction h with
  | refl => exact .refl
  | step _ next ih => exact .step ih (.arg next)

/-- Conversely, every listed term really can be obtained by a sequence of deletions. -/
theorem reachable (member : t ∈ terms m) : Reach m t := by
  induction m generalizing t with
  | var i =>
    have eq : t = .var i := List.mem_singleton.mp member
    exact eq ▸ Reach.refl
  | lam b ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
    exact underReach (ih hx)
  | app f u hf hu =>
    rcases appMem.mp member with fromF | fromU | ⟨x,hx,y,hy,rfl⟩
    · exact trans (.step .refl .left) (hf fromF)
    · exact trans (.step .refl .right) (hu fromU)
    · exact trans (fnReach (hf hx)) (argReach (hu hy))

theorem mem_iff_reachable : t ∈ terms m ↔ Reach m t := ⟨reachable, covers⟩

private theorem dropSmaller (h : Drop a b) : Q039LinearExpansion.nodes b < Q039LinearExpansion.nodes a := by
  induction h <;> simp_all [Q039LinearExpansion.nodes] <;> omega

private theorem sizeLe (steps : Reach m n) : Q039LinearExpansion.nodes n ≤ Q039LinearExpansion.nodes m := by
  induction steps with
  | refl => exact Nat.le_refl _
  | step _ h ih => exact Nat.le_trans (Nat.le_of_lt (dropSmaller h)) ih

theorem smaller (steps : Reach m n) (different : n ≠ m) :
    Q039LinearExpansion.nodes n < Q039LinearExpansion.nodes m := by
  cases steps with
  | refl => exact False.elim (different rfl)
  | step earlier h => exact Nat.lt_of_lt_of_le (dropSmaller h) (sizeLe earlier)

private theorem dropScope (step : Drop a b) (scope : Q001Basis.InScope d a) : Q001Basis.InScope d b := by
  induction step generalizing d with
  | left => exact scope.1
  | right => exact scope.2
  | under _ ih => exact ih scope
  | fn _ ih => exact ⟨ih scope.1, scope.2⟩
  | arg _ ih => exact ⟨scope.1, ih scope.2⟩

theorem staysInScope (steps : Reach m n) (sc : Q001Basis.InScope d m) : Q001Basis.InScope d n := by
  induction steps with
  | refl => exact sc
  | step _ h ih => exact dropScope h ih

def proper : List Term := (terms Q110Identity.witness).filter (· != Q110Identity.witness)

theorem properCount : proper.length = 381 := by decide +kernel

theorem distinct : proper.Nodup := by decide +kernel

end Problem5.Work.Q116Pruning
