import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q068MutualControl

private def closeSeven (body : Term) : Term :=
  .lam (.lam (.lam (.lam (.lam (.lam (.lam body))))))

/-- k (h f) (h l) (j g) (j r) (j (t a)) (f t) (g f). -/
private def collect (f g t h j k a l r : Term) : Term :=
  [Term.app h f, .app h l, .app j g, .app j r, .app j (.app t a),
    .app f t, .app g f].foldl Term.app k

/-- i additional binders lie inside λf g t h j k a. The seed is always the nearest variable. -/
private def body (i : Nat) (l r : Term) :=
  collect (.var (6+i)) (.var (5+i)) (.var (4+i)) (.var (3+i)) (.var (2+i))
    (.var (1+i)) (.var 0) l r

/-- Q062's original MutualProducers uses λu.a in both observation slots. -/
def original := closeSeven (body 0 (.lam (.var 1)) (.lam (.var 1)))

/-- The two supplied lambdas now use their bound functions: λu.(u seed) f and λv.v t. -/
private def observingBody (i : Nat) := body i
  (.lam (.app (.app (.var 0) (.var 1)) (.var ((6+i)+1))))
  (.lam (.app (.var 0) (.var ((4+i)+1))))

def reduct := closeSeven (observingBody 0)
def expanded := closeSeven (.app (.lam (observingBody 1)) (.var 0))

theorem normalForms : Q029NormalSpine.Normal original ∧ Q029NormalSpine.Normal reduct := by
  simp [original,reduct,closeSeven,observingBody,body,collect,Q029NormalSpine.Normal]

theorem nonlinearStep : Q013.Beta expanded reduct ∧
    Q031FixedObserver.occurrences 0 (observingBody 1) = 2 :=
  ⟨.lam (.lam (.lam (.lam (.lam (.lam (.lam .root)))))),rfl⟩

namespace Source
open Positive

private abbrev p := Ty.var 0
-- μX.(p→(X→p))→p, with p shifted under μ.
private abbrev recBody := Ty.arr (.arr (.var 1) (.arr (.var 0) (.var 1))) (.var 1)
abbrev A := Ty.mu recBody
abbrev B := Ty.arr A p
abbrev T := Ty.arr p B
private abbrev H := Ty.arr A p
private abbrev J := Ty.arr B p
private abbrev K := (List.replicate 7 p).foldr Ty.arr p
def result := [A,B,T,H,J,K,p].foldr Ty.arr p
private abbrev ctx := [p,K,J,H,T,B,A]

private theorem close (b : HasType ctx e p) : HasType [] (closeSeven e) result :=
  .lam rfl (.lam rfl (.lam rfl (.lam rfl (.lam rfl (.lam rfl (.lam rfl b))))))

private theorem observations (hf : HasType Γ f A) (hg : HasType Γ g B) (ht : HasType Γ t T)
    (hh : HasType Γ h H) (hj : HasType Γ j J) (hk : HasType Γ k K) (ha : HasType Γ a p)
    (hl : HasType Γ l A) (hr : HasType Γ r B) : HasType Γ (collect f g t h j k a l r) p := by
  have first := HasType.app (.app hk (.app hh hf)) (.app hh hl)
  have middle := HasType.app (.app (.app first (.app hj hg)) (.app hj hr)) (.app hj (.app ht ha))
  exact .app (.app middle (.app (.unfold (b := recBody) hf) ht)) (.app hg hf)

theorem originalTyping : HasType [] original result := by
  apply close
  apply observations <;> first
    | exact .var rfl rfl
    | exact .fold (b := recBody) rfl (.lam rfl (.var rfl rfl))
    | exact .lam rfl (.var rfl rfl)

private theorem observing {Γ : List Ty} (i : Nat)
    (env : ∀ n a, ctx[n+1]? = some a → Γ[n+1+i]? = some a)
    (seed : Γ[0]? = some p) : HasType Γ (observingBody i) p := by
  apply observations
  · exact .var (env 5 _ rfl) rfl
  · exact .var (env 4 _ rfl) rfl
  · exact .var (env 3 _ rfl) rfl
  · exact .var (env 2 _ rfl) rfl
  · exact .var (env 1 _ rfl) rfl
  · exact .var (env 0 _ rfl) rfl
  · exact .var seed rfl
  · exact .fold (b := recBody) rfl (.lam rfl
      (.app (.app (.var rfl rfl) (.var seed rfl)) (.var (env 5 _ rfl) rfl)))
  · exact .lam rfl (.app (.unfold (b := recBody) (.var rfl rfl)) (.var (env 3 _ rfl) rfl))

theorem reductTyping : HasType [] reduct result := close (observing 0 (fun _ _ hit => hit) rfl)

theorem expandedTyping : HasType [] expanded result := by
  apply close
  exact .app (.lam rfl (observing 1 (Γ := p :: ctx) (fun _ _ hit => hit) rfl)) (.var rfl rfl)

end Source

namespace Target
open Omega Q043ConsumerSets

abbrev P := Q010.domain
private abbrev endP := Ty.arr P P
private abbrev observer := Ty.arr endP P
private abbrev collector := (List.replicate 7 P).foldr Ty.arr P
def result := [P,P,P,observer,observer,collector,P].foldr Ty.arr P
private abbrev ctx := [P,collector,observer,observer,P,P,P]
private theorem pp : Proper d P := .all (.arr (.var rfl) (.var rfl))
private theorem pe : Proper d endP := .arr pp pp
private theorem po : Proper d observer := .arr pe pp
private theorem pc : Proper d collector := .arr pp (.arr pp (.arr pp (.arr pp (.arr pp (.arr pp (.arr pp pp))))))

/-- Instantiate the generic identity declaration at itself, in strict System F. -/
private theorem asEnd (h : SystemF d Γ m P) : SystemF d Γ m endP := .inst h pp

private theorem close (b : SystemF [] ctx e P) : SystemF [] [] (closeSeven e) result :=
  .lam pp (.lam pp (.lam pp (.lam po (.lam po (.lam pc (.lam pp b))))))

private theorem observations (hf : SystemF d Γ f P) (hg : SystemF d Γ g P)
    (ht : SystemF d Γ t P) (hh : SystemF d Γ h observer) (hj : SystemF d Γ j observer)
    (hk : SystemF d Γ k collector) (ha : SystemF d Γ a P)
    (hl : SystemF d Γ l endP) (hr : SystemF d Γ r endP) :
    SystemF d Γ (collect f g t h j k a l r) P := by
  have first := SystemF.app (.app hk (.app hh (asEnd hf))) (.app hh hl)
  have tg := SystemF.app (asEnd ht) ha
  have middle := SystemF.app (.app (.app first (.app hj (asEnd hg))) (.app hj hr)) (.app hj (asEnd tg))
  exact .app (.app middle (.app (asEnd hf) ht)) (.app (asEnd hg) hf)

theorem originalTyping : SystemF [] [] original result := by
  apply close
  apply observations <;> first | exact .var rfl pp | exact .var rfl po | exact .var rfl pc
                               | exact .lam pp (.var rfl pp)

private theorem observing {Γ : List Ty} (i : Nat)
    (env : ∀ n a, ctx[n+1]? = some a → Γ[n+1+i]? = some a)
    (seed : Γ[0]? = some P) : SystemF [] Γ (observingBody i) P := by
  apply observations
  · exact .var (env 5 _ rfl) pp
  · exact .var (env 4 _ rfl) pp
  · exact .var (env 3 _ rfl) pp
  · exact .var (env 2 _ rfl) po
  · exact .var (env 1 _ rfl) po
  · exact .var (env 0 _ rfl) pc
  · exact .var seed pp
  · exact .lam pp (.app (asEnd (.app (asEnd (.var rfl pp)) (.var seed pp))) (.var (env 5 _ rfl) pp))
  · exact .lam pp (.app (asEnd (.var rfl pp)) (.var (env 3 _ rfl) pp))

theorem reductTyping : SystemF [] [] reduct result := close (observing 0 (fun _ _ hit => hit) rfl)

theorem expandedTyping : SystemF [] [] expanded result := by
  apply close
  exact .app (.lam pp (observing 1 (Γ := P :: ctx) (fun _ _ hit => hit) rfl)) (.var rfl pp)

end Target
end Problem5.Work.Q068MutualControl
