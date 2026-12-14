import Problem5.Work.Q110DoubleControl
import Problem5.Work.Q110StrictSixteen

namespace Problem5.Work.Q120Schemes
open Omega
open Q025UniversalDomains (bottom bottomKind)

private abbrev K := Kind.arr .star .star
private abbrev P := Ty.arr bottom bottom
private abbrev S (a : Ty) := Ty.arr P a
private abbrev X := Ty.var 0
private abbrev T (a : Ty) := Ty.app (.var 1) a
private abbrev idK := Ty.abs .star X
private abbrev padK := Ty.abs .star (S X)
private abbrev E (a : Ty) := Ty.all .star (.arr a a)
private abbrev A := E (S X)
private abbrev B := E (S (S X))
private abbrev C := E (S (S (S X)))

private theorem kp : HasKind d P .star := .arr bottomKind bottomKind
private theorem ks (h : HasKind d a .star) : HasKind d (S a) .star := .arr kp h
private theorem ki : HasKind [] idK K := .abs (.var rfl)
private theorem ku : HasKind [] padK K := .abs (ks (.var rfl))
private theorem ka : HasKind [] A .star := .all (.arr (ks (.var rfl)) (ks (.var rfl)))
private theorem kb : HasKind [] B .star := .all (.arr (ks (ks (.var rfl))) (ks (ks (.var rfl))))
private theorem kc : HasKind [] C .star :=
  .all (.arr (ks (ks (ks (.var rfl)))) (ks (ks (ks (.var rfl)))))

private def twice (f u : Term) := Term.app f (.app f u)

/-- One declaration and two uses. No assumptions on type inference. -/
private def Runs (s a c : Ty) := ∀ {g f u}, HasType [] g f s → HasType [] g u a →
    HasType [] g (twice f u) c

private def ext (cb : Term) := Term.app (.lam (twice (.var 0) (.var 1))) cb
private def intSeed (cb : Term) := Term.app (.lam (.lam (twice (.var 1) (.var 0)))) cb
private def literal (cb : Term) := Term.app (.lam (twice (.var 0) Term.identity)) cb

private theorem external (cb : HasType [] (A :: g) m s) (r : Runs s A c) :
    HasType [] (A :: g) (ext m) c := by
  have k := Q012.resultKind cb
  exact .app (.lam k (r (.var rfl k) (.var rfl ka))) cb

private theorem internal (cb : HasType [] g m s) (r : Runs s A c) :
    HasType [] g (intSeed m) (.arr A c) := by
  have k := Q012.resultKind cb
  exact .app (.lam k (.lam ka (r (.var rfl k) (.var rfl ka)))) cb

private theorem identitySeed (cb : HasType [] g m s) (r : Runs s A c) :
    HasType [] g (literal m) c := by
  have k := Q012.resultKind cb
  have hx : HasKind [.star] (S X) .star := ks (.var rfl)
  exact .app (.lam k (r (.var rfl k) (.gen (.lam hx (.var rfl hx))))) cb

/- Rows 3 and 4 exchange T(S X) and S(T X) in the input type.
   Both send E₁ to E₂ and E₂ to E₃. -/
private def three := Term.lam (.lam (.lam (.app (.var 2) (.app (.app (.var 2) (.var 1)) (.var 0)))))
private def four := Q110DoubleControl.once
private abbrev left := Ty.all .star (.arr (T (S X)) (S (T X)))
private abbrev right := Ty.all .star (.arr (S (T X)) (T (S X)))
private abbrev s3 := Ty.all K (.arr left (.all .star (.arr (T (S (S X))) (S (S (T X))))))
private abbrev s4 := Ty.all K (.arr right (.all .star (.arr (S (S (T X))) (T (S (S X))))))

private theorem h3 : HasType [] g three s3 := by
  have x : HasKind [.star,K] X .star := .var rfl
  have t : HasKind [.star,K] (.var 1) K := .var rfl
  have k : HasKind [K] left .star := .all (.arr (.app t (ks x)) (ks (.app t x)))
  have kg : HasKind [.star,K] (left.rename Nat.succ) .star :=
    Q001Basis.kindRen k (fun _ _ h => h)
  have ky := HasKind.app t (ks (ks x))
  apply HasType.gen
  apply HasType.lam k
  apply HasType.gen
  apply HasType.lam ky
  apply HasType.lam kp
  exact .app (.inst (.var rfl kg) x)
    (.app (.app (.inst (.var rfl kg) (ks x)) (.var rfl ky)) (.var rfl kp))

private theorem h4 : HasType [] g four s4 := by
  have x : HasKind [.star,K] X .star := .var rfl
  have t : HasKind [.star,K] (.var 1) K := .var rfl
  have k : HasKind [K] right .star := .all (.arr (ks (.app t x)) (.app t (ks x)))
  have kg : HasKind [.star,K] (right.rename Nat.succ) .star :=
    Q001Basis.kindRen k (fun _ _ h => h)
  have ky := ks (ks (.app t x))
  apply HasType.gen
  apply HasType.lam k
  apply HasType.gen
  apply HasType.lam ky
  exact .app (.inst (.var rfl kg) (ks x)) (.lam kp
    (.app (.inst (.var rfl kg) x) (.app (.var rfl ky) (.var rfl kp))))

private theorem run3 : Runs s3 A C := by
  intro g f u hf hu
  have one : HasType [] g f (.arr A B) := .conv (.inst hf ki)
    (.arr (.all (.arr .beta (.arr .refl .beta))) (.all (.arr .beta (.arr .refl (.arr .refl .beta)))))
    (.arr ka kb)
  have two : HasType [] g f (.arr B C) := .conv (.inst hf ku)
    (.arr (.all (.arr .beta (.arr .refl .beta))) (.all (.arr .beta (.arr .refl (.arr .refl .beta)))))
    (.arr kb kc)
  exact .app two (.app one hu)

private theorem run4 : Runs s4 A C := by
  intro g f u hf hu
  have one : HasType [] g f (.arr A B) := .conv (.inst hf ki)
    (.arr (.all (.arr (.arr .refl .beta) .beta)) (.all (.arr (.arr .refl (.arr .refl .beta)) .beta)))
    (.arr ka kb)
  have two : HasType [] g f (.arr B C) := .conv (.inst hf ku)
    (.arr (.all (.arr (.arr .refl .beta) .beta)) (.all (.arr (.arr .refl (.arr .refl .beta)) .beta)))
    (.arr kb kc)
  exact .app two (.app one hu)

/- Row 8 and its variants. The last argument has the fixed type P,
   either from a captured variable or from the identity. -/
private def eight (v : Term) :=
  Term.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) v))
private abbrev input := Ty.all .star (.arr (S (T X)) (S X))
private abbrev s8 := Ty.all K (.arr input (.all .star (.arr (S (T (T (S X)))) (S X))))
private abbrev mid := Ty.all .star (.arr (S (S X)) (S X))
private abbrev last := Ty.all .star (.arr (S (S (S (S X)))) (S X))

private theorem h8 (v : HasType [.star,K]
    (S (T (T (S X))) :: (input :: g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)) m P) :
    HasType [] g (eight m) s8 := by
  have x : HasKind [.star,K] X .star := .var rfl
  have t : HasKind [.star,K] (.var 1) K := .var rfl
  have k : HasKind [K] input .star := .all (.arr (ks (.app t x)) (ks x))
  have kg : HasKind [.star,K] (input.rename Nat.succ) .star :=
    Q001Basis.kindRen k (fun _ _ h => h)
  have kt := HasKind.app t (ks x)
  have ky := ks (.app t kt)
  apply HasType.gen
  apply HasType.lam k
  apply HasType.gen
  apply HasType.lam ky
  exact .app (.app (.inst (.var rfl kg) (ks x))
    (.app (.inst (.var rfl kg) kt) (.var rfl ky))) v

private theorem h8id : HasType [] g (eight Term.identity) s8 :=
  h8 (.lam bottomKind (.var rfl bottomKind))

private theorem run8 : Runs s8 A last := by
  intro g f u hf hu
  have km : HasKind [] mid .star := .all (.arr (ks (ks (.var rfl))) (ks (.var rfl)))
  have kl : HasKind [] last .star := .all (.arr (ks (ks (ks (ks (.var rfl))))) (ks (.var rfl)))
  have one : HasType [] g f (.arr A mid) := .conv (.inst hf ki)
    (.arr (.all (.arr (.arr .refl .beta) .refl)) (.all (.arr (.arr .refl (.trans .beta .beta)) .refl)))
    (.arr ka km)
  have two : HasType [] g f (.arr mid last) := .conv (.inst hf ku)
    (.arr (.all (.arr (.arr .refl .beta) .refl))
      (.all (.arr (.arr .refl (.trans .beta (.arr .refl .beta))) .refl))) (.arr km kl)
  exact .app two (.app one hu)

private def selfSeed (cb : Term) :=
  Term.app (.lam (.lam (twice (.var 1) (.app (.var 0) (.var 1))))) cb

/-- The function a receives x at the entire shared declaration. -/
private theorem supplied (cb : HasType [] [] m s) (r : Runs s (Q119Iteration.input 0) c) :
    Omega.Typable (selfSeed m) := by
  have k := Q012.resultKind cb
  have ki0 : HasKind [] (Q119Iteration.input 0) .star := .all (.arr (.var rfl) (.var rfl))
  have kf := HasKind.arr k ki0
  exact ⟨[],[],.arr _ c,by simp,.app (.lam k (.lam kf
    (r (.var rfl k) (.app (.var rfl kf) (.var rfl k))))) cb⟩

private theorem closed (h : HasType [] [] m t) : Omega.Typable m := ⟨[],[],_,by simp,h⟩

def subjects : List Term := [
  .lam (.lam (ext (eight (.var 3)))),
  .lam (.lam (.app (.lam (twice (.var 0) (.var 2))) (eight (.var 2)))),
  .lam (ext three), .lam (ext four), .lam (ext (eight Term.identity)),
  .lam (intSeed (eight (.var 2))), .lam (literal (eight (.var 2))),
  intSeed three, intSeed four, intSeed (eight Term.identity),
  literal three, literal four, literal (eight Term.identity),
  selfSeed (Q119Iteration.callback .outerLambda), selfSeed (Q110StrictSixteen.callback 1)]

theorem typable : ∀ m ∈ subjects, Omega.Typable m := by
  unfold subjects
  refine List.forall_mem_cons.mpr ⟨closed (.lam kp (.lam ka (external (h8 (.var rfl kp)) run8))), ?_⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · have cb : HasType [] [P,A] (eight (.var 2)) s8 := h8 (.var rfl kp)
    have k := Q012.resultKind cb
    exact closed (.lam ka (.lam kp (.app (.lam k (run8 (.var rfl k) (.var rfl ka))) cb)))
  refine List.forall_mem_cons.mpr ⟨closed (.lam ka (external h3 run3)), ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (.lam ka (external h4 run4)), ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (.lam ka (external h8id run8)), ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (.lam kp (internal (h8 (.var rfl kp)) run8)), ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (.lam kp (identitySeed (h8 (.var rfl kp)) run8)), ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (internal h3 run3), ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (internal h4 run4), ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (internal h8id run8), ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (identitySeed h3 run3), ?_⟩
  refine List.forall_mem_cons.mpr ⟨Q110DoubleControl.allIterates 2, ?_⟩
  refine List.forall_mem_cons.mpr ⟨closed (identitySeed h8id run8), ?_⟩
  refine List.forall_mem_cons.mpr ⟨supplied (Q119Iteration.callbackScheme .outerLambda)
    (c := Q119Iteration.input 3) (fun hf hu => Q119Iteration.iterateTyping .outerLambda hf hu 2), ?_⟩
  refine List.forall_mem_cons.mpr ⟨supplied (Q110StrictSixteen.callbackAt 1)
    (c := Q119Iteration.input 3) (fun hf hu => Q110StrictSixteen.step hf (Q110StrictSixteen.step hf hu)), ?_⟩
  simp

end Problem5.Work.Q120Schemes
