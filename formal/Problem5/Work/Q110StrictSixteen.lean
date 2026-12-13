import Lean
import Problem5.Work.Q119Iteration

namespace Problem5.Work.Q110StrictSixteen
open Omega
open Q117RebindingOmega (base gTy constructorKind)
open Q119Iteration (input calls)

/- Use the original padding conversions and kinding lemmas. -/
local macro "iter%" id:ident : term => do
  let base := `Problem5.Work.Q119Iteration
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev pad := iter% pad
private abbrev ctor := iter% constructor

/-- Put the unused inputs on the seed itself, before either call to g. -/
def seed : Nat → Nat → Term
  | 0, i => .var i
  | n+1, i => .lam (seed n (i+1))

def callback (s : Nat) : Term :=
  .lam (.lam (.app (.var 1) (.app (.var 1) (seed s 0))))

private def result (s : Nat) (t : Ty) : Ty :=
  let f := t.rename Nat.succ
  .all .star (.arr (.var 0) (.app f (.app f (pad s (.var 0)))))

def scheme (s : Nat) : Ty :=
  .all constructorKind (.arr (gTy (.var 0)) (result s (.var 0)))

private theorem seedAt (loc : g[i]? = some x) (kx : HasKind d x .star) (s : Nat) :
    HasType d g (seed s i) (pad s x) := by
  induction s generalizing g i with
  | zero => exact .var loc kx
  | succ s ih =>
    exact .lam (iter% baseKind) (ih (g := base :: g) (i := i+1) loc)

private theorem kind (s : Nat) : HasKind d (scheme s) .star := by
  have kt : HasKind (.star :: constructorKind :: d) (.var 1) constructorKind := .var rfl
  exact .all (.arr ((iter% gKind) (.var rfl))
    (.all (.arr (.var rfl) (.app kt (.app kt ((iter% padKind) s (.var rfl)))))))

theorem callbackAt (s : Nat) : HasType d g (callback s) (scheme s) := by
  have kt : HasKind (.star :: constructorKind :: d) (.var 1) constructorKind := .var rfl
  have kx : HasKind (.star :: constructorKind :: d) (.var 0) .star := .var rfl
  let ctx := .var 0 :: (gTy (.var 0) :: g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)
  have f : HasType (.star :: constructorKind :: d) ctx (.var 1) (gTy (.var 1)) :=
    .var rfl ((iter% gKind) kt)
  have ks := (iter% padKind) s kx
  exact .gen (.lam ((iter% gKind) (.var rfl)) (.gen (.lam kx
    (.app (f.inst (.app kt ks)) (.app (f.inst ks) (seedAt (i := 0) rfl kx s))))))

private theorem out (s n : Nat) :
    Conv (result s (ctor n)) (input (s+n+n)) := by
  unfold result input
  simp only [ctor, (iter% closedConstructor)]
  apply Conv.all
  apply Conv.arr .refl
  have outer := ((iter% applyConstructor) n (.app (ctor n) (pad s (.var 0)))).trans
    ((iter% padConv) n ((iter% applyConstructor) n (pad s (.var 0))))
  simpa only [pad, (iter% padAdd)] using outer

theorem step (hf : HasType d g f (scheme s)) (hu : HasType d g u (input n)) :
    HasType d g (.app f u) (input (s+n+n)) := by
  have spec : HasType d g f (.arr (gTy (ctor n)) (result s (ctor n))) := by
    have spec := hf.inst ((iter% ctorKind) n)
    simpa [scheme, result, instantiate, Ty.subst, pad, (iter% padSubst),
      gTy, liftSub, Ty.rename, ctor, (iter% closedConstructor)] using spec
  exact .conv (.app spec (.conv hu (.sym ((iter% inputConv) n))
    ((iter% gKind) ((iter% ctorKind) n)))) (out s n) ((iter% inputKind) _)

private theorem twice (hf : HasType d g f (scheme s)) (hu : HasType d g u (input n)) :
    HasType d g (calls f u 2) (input (s+(s+n+n)+(s+n+n))) :=
  step hf (step hf hu)

theorem external (s : Nat) :
    Typable (.lam (.app (.lam (calls (.var 0) (.var 1) 2)) (callback s))) := by
  refine ⟨[], [], .arr (input 0) (input (s+(s+0+0)+(s+0+0))), by simp,
    .lam ((iter% inputKind) 0) (.app (.lam (kind s) ?_) (callbackAt s))⟩
  exact twice (.var rfl (kind s)) (.var rfl ((iter% inputKind) 0))

theorem internal (s : Nat) :
    Typable (.app (.lam (.lam (calls (.var 1) (.var 0) 2))) (callback s)) := by
  refine ⟨[], [], .arr (input 0) (input (s+(s+0+0)+(s+0+0))), by simp,
    .app (.lam (kind s) (.lam ((iter% inputKind) 0) ?_)) (callbackAt s)⟩
  exact twice (.var rfl (kind s)) (.var rfl ((iter% inputKind) 0))

theorem literal (s n : Nat) :
    Typable (.app (.lam (calls (.var 0) (.lam (seed n 0)) 2)) (callback s)) := by
  refine ⟨[], [], input (s+(s+n+n)+(s+n+n)), by simp,
    .app (.lam (kind s) ?_) (callbackAt s)⟩
  have start : HasType [] [scheme s] (.lam (seed n 0)) (input n) :=
    .gen (.lam (.var rfl) (seedAt (i := 0) rfl (.var rfl) n))
  exact twice (.var rfl (kind s)) start

end Problem5.Work.Q110StrictSixteen
