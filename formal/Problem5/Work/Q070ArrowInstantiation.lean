import Problem5.Work.Q067ErasingProbe
import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q070ArrowInstantiation

open Omega Q043ConsumerSets Q006Confluence

/-- The ordinary strict System F rules, with one restriction on the type
    argument of instantiation. An arrow may itself contain any universals. -/
inductive Allowed : Ty → Prop where
  | var : Allowed (.var i)
  | arr : Allowed (.arr a b)

inductive Restricted : List Kind → List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → Proper d a → Restricted d g (.var i) a
  | lam : Proper d a → Restricted d (a::g) m b → Restricted d g (.lam m) (.arr a b)
  | app : Restricted d g f (.arr a b) → Restricted d g u a → Restricted d g (.app f u) b
  | gen : Restricted (.star::d) (g.map (Ty.rename Nat.succ)) m b → Restricted d g m (.all .star b)
  | inst : Restricted d g m (.all .star b) → Proper d a → Allowed a → Restricted d g m (instantiate b a)

theorem forget (h : Restricted d g m t) : SystemF d g m t := by
  induction h with
  | var loc p => exact .var loc p
  | lam p _ ih => exact .lam p ih
  | app _ _ f u => exact .app f u
  | gen _ ih => exact .gen ih
  | inst _ p _ ih => exact .inst ih p

private abbrev twice (n : Nat) := n+2
private def under (ρ : Nat → Ty) : Nat → Ty
  | 0 => .arr (.var 1) (.var 0)
  | n+1 => (ρ n).rename twice

/-- Interpret each source variable by its assigned endpoint arrow. Proper System F
    inputs never reach the constructor application and abstraction cases. -/
def tr (ρ : Nat → Ty) : Ty → Ty
  | .var i => ρ i
  | .arr a b => .arr (tr ρ a) (tr ρ b)
  | .all _ b => .all .star (.all .star (tr (under ρ) b))
  | .abs .. | .app .. => Q025UniversalDomains.bottom

private theorem srcRen (t : Ty) (ρ : Nat → Ty) (r : Nat → Nat) :
    tr ρ (t.rename r) = tr (fun i => ρ (r i)) t := by
  induction t generalizing ρ r with
  | var | abs | app => rfl
  | arr a b f u => simp [Ty.rename,tr,f,u]
  | all k b ih =>
    simp only [Ty.rename,tr,ih]
    congr 3
    funext i
    cases i <;> rfl

private theorem tgtRen (t : Ty) (ρ : Nat → Ty) (r : Nat → Nat) :
    (tr ρ t).rename r = tr (fun i => (ρ i).rename r) t := by
  induction t generalizing ρ r with
  | var | abs | app => rfl
  | arr a b f u => simp [Ty.rename,tr,f,u]
  | all k b ih =>
    simp only [tr,Ty.rename,ih]
    congr 3
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [under,twice,tyRR,upRen]

private theorem srcSub (t : Ty) (ρ : Nat → Ty) (s : Nat → Ty) :
    tr ρ (t.subst s) = tr (fun i => tr ρ (s i)) t := by
  induction t generalizing ρ s with
  | var | abs | app => rfl
  | arr a b f u => simp [Ty.subst,tr,f,u]
  | all k b ih =>
    simp only [Ty.subst,tr,ih]
    congr 3
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [liftSub,srcRen,tgtRen,under]

private theorem tgtSub (t : Ty) (ρ s : Nat → Ty) :
    (tr ρ t).subst s = tr (fun i => (ρ i).subst s) t := by
  induction t generalizing ρ s with
  | var | abs | app => rfl
  | arr a b f u => simp [Ty.subst,tr,f,u]
  | all k b ih =>
    simp only [tr,Ty.subst,ih]
    congr 3
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [under,tySR,tyRS,liftSub,tyRR]

private def Env (d : List Kind) (ρ : Nat → Ty) :=
  ∀ i, ∃ a b, ρ i = .arr a b ∧ Proper d a ∧ Proper d b

private theorem envUnder (valid : Env d ρ) : Env (.star::.star::d) (under ρ) := by
  intro i
  cases i with
  | zero => exact ⟨_,_,rfl,.var rfl,.var rfl⟩
  | succ i =>
    obtain ⟨a,b,eq,pa,pb⟩ := valid i
    exact ⟨_,_,by simp [under,eq,Ty.rename],properRen (r := twice) pa (fun _ h => h),properRen (r := twice) pb (fun _ h => h)⟩

private theorem trProper (valid : Env d ρ) (t : Ty) : Proper d (tr ρ t) := by
  induction t generalizing ρ d with
  | var i =>
    obtain ⟨_,_,eq,pa,pb⟩ := valid i
    change Proper d (ρ i)
    rw [eq]
    exact .arr pa pb
  | arr a b f u => exact .arr (f valid) (u valid)
  | all k b ih => exact .all (.all (ih (envUnder valid)))
  | abs | app => exact .all (.var rfl)

private theorem splitArg (valid : Env d ρ) (allow : Allowed t) :
    ∃ a b, tr ρ t = .arr a b ∧ Proper d a ∧ Proper d b := by
  cases allow with
  | var => exact valid _
  | arr => exact ⟨_,_,rfl,trProper valid _,trProper valid _⟩

private def plug (a : Ty) : Nat → Ty
  | 0 => a
  | i+1 => .var i

private theorem doubleInst (eq : tr ρ u = .arr a b) (t : Ty) :
    instantiate ((tr (under ρ) t).subst (liftSub (plug a))) b = tr ρ (instantiate t u) := by
  simp only [instantiate,tgtSub,srcSub]
  apply congrArg (fun env => tr env t)
  funext i
  cases i with
  | zero => simpa [under,Ty.subst,liftSub,plug,tySR,tyIdentity] using eq.symm
  | succ i => simp [under,tySS,tySR,tyIdentity,liftSub,plug,tr]

private theorem genContext (g : List Ty) (ρ : Nat → Ty) :
    (g.map (Ty.rename Nat.succ)).map (tr (under ρ)) =
    ((g.map (tr ρ)).map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ) := by
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t _
  rw [srcRen,tyRR,tgtRen]
  rfl

/-- A single translated derivation preserves every binder, application and variable. -/
private theorem transport (h : Restricted d g m t) (valid : Env e ρ) :
    SystemF e (g.map (tr ρ)) m (tr ρ t) := by
  induction h generalizing e ρ with
  | var loc _ => exact .var (by simp [loc]) (trProper valid _)
  | lam _ _ ih => exact .lam (trProper valid _) (ih valid)
  | app _ _ f u => exact .app (f valid) (u valid)
  | gen _ ih =>
    apply SystemF.gen
    apply SystemF.gen
    simpa only [genContext] using ih (envUnder valid)
  | @inst d g m b u _ _ allow ih =>
    obtain ⟨x,y,eq,px,py⟩ := splitArg valid allow
    have one : SystemF e (g.map (tr ρ)) m (.all .star ((tr (under ρ) b).subst (liftSub (plug x)))) :=
      .inst (ih valid) px
    rw [←doubleInst eq b]
    exact .inst one py

/-- Replace the old variable d:∀X.X by d:∀X Y.X→Y at some result.
    Bound type variables may still occur inside arbitrarily nested universal types. -/
theorem fixedContext (h : Restricted [] [Q025UniversalDomains.bottom] m t) :
    ∃ z, SystemF [] [Q067ErasingProbe.arrows] m z := by
  let b := Q025UniversalDomains.bottom
  let ρ : Nat → Ty := fun _ => .arr b b
  have valid : Env [] ρ := fun _ => ⟨_,_,rfl,.all (.var rfl),.all (.var rfl)⟩
  exact ⟨_,transport h valid⟩

theorem precludesForcing (h : Restricted [] [Q025UniversalDomains.bottom] m t) :
    ¬ Q065VacuousPadding.Forces (.lam m) Q017CommonArrows.P := by
  obtain ⟨z,typed⟩ := fixedContext h
  exact fun force => (Q067ErasingProbe.forcesLambdaIff m).mp force ⟨z,embed typed⟩

end Problem5.Work.Q070ArrowInstantiation
