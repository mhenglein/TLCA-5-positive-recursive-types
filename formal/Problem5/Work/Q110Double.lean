import Lean.PrivateName
import Problem5.Work.Q110Compact

namespace Problem5.Work.Q110Double
open Omega Q015Reduction Q109SharedDomain
open Q055PushPeel (atom R step)
open Q006Confluence (arrInjective arrNotAll allNotArr allBinderKind)

/-- In [y,g], the last argument applies y to the fresh z. -/
def body : Term := .app (.var 1) (.lam (.app (.var 2) (.app (.var 2) (.app (.var 1) (.var 0)))))
def callback := Term.lam (.lam body)
def client := Term.app (.var 0) (.app (.var 0) Term.identity)
def witness := Term.app (.lam client) callback

theorem size : Q039LinearExpansion.nodes witness = 20 := rfl

theorem positive : Positive.HasType [] witness step := by
  apply Positive.HasType.app (a := .arr step step)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    exact .app (.var rfl rfl) (.lam rfl (.var rfl rfl))
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := R) (.var rfl rfl)
    apply Positive.HasType.fold (b := .arr (.var 1) (.var 0)) rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := R) (.var rfl rfl)
    apply Positive.HasType.app (a := R) (.var rfl rfl)
    exact .app (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)) (.var rfl rfl)

theorem closed : Q001Basis.InScope 0 witness := Q001Basis.scopeOfPositive positive

local macro "old%" id:ident : term => do
  let base := `Problem5.Work.Q109SharedDomain
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

/-- An arrow whose result still has the indicated domain origin. -/
inductive Returns (d : List Kind) (Y : Ty) : List Kind → Ty → Prop where
  | arrow : Origin d Y e b → Returns d Y e (.arr a b)
  | all : Returns d Y (k::e) b → Returns d Y e (.all k b)
  | conv : Returns d Y e a → Conv a b → Returns d Y e b

private theorem Returns.sub (r : Returns d Y e a) (w : WellSub e f σ) :
    Returns d Y f (a.subst σ) := by
  induction r generalizing f σ with
  | arrow h => exact .arrow ((old% originSub) h w)
  | conv _ eq ih => exact .conv (ih w) (Q001Basis.convSub eq σ)
  | all _ ih =>
    apply Returns.all
    apply ih
    intro i j loc
    cases i with
    | zero => exact .var loc
    | succ i => exact Q001Basis.kindRen (w i j loc) (fun _ _ e => e)

private theorem Returns.opened (r : Returns d Y e a) (eq : Conv a (.all k b)) :
    Returns d Y (k::e) b := by
  induction r with
  | arrow => exact (arrNotAll eq).elim
  | all h =>
    obtain ⟨same,cv⟩ := allBinderKind eq
    cases same
    exact .conv h cv
  | conv _ cv ih => exact ih (cv.trans eq)

private theorem Returns.inst (r : Returns d Y e (.all k b)) (ka : HasKind e a k) :
    Returns d Y e (instantiate b a) := by
  apply (r.opened .refl).sub
  intro i j loc
  cases i with
  | zero => cases Option.some.inj loc; exact ka
  | succ i => exact .var loc

private theorem Returns.output (r : Returns d Y e a) (eq : Conv a (.arr u v)) :
    Origin d Y e v := by
  induction r with
  | arrow h => exact (old% originConv) h (arrInjective eq).2
  | all => exact (allNotArr eq).elim
  | conv _ cv ih => exact ih (cv.trans eq)

private theorem Returns.eliminate (r : Returns d Y e a) (p : Q024OrderedInstances.Elim e a b) :
    Returns d Y e b := by
  induction p with
  | base => exact r
  | conv _ cv _ ih => exact .conv ih cv
  | inst _ ka ih => exact ih.inst ka

private theorem Returns.lift (r : Returns d Y e a) :
    Returns d Y (k::e) (a.rename Nat.succ) := by
  simpa only [Q023Normalization.substVarRename] using
    r.sub (f := k::e) (σ := fun i => .var (i+1)) (fun _ _ loc => .var loc)

private theorem varRet (t : HasType e g m b) (eq : m = .var 0) (loc : g[0]? = some a)
    (r : Returns d Y e a) : Returns d Y e b := by
  induction t generalizing a with
  | var hit _ => cases eq; cases hit.symm.trans loc; exact r
  | gen _ ih => exact .all (ih eq (by simp [loc]) r.lift)
  | inst _ ka ih => exact (ih eq loc r).inst ka
  | conv _ cv _ ih => exact .conv (ih eq loc r) cv
  | lam | app => cases eq

theorem returned (t : HasType e g m b) (eq : m = .app (.var 0) u) (loc : g[0]? = some a)
    (r : Returns d Y e a) : Origin d Y e b := by
  induction t generalizing a with
  | var | lam => cases eq
  | app hf _ _ _ => cases eq; exact (varRet hf rfl loc r).output .refl
  | gen _ ih =>
    obtain ⟨_,cv,h⟩ := ih eq (by simp [loc]) r.lift
    exact ⟨_,.all cv,.all h⟩
  | inst _ ka ih => exact (old% originInst) (ih eq loc r) ka
  | conv _ cv _ ih => exact (old% originConv) (ih eq loc r) cv

private theorem inner {G : Ty} (v : LambdaView e ctx m t) (loc : ctx[0]? = some (G.subst ρ))
    (well : WellSub dk e ρ) :
    ∃ f Y g z σ, WellSub dk f σ ∧ g[0]? = some (G.subst σ) ∧
      HasType f (Y::g) m z ∧ Origin f Y e t := by
  induction v generalizing ρ with
  | arrow _ h =>
    refine ⟨_,_,_,_,_,well,loc,h,_,.refl,?_⟩
    apply Core.arrow (σ := Ty.var) (fun _ _ hi => .var hi)
    rw [Q006Confluence.tyIdentity]
    exact .refl
  | @all k e _ _ _ _ ih =>
    let τ := fun i => (ρ i).rename Nat.succ
    have w : WellSub dk (k::e) τ := fun i j hi => Q001Basis.kindRen (well i j hi) (fun _ _ h => h)
    obtain ⟨_,_,_,_,_,hs,hit,h,_,eq,src⟩ := ih (by simp [loc,τ,Q006Confluence.tyRS]) w
    exact ⟨_,_,_,_,_,hs,hit,h,_,.all eq,.all src⟩

private theorem outer (v : LambdaView e ctx n t) (shape : n = .lam m) (good : Good e ctx) :
    ∃ d G g b f Y h z ρ,
      HasKind d G .star ∧ HasType d (G::g) (.lam m) b ∧ Origin d G e t ∧
      WellSub d f ρ ∧ h[0]? = some (G.subst ρ) ∧ HasType f (Y::h) m z ∧ Returns f Y e t := by
  induction v with
  | @arrow d G g _ b kg t =>
    cases shape
    obtain ⟨_,eq,v⟩ := lambdaView t
    have loc : (G::g)[0]? = some (G.subst Ty.var) := by rw [Q006Confluence.tyIdentity]; rfl
    obtain ⟨_,_,_,_,_,well,hit,bodyTy,o⟩ := inner v loc (dk := d) (fun _ _ h => .var h)
    refine ⟨_,_,_,_,_,_,_,_,_,kg,t,?_,well,hit,bodyTy,.arrow ((old% originConv) o eq.sym)⟩
    refine ⟨_,.refl,?_⟩
    apply Core.arrow (σ := Ty.var) (fun _ _ hi => .var hi)
    rw [Q006Confluence.tyIdentity]
    exact .refl
  | all _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,kg,hb,⟨_,eq,src⟩,well,hit,typed,r⟩ := ih shape (genGoodFull good _)
    exact ⟨_,_,_,_,_,_,_,_,_,kg,hb,⟨_,.all eq,.all src⟩,well,hit,typed,.all r⟩

open Q109CallbackOrigin (appInputs appInputsAt variableOrderedAt viewId)
/-- Both copies at the client retain the actual generic declarations for g and y.
In particular, some specialization of the first output has the second input type. -/
theorem link (t : HasType e ctx witness w) (good : Good e ctx) :
    ∃ d G g b f Y h z ρ dp gp σp dl σl,
      HasKind d G .star ∧ HasType d (G::g) (.lam body) b ∧
      WellSub d f ρ ∧ h[0]? = some (G.subst ρ) ∧ HasType f (Y::h) body z ∧
      Good dp gp ∧ WellSub d dp σp ∧ HasType dp gp Term.identity (G.subst σp) ∧
      WellSub d dl σl ∧ Origin f Y dl (G.subst σl) := by
  obtain ⟨e',g',a,_,ok,fn,cb⟩ := appInputs t good (show witness = .app (.lam client) (.lam (.lam body)) from rfl)
  obtain ⟨_,cv,v⟩ := lambdaView cb
  obtain ⟨d,G,g,b,f,Y,h,z,ρ,kg,hb,src,wr,loc,hz,r⟩ := outer v rfl ok
  have orig : Origin d G e' a := (old% originConv) src cv.sym
  have ret : Returns f Y e' a := .conv r cv.sym
  have ht := Q027NormalTest.lambdaBody fn ok
  have ka : HasKind e' a .star := Q012.resultKind cb
  have gc := goodConsFull ka ok
  obtain ⟨_,_,_,gp,wp,p⟩ := Q110Compact.suppliedInstance orig kg ht gc
    (Q110Compact.Supplies.arg .here) rfl viewId
  obtain ⟨_,_,_,_,wf,x,useX,_,atX,τ,wt,path⟩ :=
    appInputsAt e' a viewId ht rfl gc (show client = .app (.var 0) (.app (.var 0) Term.identity) from rfl)
  have ord := variableOrderedAt x rfl atX (wf _ _ atX)
  obtain ⟨σ,ws,eq⟩ := domainAt orig wt path ord
  have res := returned useX rfl atX ((ret.sub wt).eliminate path)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,kg,hb,wr,loc,hz,gp,wp,p,ws,(old% originConv) res eq⟩

end Problem5.Work.Q110Double
