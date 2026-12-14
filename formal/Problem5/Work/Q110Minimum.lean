import Problem5.Work.Q110DoubleBound

namespace Problem5.Work.Q110Minimum
open Omega Q015Reduction Q109SharedDomain
open Q055PushPeel (atom R)
open Q110Double (Returns returned)

def body : Term := .app (.var 1) (.app (.var 0) (.app (.var 1) (.lam (.var 1))))
def callback := Term.lam (.lam body)
def client := Term.app (.var 0) (.app (.var 0) (.var 1))
def core := Term.app (.lam client) callback
def witness := Term.lam core
abbrev observer := Positive.Ty.arr R atom

theorem size : Q039LinearExpansion.nodes witness = 18 := rfl

theorem positive : Positive.HasType [] witness (.arr observer observer) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := .arr observer observer)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := observer) (.var rfl rfl)
    exact .app (.var rfl rfl) (.var rfl rfl)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := R) (.var rfl rfl)
    apply Positive.HasType.app (a := atom)
    · exact .unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)
    apply Positive.HasType.app (a := R) (.var rfl rfl)
    exact .fold (b := .arr (.var 1) (.var 0)) rfl (.lam rfl (.var rfl rfl))

theorem closed : Q001Basis.InScope 0 witness := Q001Basis.scopeOfPositive positive

local macro "prior%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

/-- At the actual y binder the original declaration of g has only
been weakened. Retain this stronger fact in the two lambda views. -/
def Variables (ρ : Nat → Ty) := ∀ i, ∃ j, ρ i = .var j

private theorem inner {G : Ty} (v : LambdaView e ctx m t) (loc : ctx[0]? = some (G.subst ρ))
    (vars : Variables ρ) :
    ∃ f Y g z σ, Variables σ ∧ HasKind f Y .star ∧ g[0]? = some (G.subst σ) ∧
      HasType f (Y::g) m z ∧ Origin f Y e t := by
  induction v generalizing ρ with
  | arrow ky h =>
    refine ⟨_,_,_,_,_,vars,ky,loc,h,_,.refl,?_⟩
    apply Core.arrow (σ := Ty.var) (fun _ _ hi => .var hi)
    rw [Q006Confluence.tyIdentity]
    exact .refl
  | @all k e _ _ _ _ ih =>
    let τ := fun i => (ρ i).rename Nat.succ
    have w : Variables τ := by
      intro i
      obtain ⟨j,hj⟩ := vars i
      exact ⟨j+1,by simp [τ,hj,Ty.rename]⟩
    obtain ⟨_,_,_,_,_,hs,ky,hit,h,_,eq,src⟩ := ih (by simp [loc,τ,Q006Confluence.tyRS]) w
    exact ⟨_,_,_,_,_,hs,ky,hit,h,_,.all eq,.all src⟩

private theorem outer (v : LambdaView e ctx n t) (shape : n = .lam m) (good : Good e ctx) :
    ∃ d G g b f Y h z ρ,
      HasKind d G .star ∧ HasType d (G::g) (.lam m) b ∧ Origin d G e t ∧
      Variables ρ ∧ HasKind f Y .star ∧ h[0]? = some (G.subst ρ) ∧ HasType f (Y::h) m z ∧ Returns f Y e t := by
  induction v with
  | @arrow d G g _ b kg t =>
    cases shape
    obtain ⟨_,eq,v⟩ := lambdaView t
    have loc : (G::g)[0]? = some (G.subst Ty.var) := by rw [Q006Confluence.tyIdentity]; rfl
    obtain ⟨_,_,_,_,_,vars,ky,hit,bodyTy,o⟩ := inner v loc (fun i => ⟨i,rfl⟩)
    refine ⟨_,_,_,_,_,_,_,_,_,kg,t,?_,vars,ky,hit,bodyTy,.arrow ((prior% Q109SharedDomain originConv) o eq.sym)⟩
    refine ⟨_,.refl,?_⟩
    apply Core.arrow (σ := Ty.var) (fun _ _ hi => .var hi)
    rw [Q006Confluence.tyIdentity]
    exact .refl
  | all _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,kg,hb,⟨_,eq,src⟩,vars,ky,hit,typed,r⟩ := ih shape (genGoodFull good _)
    exact ⟨_,_,_,_,_,_,_,_,_,kg,hb,⟨_,.all eq,.all src⟩,vars,ky,hit,typed,.all r⟩

open Q109CallbackOrigin (appInputs appInputsAt variableOrderedAt viewId)
/-- Both copies at the client retain the actual generic declarations for g and y.
In particular, some specialization of the first output has the second input type. -/
theorem link (t : HasType e ctx core w) (good : Good e ctx) :
    ∃ d G g b f Y h z ρ dl σl,
      HasKind d G .star ∧ HasType d (G::g) (.lam body) b ∧
      Variables ρ ∧ HasKind f Y .star ∧ h[0]? = some (G.subst ρ) ∧ HasType f (Y::h) body z ∧
      WellSub d dl σl ∧ Origin f Y dl (G.subst σl) := by
  obtain ⟨e',g',a,_,ok,fn,cb⟩ := appInputs t good (show core = .app (.lam client) (.lam (.lam body)) from rfl)
  obtain ⟨_,cv,v⟩ := lambdaView cb
  obtain ⟨d,G,g,b,f,Y,h,z,ρ,kg,hb,src,vars,ky,loc,hz,r⟩ := outer v rfl ok
  have orig : Origin d G e' a := (prior% Q109SharedDomain originConv) src cv.sym
  have ret : Returns f Y e' a := .conv r cv.sym
  have ht := Q027NormalTest.lambdaBody fn ok
  have ka : HasKind e' a .star := Q012.resultKind cb
  have gc := goodConsFull ka ok
  obtain ⟨_,_,_,_,wf,x,useX,_,atX,τ,wt,path⟩ :=
    appInputsAt e' a viewId ht rfl gc (show client = .app (.var 0) (.app (.var 0) (.var 1)) from rfl)
  have ord := variableOrderedAt x rfl atX (wf _ _ atX)
  obtain ⟨σ,ws,eq⟩ := domainAt orig wt path ord
  have res := returned useX rfl atX ((prior% Q110Double Returns.eliminate) ((prior% Q110Double Returns.sub) ret wt) path)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,kg,hb,vars,ky,loc,hz,ws,(prior% Q109SharedDomain originConv) res eq⟩

open Q109EndpointBounds Q103JointFamily
open Q026Telescope (telescope prefixSub)
open Q109TelescopeViews

private abbrev outside := prior% Q109TelescopeObstruction outside

/-- The outer call g (y u) spends one arrow of the y declaration. -/
private theorem spend (h : HasType d ctx m w)
    (eq : m = .app (.var i) (.app (.var j) u))
    (loc : ctx[i]? = some G) (other : ctx[j]? = some Y)
    (fn : Frames exactIn false s 0 ambient G) (y : Spine false fixed Y v) : s < v := by
  induction h generalizing G Y ambient fixed with
  | var | lam => cases eq
  | app hf hu _ _ =>
    cases eq
    have f := (prior% Q109EndpointBounds variableAt) hf rfl loc fn
    have endpt := (prior% Q109EndpointBounds Frames.endpoints) f .refl
    have lo := (prior% Q109EndpointBounds Bound.minimum) endpt.1
    obtain ⟨r,len,hi⟩ := callBound hu (.arg .start) other y
    have le := compareBounds lo hi (Q012.resultKind hu)
    omega
  | gen _ ih =>
    exact ih eq (by simp [loc]) (by simp [other]) ((prior% Q109EndpointBounds Frames.lift) fn) y.lift
  | inst _ _ ih | conv _ _ _ ih => exact ih eq loc other fn y

private inductive Wrapped : Nat → Nat → Term → Prop where
  | here : Wrapped i j (.app (.var i) (.lam (.var (j+1))))
  | arg : Wrapped i j u → Wrapped i j (.app f u)

/-- The inner call g (λz.y) needs at least one more arrow than y. -/
private theorem add (h : HasType d ctx m w) (site : Wrapped i j m)
    (loc : ctx[i]? = some G) (other : ctx[j]? = some Y)
    (fn : Frames true false s 0 ambient G) (y : Prefix v Y) : v < s := by
  induction h generalizing G Y ambient with
  | var | lam => cases site
  | app hf hu _ ih =>
    cases site with
    | arg p => exact ih p loc other fn y
    | here =>
      have f := (prior% Q109EndpointBounds variableAt) hf rfl loc fn
      have endpt := (prior% Q109EndpointBounds Frames.endpoints) f .refl
      have exactCount := (prior% Q109EndpointBounds Bound.spine) endpt.1
      have lo := (prior% Q109EndpointBounds prefixSeed) hu
        (.binder (.seed .start)) other y
      have le := compareBounds lo exactCount (Q012.resultKind hu)
      omega
  | gen _ ih =>
    exact ih site (by simp [loc]) (by simp [other]) ((prior% Q109EndpointBounds Frames.lift) fn)
      ((prior% Q109EndpointBounds Prefix.lift) y)
  | inst _ _ ih | conv _ _ _ ih => exact ih site loc other fn y

private theorem excludeArrow (layout : Conv G (telescope ks (.arr a b)))
    (ka : HasKind (ks.reverse++d) a .star)
    (vars : Variables ρ) (ky : HasKind f Y .star)
    (loc : h[0]? = some (G.subst ρ)) (typed : HasType f (Y :: h) body z)
    (o : Origin f Y dl (G.subst σ)) : False := by
  let localIndex (i : Nat) := i < ks.length
  let ambient := outside ks.length
  have split (i : Nat) : localIndex i ∨ ambient i :=
    (Nat.lt_or_ge i ks.length).imp id (((prior% Q109TelescopeObstruction outsideIff) _ _).2)
  obtain ⟨s,src⟩ := partition (left := localIndex) (right := ambient) ka (fun j _ _ => split j)
  have cv := Q001Basis.convSub layout σ
  rw [prefixSub,Ty.subst] at cv
  obtain ⟨τ,well,eq⟩ := (prior% Q110DoubleBound expose) ks o cv
  rcases src with src | src
  · -- Opening the second input fixes Y at exactly s.
    have hi : Spine false (fun _ => True) (Y.subst τ) s :=
      .conv (src.sub ((prior% Q109TelescopeObstruction keepLocal) σ)) eq
    have call := Q001Basis.convSub (Q001Basis.convSub layout ρ) τ
    rw [prefixSub,prefixSub,Ty.subst,Ty.subst] at call
    have low : Frames false false s 0 (outside 0) ((G.subst ρ).subst τ) :=
      .conv ((prior% Q109TelescopeObstruction pack) ks 0
        (.lower (((prefixOf src).sub _).sub _)) (.lower .zero)) call.sym
    exact Nat.lt_irrefl _ (spend (Q001Basis.typeSub typed well) (i := 1) (j := 0)
      rfl (by simp [loc]) rfl low hi)
  · -- Both generic inputs have exactly s. The first adds one arrow.
    have shape : Frames true false s 0 (outside 0) G :=
      .conv ((prior% Q109TelescopeObstruction pack) ks 0 (.known src) (.lower .zero)) layout.sym
    have fn : Frames true false s 0 (fun _ => True) (G.subst ρ) := by
      apply (prior% Q109EndpointBounds Frames.sub) shape
      intro i _
      obtain ⟨j,e⟩ := vars i
      rw [e]
      exact .var trivial
    have lt {v} (p : Prefix v Y) : v < s :=
      add typed (i := 1) (j := 0) (.arg (.arg .here)) loc rfl fn p
    obtain ⟨v,head⟩ := partition (left := fun _ => True) (right := fun _ => False) ky
      (fun _ _ _ => .inl trivial)
    rcases head with rigid | internal
    · exact Nat.lt_asymm (lt (prefixOf rigid)) (spend typed (i := 1) (j := 0) rfl loc rfl fn rigid)
    · have hi : Spine true (fun _ => False) (Y.subst τ) v :=
        internal.sub (fun _ bad => False.elim bad)
      have lo : Prefix s (Y.subst τ) := .conv ((prefixOf src).sub _) eq
      exact Nat.not_le_of_lt (lt (prefixOf internal)) (compareBounds lo hi (Q001Basis.kindSub ky well))

private theorem coreArrow (h : Core f Y e t) : Prefix 1 t := by
  induction h with
  | arrow => exact .arr .zero
  | all _ ih => exact .all ih

theorem coreImpossible (ht : HasType e ctx core w) (good : Good e ctx) : False := by
  obtain ⟨d,G,g,_,f,Y,h,_,ρ,dl,σ,kg,hb,vars,ky,hit,hz,ws,o⟩ := link ht good
  rcases hasKindTelescopeOrZeroSpine kg with ⟨ks,a,b,layout,ka,_⟩ | ⟨nf,norm,cv,zero⟩
  · exact excludeArrow layout ka vars ky hit hz o
  · obtain ⟨s,head⟩ := partition (left := fun _ => True) (right := fun _ => False) kg
      (fun _ _ _ => .inl trivial)
    rcases head with hv | hv
    · have eq : s = 0 := (hv.normalCount norm cv).symm.trans zero
      rw [eq] at hv
      exact oneCallNotZeroSpine hb (.binder (.here (.arg .start))) rfl hv
    · obtain ⟨_,eq,src⟩ := o
      have sp : Spine true (fun _ => False) (G.subst σ) s := hv.sub (fun _ bad => False.elim bad)
      have le := compareBounds (.conv (coreArrow src) eq.sym) sp (Q001Basis.kindSub kg ws)
      have eq : s = 0 := (hv.normalCount norm cv).symm.trans zero
      omega

private theorem strip (v : LambdaView e ctx m w) (eq : m = core) (good : Good e ctx) : False := by
  induction v with
  | arrow ka h => cases eq; exact coreImpossible h (goodConsFull ka good)
  | all _ ih => exact ih eq (genGoodFull good _)

theorem noOmega : ¬ Omega.Typable witness := by
  rintro ⟨e,ctx,t,wf,ht⟩
  obtain ⟨_,_,v⟩ := lambdaView ht
  exact strip v rfl (fun _ a loc => wf a (List.mem_of_getElem? loc))

theorem separatorAt18 :
    ∃ m, Q001Basis.InScope 0 m ∧ Q039LinearExpansion.nodes m = 18 ∧
      Positive.Typable m ∧ ¬ Omega.Typable m :=
  ⟨witness,closed,size,⟨[],_,by simp,positive⟩,noOmega⟩

end Problem5.Work.Q110Minimum
