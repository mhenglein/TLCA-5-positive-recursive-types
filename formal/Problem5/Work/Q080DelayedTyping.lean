import Problem5.Work.Q078PackageInterface

namespace Problem5.Work.Q080DelayedTyping

open Omega Q043ConsumerSets Q048OpenTails Q062OneConflict Q071ProducerEdges
open Q078PackageInterface (PackageCaller FirstInput)
open Q013 (renameTerm)
open Q062SpineReplay (apps liftGen spineReplay)

/-- Each ordinary prefix call follows a produced arrow's output. Only the terminal
    head requires a selected low operand. -/
inductive Route {V : Type} (edge : V → V → V → Prop) (prod use : V → Prop) : Nat → V → Prop where
  | last : FirstInput edge prod use v → Route edge prod use 0 v
  | prior : prod v → edge v a b → Route edge prod use k b → Route edge prod use (k+1) v

theorem Route.high (path : Route edge prod use k v) (rules : Split edge prod use S L) :
    S v → ¬ L v := by
  induction path with
  | last first => exact fun sel => (first rules sel).1
  | prior made edge _ ih =>
    exact fun sel low => ih (rules.body made sel edge) (rules.output made sel low edge)

/-- A marked redex retains one declaration for the supplier at all of its binder's uses. -/
inductive Marked {V : Type} (edge : V → V → V → Prop) (prod use : V → Prop) :
    List V → Term → V → Prop where
  | var : g[i]? = some v → Marked edge prod use g (.var i) v
  | lam : prod v → edge v a b → Marked edge prod use (a::g) m b →
      Marked edge prod use g (.lam m) v
  | app : use v → edge v a b → Marked edge prod use g f v → Marked edge prod use g u a →
      Marked edge prod use g (.app f u) b
  | supply : PackageCaller t → (∀ {d g}, SystemF d g u (prefixTy k t)) → Route edge prod use k q →
      Marked edge prod use (q::g) m v → Marked edge prod use g (.app (.lam m) u) v

private theorem envTermRen (h : SystemF d e m t)
    (keep : ∀ i a, e[i]? = some a → e'[r i]? = some a) :
    SystemF d e' (renameTerm r m) t := by
  induction h generalizing e' r with
  | var loc p => exact .var (keep _ _ loc) p
  | lam p _ ih =>
    apply SystemF.lam p
    apply ih
    intro i a atI
    cases i with
    | zero => exact atI
    | succ i => exact keep _ _ atI
  | app _ _ ihf ihu => exact .app (ihf keep) (ihu keep)
  | gen _ ih =>
    apply SystemF.gen
    apply ih
    intro i a atI
    simp only [List.getElem?_map, Option.map_eq_some_iff] at atI ⊢
    obtain ⟨b,old,rfl⟩ := atI
    exact ⟨b,keep _ _ old,rfl⟩
  | inst _ p ih => exact .inst (ih keep) p

/-- A finite list of arbitrary typed operands preserves the existence of a package. -/
private theorem packageStep (h : SystemF d e f (packageTy n))
    (hu : SystemF d e u t) (pt : Proper d t) :
    ∃ j, SystemF d e (.app f u) (packageTy j) := by
  cases n with
  | zero =>
    exact ⟨0, .app (openPackage h (.arr pt (properPackage 0))) hu⟩
  | succ n =>
    refine ⟨n, .gen ?_⟩
    have h' := liftGen h
    rw [packageRen] at h'
    have opened := openPackage h' (t := Ty.var 0) (.var rfl)
    have pu : Proper (.star :: d) (t.rename Nat.succ) := properRen (r := Nat.succ) pt (fun _ h => h)
    have applied := (SystemF.inst opened pu).app (liftGen hu)
    simpa [prefixTy,instantiate,Ty.subst,Q006Confluence.tySR,Q006Confluence.tyIdentity] using applied

private def Ready {V : Type} (sel low : V → Prop) (d : List Kind) (e : List Ty)
    (m : Term) (v : V) : Prop :=
  (∃ t, Proper d t ∧ SystemF d e m t) ∧
    (sel v → low v → ∃ n, SystemF d e m (packageTy n))

private def Allowed (edges : V → V → V → Prop) (prod use : V → Prop) (v : V) (t : Ty) :=
  (∃ n, t = packageTy n) ∨
  ∃ k base, t = prefixTy k base ∧ PackageCaller base ∧ Route edges prod use k v

private def Env {V : Type} (edges : V → V → V → Prop) (prod use sel : V → Prop) (d : List Kind) (g : List V) (e : List Ty) :=
  ∀ (i : Nat) v, g[i]? = some v → ∃ t, e[i]? = some t ∧ Proper d t ∧ (sel v → Allowed edges prod use v t)

private theorem packed (h : SystemF d e m (packageTy n)) : Ready S L d e m v :=
  ⟨⟨_,properPackage n,h⟩,fun _ _ => ⟨n,h⟩⟩

private theorem envLift (ctx : Env edges prod use S d g e) : Env edges prod use S (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  obtain ⟨t,atT,proper,hs⟩ := ctx _ _ atI
  refine ⟨_,by simp [atT],properRen (r := Nat.succ) proper (fun _ h => h),?_⟩
  intro yes
  rcases hs yes with ⟨n,rfl⟩ | ⟨k,base,rfl,scheme,route⟩
  · exact Or.inl ⟨n,packageRen n⟩
  · rw [prefixRen,scheme.stable]
    exact Or.inr ⟨k,base,rfl,scheme,route⟩

private theorem envExtend (ctx : Env edges prod use S d g e) (p : Proper d t) (allow : S a → Allowed edges prod use a t) :
    Env edges prod use S d (a :: g) (t :: e) := by
  intro i v atI
  cases i with
  | zero => cases atI; exact ⟨_,rfl,p,allow⟩
  | succ i => exact ctx _ _ atI

private inductive Pending {V : Type} (edges : V → V → V → Prop) (sel low : V → Prop)
    (d : List Kind) (e : List Ty) : V → List Term → V → Prop where
  | nil : Pending edges sel low d e v [] v
  | cons : sel v → edges v a b → Ready sel low d e u a →
      Pending edges sel low d e b us z → Pending edges sel low d e v (u :: us) z

private theorem pendingWeaken (tail : Pending edges S L d e b us z) (t : Ty) :
    Pending edges S L d (t :: e) b (us.map (renameTerm Nat.succ)) z := by
  induction tail with
  | nil => exact .nil
  | cons yes edge ready _ ih =>
    refine .cons yes edge ⟨?_,?_⟩ ih
    · obtain ⟨u,proper,typed⟩ := ready.1
      exact ⟨_,proper,envTermRen typed (fun _ _ atI => atI)⟩
    · intro ha lo
      obtain ⟨n,typed⟩ := ready.2 ha lo
      exact ⟨n,envTermRen typed (fun _ _ atI => atI)⟩

private theorem consumePackage (tail : Pending edges S L d e v us z)
    (h : SystemF d e m (packageTy n)) : ∃ k, SystemF d e (apps m us) (packageTy k) := by
  induction tail generalizing m n with
  | nil => exact ⟨n,h⟩
  | cons _ _ ready _ ih =>
    obtain ⟨_,pt,hu⟩ := ready.1
    obtain ⟨j,hj⟩ := packageStep h hu pt
    exact ih hj

/-- Stop after any number of prefix calls, or continue through the selected call
    and then through any ordinary package applications. -/
private theorem consumeDelayed (path : Route edges prod use k v) (scheme : PackageCaller t)
    (rules : Split edges prod use S L) (det : FunctionalOn edges prod)
    (tail : Pending edges S L d e v us z) (hf : SystemF d e f (prefixTy k t)) :
    Ready S L d e (apps f us) z := by
  induction path generalizing f us z with
  | last first =>
    cases tail with
    | nil => exact ⟨⟨_,scheme.proper,hf⟩,fun yes low => False.elim ((first rules yes).1 low)⟩
    | cons yes edge arg rest =>
      have both := (first rules yes).2 edge
      obtain ⟨_,hu⟩ := arg.2 both.1 both.2
      obtain ⟨_,h⟩ := scheme.call hf hu
      obtain ⟨_,used⟩ := consumePackage rest h
      exact packed used
  | @prior v a b k made declared suffix ih =>
    cases tail with
    | nil =>
      exact ⟨⟨_,properPrefix _ scheme.proper,hf⟩,fun yes low =>
        False.elim (suffix.high rules (rules.body made yes declared) (rules.output made yes low declared))⟩
    | cons _ edge arg rest =>
      obtain ⟨rfl,rfl⟩ := det made declared edge
      obtain ⟨_,proper,operand⟩ := arg.1
      apply ih rest
      have call := (SystemF.inst hf proper).app operand
      simpa [prefixTy,instantiate,Ty.subst,Q006Confluence.tySR,Q006Confluence.tyIdentity] using call

private theorem synth
    (rules : Split edges prod use S L) (determ : FunctionalOn edges prod)
    (source : Marked edges prod use g m v)
    (ctx : Env edges prod use S d g e) (tail : Pending edges S L d e v us z) :
    Ready S L d e (apps m us) z := by
  classical
  induction source generalizing d e us z with
  | @var g i v found =>
    obtain ⟨t,whereAt,proper,decl⟩ := ctx _ _ found
    cases tail with
    | nil =>
      refine ⟨⟨_,proper,.var whereAt proper⟩,?_⟩
      intro sel lo
      rcases decl sel with ⟨p,rfl⟩ | ⟨_,_,rfl,_,route⟩
      · exact ⟨p,.var whereAt proper⟩
      · exact False.elim (route.high rules sel lo)
    | cons sel edge ready rest =>
      rcases decl sel with ⟨p,rfl⟩ | ⟨k,base,rfl,scheme,route⟩
      · obtain ⟨_,h⟩ := consumePackage (.cons sel edge ready rest) (SystemF.var whereAt proper)
        exact packed h
      · exact consumeDelayed route scheme rules determ (.cons sel edge ready rest) (.var whereAt proper)
  | @supply t u k q g m v scheme value route body ih =>
    have pt := properPrefix k (scheme.proper (d := d))
    have under := ih (envExtend ctx pt (fun _ => Or.inr ⟨k,t,rfl,scheme,route⟩))
      (pendingWeaken tail (prefixTy k t))
    obtain ⟨out,pout,hout⟩ := under.1
    refine ⟨⟨out,pout,spineReplay hout value pt⟩,?_⟩
    intro yes low
    obtain ⟨n,hn⟩ := under.2 yes low
    exact ⟨n,spineReplay hn value pt⟩
  | @app v a b g f u called edge _ _ ihf ihu =>
    exact ihf ctx (.cons (rules.called called) edge (ihu ctx .nil) tail)
  | @lam v a b g m made edge _ ih =>
    cases tail with
    | nil =>
      by_cases demand : S v ∧ L v
      · have free : ¬S a := fun yes => (rules.input made demand.1 edge yes).1 demand.2
        have bodyCtx := envExtend (envLift (envLift ctx)) (a := a) (t := Ty.var 0)
          (Proper.var rfl) (fun yes => False.elim (free yes))
        have body := ih bodyCtx (.nil (v := b))
        obtain ⟨n,package⟩ := body.2 (rules.body made demand.1 edge) (rules.output made demand.1 demand.2 edge)
        have opened := openPackage package (t := Ty.var 1) (Proper.var rfl)
        apply packed (n := n+1)
        apply SystemF.gen
        apply SystemF.gen
        apply SystemF.lam (Proper.var rfl)
        simpa only [prefixRen,apps,Ty.rename] using opened
      · have bodyCtx := envExtend ctx (a := a) (properPackage 0) (fun _ => Or.inl ⟨0,rfl⟩)
        obtain ⟨t,pt,hb⟩ := (ih bodyCtx (.nil (v := b))).1
        exact ⟨⟨_, .arr (properPackage 0) pt, .lam (properPackage 0) hb⟩,
          fun hs hl => False.elim (demand ⟨hs,hl⟩)⟩
    | @cons _ nextA nextB u restArgs z selected called arg rest =>
      obtain ⟨rfl,rfl⟩ := determ made edge called
      have supplier : ∃ t, Proper d t ∧ SystemF d e u t ∧ (S a → ∃ n, t = packageTy n) := by
        by_cases yes : S a
        · obtain ⟨n,hu⟩ := arg.2 yes (rules.input made selected edge yes).2
          exact ⟨_,properPackage n,hu,fun _ => ⟨n,rfl⟩⟩
        · obtain ⟨_,pt,hu⟩ := arg.1
          exact ⟨_,pt,hu,fun hs => False.elim (yes hs)⟩
      obtain ⟨t,pt,hu,decl⟩ := supplier
      have body := ih (envExtend ctx pt (fun yes => Or.inl (decl yes))) (pendingWeaken rest t)
      obtain ⟨outTy,pout,hout⟩ := body.1
      refine ⟨⟨outTy,pout,spineReplay hout hu pt⟩,?_⟩
      intro hs hl
      obtain ⟨n,hn⟩ := body.2 hs hl
      exact ⟨n,spineReplay hn hu pt⟩

/-- Direct System F typing for any two-level assignment and any literal incidence derivation. -/
theorem typing (source : Marked edges prod use g m v) (determ : FunctionalOn edges prod)
    (rules : Split edges prod use S L) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  have env : Env edges prod use S [] g (g.map (fun _ => packageTy 0)) := by
    intro i v found
    exact ⟨_,by simp [found],properPackage 0,fun _ => Or.inl ⟨0,rfl⟩⟩
  exact (synth rules determ source env .nil).1

/-- Type a client in an actual context. Its shared binder has either a package
    rank or a caller scheme at the specified graph route. The other parameters
    retain the same declarations at every use. -/
theorem typingWithBinder (source : Marked edges prod use (q :: g) m v)
    (determ : FunctionalOn edges prod) (rules : Split edges prod use S L)
    (pt : Proper [] t)
    (accept : (∃ n, t = packageTy n) ∨
      ∃ k base, t = prefixTy k base ∧ PackageCaller base ∧ Route edges prod use k q) :
    ∃ out, Proper [] out ∧ SystemF [] (t :: g.map (fun _ => packageTy 0)) m out := by
  have env : Env edges prod use S [] g (g.map (fun _ => packageTy 0)) := by
    intro i v found
    exact ⟨_,by simp [found],properPackage 0,fun _ => Or.inl ⟨0,rfl⟩⟩
  exact (synth rules determ source (envExtend env pt (fun _ => accept)) .nil).1

end Problem5.Work.Q080DelayedTyping
