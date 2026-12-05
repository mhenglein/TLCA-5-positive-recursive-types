import Problem5.Work.Q071ProducerEdges

namespace Problem5.Work.Q078IdentityTyping

open Omega Q043ConsumerSets Q048OpenTails Q062OneConflict Q071ProducerEdges
open Q013 (renameTerm)
open Q062SpineReplay (apps liftGen spineReplay)

/-- A closed scheme accepting every finite package at its first call. -/
structure PackageCaller (t : Ty) : Prop where
  stable : t.rename Nat.succ = t
  proper : ∀ {d}, Proper d t
  call : ∀ {d g f u n}, SystemF d g f t → SystemF d g u (packageTy n) →
    ∃ j, SystemF d g (.app f u) (packageTy j)

/-- A selected supplied head is high and its first operand is low and selected. -/
def FirstInput (edge : V → V → V → Prop) (prod use : V → Prop) (q : V) :=
  ∀ {S L}, Split edge prod use S L → S q → ¬ L q ∧ ∀ {a b}, edge q a b → S a ∧ L a

/-- Ordinary incidence at all nodes except a supplied lambda, whose binder keeps one closed scheme. -/
inductive Marked {V : Type} (edge : V → V → V → Prop) (prod use : V → Prop) :
    List V → Term → V → Prop where
  | var : g[i]? = some v → Marked edge prod use g (.var i) v
  | lam : prod v → edge v a b → Marked edge prod use (a::g) m b →
      Marked edge prod use g (.lam m) v
  | app : use v → edge v a b → Marked edge prod use g f v → Marked edge prod use g u a →
      Marked edge prod use g (.app f u) b
  | supply : PackageCaller t → (∀ {d g}, SystemF d g u t) → FirstInput edge prod use q →
      Marked edge prod use (q::g) m v → Marked edge prod use g (.app (.lam m) u) v

abbrev identityScheme := Ty.all .star (.arr (.var 0) (.var 0))

theorem identityCaller : PackageCaller identityScheme :=
  ⟨rfl,.all (.arr (.var rfl) (.var rfl)),fun hf hu => ⟨_,.app (.inst hf (properPackage _)) hu⟩⟩

theorem identityAtScheme : SystemF d g Term.identity identityScheme :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

/-- To verify a supplier's graph premise, it suffices to propagate selection to
    its declared domain. The split gives both bounds and functionality covers every call. -/
theorem firstInputOfSelected (made : prod q) (decl : edge q a b) (det : FunctionalOn edge prod)
    (selectedInput : ∀ {S L}, Split edge prod use S L → S q → S a) :
    FirstInput edge prod use q := by
  intro S L rules selected
  have yes := selectedInput rules selected
  have bounds := rules.input made selected decl yes
  refine ⟨bounds.1,?_⟩
  intro i o call
  obtain ⟨rfl,_⟩ := det made call decl
  exact ⟨yes,bounds.2⟩

theorem diagonalInput (made : prod q) (diagonal : edge q a a) (det : FunctionalOn edge prod) :
    FirstInput edge prod use q := by
  intro S L rules yes
  exact firstInputOfSelected made diagonal det (fun r h => r.body made h diagonal) rules yes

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

private def Allowed (edges : V → V → V → Prop) (S L : V → Prop) (v : V) (t : Ty) :=
  (∃ n, t = packageTy n) ∨
  (PackageCaller t ∧ ¬ L v ∧ ∀ {a b}, edges v a b → S a ∧ L a)

private def Env {V : Type} (edges : V → V → V → Prop) (sel low : V → Prop) (d : List Kind) (g : List V) (e : List Ty) :=
  ∀ (i : Nat) v, g[i]? = some v → ∃ t, e[i]? = some t ∧ Proper d t ∧ (sel v → Allowed edges sel low v t)

private theorem packed (h : SystemF d e m (packageTy n)) : Ready S L d e m v :=
  ⟨⟨_,properPackage n,h⟩,fun _ _ => ⟨n,h⟩⟩

private theorem envLift (ctx : Env edges S L d g e) : Env edges S L (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  obtain ⟨t,atT,proper,hs⟩ := ctx _ _ atI
  refine ⟨_,by simp [atT],properRen (r := Nat.succ) proper (fun _ h => h),?_⟩
  intro yes
  rcases hs yes with ⟨n,rfl⟩ | ⟨scheme,bounds⟩
  · exact Or.inl ⟨n,packageRen n⟩
  · rw [scheme.stable]
    exact Or.inr ⟨scheme,bounds⟩

private theorem envExtend (ctx : Env edges S L d g e) (p : Proper d t) (allow : S a → Allowed edges S L a t) :
    Env edges S L d (a :: g) (t :: e) := by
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

private theorem synth
    (rules : Split edges prod use S L) (determ : FunctionalOn edges prod)
    (source : Marked edges prod use g m v)
    (ctx : Env edges S L d g e) (tail : Pending edges S L d e v us z) :
    Ready S L d e (apps m us) z := by
  classical
  induction source generalizing d e us z with
  | @var g i v found =>
    obtain ⟨t,whereAt,proper,decl⟩ := ctx _ _ found
    cases tail with
    | nil =>
      refine ⟨⟨_,proper,.var whereAt proper⟩,?_⟩
      intro sel lo
      rcases decl sel with ⟨p,rfl⟩ | ⟨_,high,_⟩
      · exact ⟨p,.var whereAt proper⟩
      · exact False.elim (high lo)
    | cons sel edge ready rest =>
      rcases decl sel with ⟨p,rfl⟩ | ⟨scheme,_,first⟩
      · obtain ⟨_,h⟩ := consumePackage (.cons sel edge ready rest) (SystemF.var whereAt proper)
        exact packed h
      · have low := first edge
        obtain ⟨_,operand⟩ := ready.2 low.1 low.2
        obtain ⟨_,called⟩ := scheme.call (.var whereAt proper) operand
        obtain ⟨_,done⟩ := consumePackage rest called
        exact packed done
  | @supply t u q g m v scheme value first body ih =>
    have under := ih (envExtend ctx scheme.proper (fun yes => Or.inr ⟨scheme,first rules yes⟩))
      (pendingWeaken tail t)
    obtain ⟨out,pout,hout⟩ := under.1
    refine ⟨⟨out,pout,spineReplay hout value scheme.proper⟩,?_⟩
    intro yes low
    obtain ⟨n,hn⟩ := under.2 yes low
    exact ⟨n,spineReplay hn value scheme.proper⟩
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
  have env : Env edges S L [] g (g.map (fun _ => packageTy 0)) := by
    intro i v found
    exact ⟨_,by simp [found],properPackage 0,fun _ => Or.inl ⟨0,rfl⟩⟩
  exact (synth rules determ source env .nil).1

end Problem5.Work.Q078IdentityTyping
