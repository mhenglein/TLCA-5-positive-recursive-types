import Problem5.Work.Q080DelayedTyping

namespace Problem5.Work.Q091OpenMarked

open Omega Q043ConsumerSets Q048OpenTails Q062OneConflict Q071ProducerEdges
open Q078PackageInterface (PackageCaller FirstInput)
open Q080DelayedTyping (Route)
open Q013 (renameTerm)
open Q062SpineReplay (apps liftGen spineReplay)

/-- A selected declaration may either be an ordinary package or a finite prefix
    of one caller scheme.  This is the same allowed family used by Q080, but is
    public here so that an open value theorem can state its environment. -/
def Allowed (edges : V → V → V → Prop) (prod use : V → Prop) (v : V) (t : Ty) : Prop :=
  (∃ n, t = packageTy n) ∨
  ∃ k base, t = prefixTy k base ∧ PackageCaller base ∧ Route edges prod use k v

/-- A real term context together with its graph labels and protection flags.

    The final conjunct is the extra Q091 condition.  A protected enclosing
    binder may still be selected, but then its declaration is the bottom
    package.  The ordinary `Allowed` conjunct remains available for unprotected
    selected labels. -/
def Env (edges : V → V → V → Prop) (prod use sel : V → Prop)
    (protect : List Bool) (d : List Kind) (g : List V) (e : List Ty) : Prop :=
  ∀ (i : Nat) v, g[i]? = some v →
    ∃ t, e[i]? = some t ∧ Proper d t ∧
      (sel v → Allowed edges prod use v t) ∧
      (protect[i]? = some true → sel v → t = packageTy 0)

/-- A marked syntax derivation carries its enclosing protection flags, graph
    context, and exact number of pending operands.  The positive-demand lambda
    constructor fixes its new binder's flag to `false`; protected binders can
    only occur in the zero-demand constructor. -/
inductive Marked {V : Type} (edges : V → V → V → Prop)
    (prod use sel : V → Prop) : List Bool → List V → Nat → Term → V → Prop where
  | var {g i k v} : g[i]? = some v →
      Marked edges prod use sel protect g k (.var i) v
  | lamZero {g m v a b} (flag : Bool) :
      prod v → edges v a b →
      Marked edges prod use sel (flag :: protect) (a :: g) 0 m b →
      Marked edges prod use sel protect g 0 (.lam m) v
  | lamSucc {g m v a b k} :
      prod v → edges v a b →
      Marked edges prod use sel (false :: protect) (a :: g) k m b →
      Marked edges prod use sel protect g (k+1) (.lam m) v
  | app {g f u v a b k} :
      use v → edges v a b →
      Marked edges prod use sel protect g (k+1) f v →
      Marked edges prod use sel protect g 0 u a →
      Marked edges prod use sel protect g k (.app f u) b
  | supply {g m u v q n k t} :
      PackageCaller t →
      (∀ {d e}, Env edges prod use sel protect d g e →
        SystemF d e u (prefixTy k t)) →
      Route edges prod use k q →
      Marked edges prod use sel (false :: protect) (q :: g) n m v →
      Marked edges prod use sel protect g n (.app (.lam m) u) v
  | supplyPackage {g m u v q n r} :
      (∀ {d e}, Env edges prod use sel protect d g e →
        SystemF d e u (packageTy r)) →
      Marked edges prod use sel (false :: protect) (q :: g) n m v →
      Marked edges prod use sel protect g n (.app (.lam m) u) v

private theorem envLift (ctx : Env edges prod use sel protect d g e) :
    Env edges prod use sel protect (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  obtain ⟨t,atT,proper,allowed,guarded⟩ := ctx _ _ atI
  refine ⟨_,by simp [atT],properRen (r := Nat.succ) proper (fun _ h => h),?_,?_⟩
  · intro yes
    rcases allowed yes with ⟨n,rfl⟩ | ⟨k,base,rfl,scheme,route⟩
    · exact Or.inl ⟨n,packageRen n⟩
    · rw [prefixRen,scheme.stable]
      exact Or.inr ⟨k,base,rfl,scheme,route⟩
  · intro isProtected yes
    simpa only [packageRen] using congrArg (Ty.rename Nat.succ) (guarded isProtected yes)

private theorem envExtend (ctx : Env edges prod use sel protect d g e)
    (flag : Bool) (p : Proper d t)
    (allow : sel a → Allowed edges prod use a t)
    (guard : flag = true → sel a → t = packageTy 0) :
    Env edges prod use sel (flag :: protect) d (a :: g) (t :: e) := by
  intro i v atI
  cases i with
  | zero =>
      cases atI
      exact ⟨_,rfl,p,allow,by simpa using guard⟩
  | succ i =>
      obtain ⟨u,loc,pu,ua,ug⟩ := ctx _ _ atI
      exact ⟨_,by simpa using loc,pu,ua,by simpa using ug⟩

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
      have pu : Proper (.star :: d) (t.rename Nat.succ) :=
        properRen (r := Nat.succ) pt (fun _ h => h)
      have applied := (SystemF.inst opened pu).app (liftGen hu)
      simpa [prefixTy,instantiate,Ty.subst,Q006Confluence.tySR,Q006Confluence.tyIdentity]
        using applied

private def Ready {V : Type} (sel low : V → Prop) (d : List Kind) (e : List Ty)
    (m : Term) (v : V) : Prop :=
  (∃ t, Proper d t ∧ SystemF d e m t) ∧
    (sel v → low v → ∃ n, SystemF d e m (packageTy n))

private theorem packed (h : SystemF d e m (packageTy n)) : Ready S L d e m v :=
  ⟨⟨_,properPackage n,h⟩,fun _ _ => ⟨n,h⟩⟩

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
    (h : SystemF d e m (packageTy n)) :
    ∃ k, SystemF d e (apps m us) (packageTy k) := by
  induction tail generalizing m n with
  | nil => exact ⟨n,h⟩
  | cons _ _ ready _ ih =>
      obtain ⟨_,pt,hu⟩ := ready.1
      obtain ⟨j,hj⟩ := packageStep h hu pt
      exact ih hj

private theorem consumeDelayed (path : Route edges prod use k v) (scheme : PackageCaller t)
    (rules : Split edges prod use S L) (det : FunctionalOn edges prod)
    (tail : Pending edges S L d e v us z)
    (hf : SystemF d e f (prefixTy k t)) :
    Ready S L d e (apps f us) z := by
  induction path generalizing f us z with
  | last first =>
      cases tail with
      | nil =>
          exact ⟨⟨_,scheme.proper,hf⟩,fun yes low =>
            False.elim ((first rules yes).1 low)⟩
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
            False.elim (suffix.high rules (rules.body made yes declared)
              (rules.output made yes low declared))⟩
      | cons _ edge arg rest =>
          obtain ⟨rfl,rfl⟩ := det made declared edge
          obtain ⟨_,proper,operand⟩ := arg.1
          apply ih rest
          have call := (SystemF.inst hf proper).app operand
          simpa [prefixTy,instantiate,Ty.subst,Q006Confluence.tySR,Q006Confluence.tyIdentity]
            using call

private theorem synth
    (rules : Split edges prod use S L) (determ : FunctionalOn edges prod)
    (source : Marked edges prod use S protect g k m v)
    (ctx : Env edges prod use S protect d g e)
    (tail : Pending edges S L d e v us z) (count : us.length = k) :
    Ready S L d e (apps m us) z := by
  classical
  induction source generalizing d e us z with
  | @var protect g i k v found =>
      obtain ⟨t,whereAt,proper,allowed,guarded⟩ := ctx _ _ found
      cases tail with
      | nil =>
          have zero' : 0 = k := by simpa using count
          have zero : k = 0 := zero'.symm
          subst k
          refine ⟨⟨_,proper,.var whereAt proper⟩,?_⟩
          intro sel lo
          rcases allowed sel with ⟨p,rfl⟩ | ⟨_,_,rfl,_,route⟩
          · exact ⟨p,.var whereAt proper⟩
          · exact False.elim (route.high rules sel lo)
      | cons sel edge ready rest =>
          rcases allowed sel with ⟨p,rfl⟩ | ⟨k',base,rfl,scheme,route⟩
          · obtain ⟨_,h⟩ := consumePackage (.cons sel edge ready rest)
              (SystemF.var whereAt proper)
            exact packed h
          · exact consumeDelayed route scheme rules determ
              (.cons sel edge ready rest) (.var whereAt proper)
  | @lamZero protect g m v a b flag made edge body ih =>
      cases tail with
      | nil =>
          by_cases demand : S v ∧ L v
          · have free : ¬S a := fun yes =>
              (rules.input made demand.1 edge yes).1 demand.2
            have bodyCtx := envExtend (envLift (envLift ctx)) flag
              (a := a) (t := Ty.var 0) (Proper.var rfl)
              (fun yes => (free yes).elim)
              (fun _ yes => (free yes).elim)
            have body := ih bodyCtx (.nil (v := b)) rfl
            obtain ⟨n,package⟩ := body.2
              (rules.body made demand.1 edge)
              (rules.output made demand.1 demand.2 edge)
            have opened := openPackage package (t := Ty.var 1) (Proper.var rfl)
            apply packed (n := n+1)
            apply SystemF.gen
            apply SystemF.gen
            apply SystemF.lam (Proper.var rfl)
            simpa only [prefixRen,apps,Ty.rename] using opened
          · have bodyCtx := envExtend ctx flag (a := a) (properPackage 0)
              (fun _ => Or.inl ⟨0,rfl⟩) (fun _ _ => rfl)
            obtain ⟨t,pt,hb⟩ := (ih bodyCtx (.nil (v := b)) rfl).1
            exact ⟨⟨_,.arr (properPackage 0) pt,.lam (properPackage 0) hb⟩,
              fun hs hl => False.elim (demand ⟨hs,hl⟩)⟩
      | cons _ _ _ _ => cases count
  | @lamSucc protect g m v a b k made edge body ih =>
      cases tail with
      | nil => cases count
      | @cons _ nextA nextB x us z selected declared arg rest =>
          obtain ⟨rfl,rfl⟩ := determ made edge declared
          have supplier : ∃ t, Proper d t ∧ SystemF d e x t ∧
              (S a → ∃ n, t = packageTy n) := by
            by_cases yes : S a
            · obtain ⟨n,hu⟩ := arg.2 yes (rules.input made selected edge yes).2
              exact ⟨_,properPackage n,hu,fun _ => ⟨n,rfl⟩⟩
            · obtain ⟨_,pt,hu⟩ := arg.1
              exact ⟨_,pt,hu,fun hs => (yes hs).elim⟩
          obtain ⟨t,pt,hu,decl⟩ := supplier
          have bodyCtx := envExtend ctx false pt (fun yes =>
            Or.inl (decl yes)) (by simp)
          have body := ih bodyCtx (pendingWeaken rest t) (by simpa using count)
          obtain ⟨outTy,pout,hout⟩ := body.1
          refine ⟨⟨outTy,pout,spineReplay hout hu pt⟩,?_⟩
          intro hs hl
          obtain ⟨n,hn⟩ := body.2 hs hl
          exact ⟨n,spineReplay hn hu pt⟩
  | @app protect g f u v a b k called edge fn arg ihf ihu =>
      have argReady := ihu ctx (.nil (v := a)) rfl
      exact ihf ctx (.cons (rules.called called) edge argReady tail)
        (by simpa using count)
  | @supply protect g m u v q n k t scheme value route body ih =>
      have pt := properPrefix k (scheme.proper (d := d))
      have bodyCtx := envExtend ctx false pt
        (fun _ => Or.inr ⟨k,t,rfl,scheme,route⟩) (by simp)
      have under := ih bodyCtx (pendingWeaken tail (prefixTy k t)) (by simpa using count)
      obtain ⟨out,pout,hout⟩ := under.1
      have operand := value ctx
      refine ⟨⟨out,pout,spineReplay hout operand pt⟩,?_⟩
      intro yes low
      obtain ⟨n,hn⟩ := under.2 yes low
      exact ⟨n,spineReplay hn operand pt⟩
  | @supplyPackage protect g m u v q n r value body ih =>
      have pt : Proper d (packageTy r) := properPackage r
      have bodyCtx := envExtend ctx false pt (a := q)
        (fun _ => Or.inl ⟨r,rfl⟩) (by simp)
      have under := ih bodyCtx (pendingWeaken tail (packageTy r))
        (by simpa using count)
      obtain ⟨out,pout,hout⟩ := under.1
      have operand := value ctx
      refine ⟨⟨out,pout,spineReplay hout operand pt⟩,?_⟩
      intro yes low
      obtain ⟨n,hn⟩ := under.2 yes low
      exact ⟨n,spineReplay hn operand pt⟩

/-- Public context-indexed typing theorem for a zero-pending marked term. -/
theorem typing (source : Marked edges prod use S protect g 0 m v)
    (determ : FunctionalOn edges prod)
    (rules : Split edges prod use S L)
    (ctx : Env edges prod use S protect d g e) :
    ∃ t, Proper d t ∧ SystemF d e m t := by
  exact (synth rules determ source ctx (.nil (v := v)) rfl).1

/-- Closed bottom environments recover the old Q080-style conclusion for the
    indexed marked relation.  The supplied operands still use their own
    context-indexed value premises; this theorem only closes the surrounding
    context. -/
theorem closedTyping (source : Marked edges prod use S protect g 0 m v)
    (noProtect : protect = []) (determ : FunctionalOn edges prod)
    (rules : Split edges prod use S L) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  subst protect
  have env : Env edges prod use S [] [] g (g.map (fun _ => packageTy 0)) := by
    intro i v found
    exact ⟨_,by simp [found],properPackage 0,fun _ => Or.inl ⟨0,rfl⟩,
      fun _ _ => rfl⟩
  exact typing source determ rules env

end Problem5.Work.Q091OpenMarked
