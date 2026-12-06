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

/-- The same saved scope with a parameter for the permitted declarations. -/
def EnvBy (admit : V → Ty → Prop) (sel : V → Prop) (protect : List Bool)
    (d : List Kind) (g : List V) (e : List Ty) : Prop :=
  ∀ (i : Nat) v, g[i]? = some v → ∃ t, e[i]? = some t ∧ Proper d t ∧
    (sel v → admit v t) ∧ (protect[i]? = some true → sel v → t = packageTy 0)

/-- A supplied declaration is checked once in the actual scope. -/
inductive MarkedBy {V : Type} (edges : V → V → V → Prop) (prod use sel : V → Prop)
    (admit : V → Ty → Prop) : List Bool → List V → Nat → Term → V → Prop where
  | var : g[i]? = some v → MarkedBy edges prod use sel admit protect g k (.var i) v
  | lamZero (flag : Bool) : prod v → edges v a b →
      MarkedBy edges prod use sel admit (flag :: protect) (a :: g) 0 m b →
      MarkedBy edges prod use sel admit protect g 0 (.lam m) v
  | lamSucc : prod v → edges v a b →
      MarkedBy edges prod use sel admit (false :: protect) (a :: g) k m b →
      MarkedBy edges prod use sel admit protect g (k+1) (.lam m) v
  | app : use v → edges v a b → MarkedBy edges prod use sel admit protect g (k+1) f v →
      MarkedBy edges prod use sel admit protect g 0 u a →
      MarkedBy edges prod use sel admit protect g k (.app f u) b
  | supply : (∀ {d}, Proper d t) → admit q t →
      (∀ {d e}, EnvBy admit sel protect d g e → SystemF d e u t) →
      MarkedBy edges prod use sel admit (false :: protect) (q :: g) n m v →
      MarkedBy edges prod use sel admit protect g n (.app (.lam m) u) v

private theorem envLiftBy (ctx : EnvBy admit sel protect d g e)
    (lift : ∀ {v t}, admit v t → admit v (t.rename Nat.succ)) :
    EnvBy admit sel protect (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  obtain ⟨t,atT,pt,allowed,guarded⟩ := ctx i v atI
  refine ⟨_,by simp [atT],properRen (r := Nat.succ) pt (fun _ h => h),fun yes => lift (allowed yes),?_⟩
  intro protectedAt yes
  simpa only [packageRen] using congrArg (Ty.rename Nat.succ) (guarded protectedAt yes)

private theorem envExtendBy (ctx : EnvBy admit sel protect d g e)
    (flag : Bool) (pt : Proper d t) (allow : sel a → admit a t)
    (guard : flag = true → sel a → t = packageTy 0) :
    EnvBy admit sel (flag :: protect) d (a :: g) (t :: e) := by
  intro i v atI
  cases i with
  | zero => cases atI; exact ⟨_,rfl,pt,allow,by simpa using guard⟩
  | succ i =>
    obtain ⟨u,loc,pu,ua,ug⟩ := ctx i v atI
    exact ⟨_,loc,pu,ua,by simpa using ug⟩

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

def Ready {V : Type} (sel low : V → Prop) (d : List Kind) (e : List Ty)
    (m : Term) (v : V) : Prop :=
  (∃ t, Proper d t ∧ SystemF d e m t) ∧
    (sel v → low v → ∃ n, SystemF d e m (packageTy n))

private theorem packed (h : SystemF d e m (packageTy n)) : Ready S L d e m v :=
  ⟨⟨_,properPackage n,h⟩,fun _ _ => ⟨n,h⟩⟩

inductive Pending {V : Type} (edges : V → V → V → Prop) (sel low : V → Prop)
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

theorem consumePackage (tail : Pending edges S L d e v us z)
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

/-- A declaration can be replayed for every actual client argument list. -/
structure Rule {V : Type} (edges : V → V → V → Prop) (prod use : V → Prop) (v : V) (t : Ty) : Prop where
  stable : t.rename Nat.succ = t
  proper : ∀ {d}, Proper d t
  run : ∀ {S L d e f us z}, Split edges prod use S L → FunctionalOn edges prod →
    Pending edges S L d e v us z → SystemF d e f t → Ready S L d e (apps f us) z

theorem ruleOfAllowed (allow : Allowed edges prod use v t) : Rule edges prod use v t := by
  rcases allow with ⟨n,rfl⟩ | ⟨k,base,rfl,scheme,route⟩
  · refine ⟨packageRen _,properPackage _,?_⟩
    intro S L d e f us z _ _ tail h
    obtain ⟨n,used⟩ := consumePackage tail h
    exact packed used
  · refine ⟨by rw [prefixRen,scheme.stable],properPrefix _ scheme.proper,?_⟩
    intro S L d e f us z rules det tail h
    exact consumeDelayed route scheme rules det tail h

private theorem synthBy
    (admissible : ∀ {v t}, admit v t → Rule edges prod use v t)
    (packages : ∀ v n, admit v (packageTy n))
    (rules : Split edges prod use S L) (determ : FunctionalOn edges prod)
    (source : MarkedBy edges prod use S admit protect g k m v)
    (ctx : EnvBy admit S protect d g e)
    (tail : Pending edges S L d e v us z) (count : us.length = k) :
    Ready S L d e (apps m us) z := by
  classical
  have lift {v t} (yes : admit v t) : admit v (t.rename Nat.succ) := (admissible yes).stable.symm ▸ yes
  induction source generalizing d e us z with
  | var found =>
    obtain ⟨t,whereAt,proper,allowed,_⟩ := ctx _ _ found
    cases tail with
    | nil =>
      exact ⟨⟨_,proper,.var whereAt proper⟩,fun sel low =>
        ((admissible (allowed sel)).run rules determ .nil (.var whereAt proper)).2 sel low⟩
    | cons yes step arg rest =>
      exact (admissible (allowed yes)).run rules determ (.cons yes step arg rest) (.var whereAt proper)
  | @lamZero v a b protect g m flag made edge body ih =>
      cases tail with
      | nil =>
          by_cases demand : S v ∧ L v
          · have free : ¬S a := fun yes =>
              (rules.input made demand.1 edge yes).1 demand.2
            have bodyCtx := envExtendBy (envLiftBy (envLiftBy ctx lift) lift) flag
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
          · have bodyCtx := envExtendBy ctx flag (a := a) (properPackage 0)
              (fun _ => packages _ 0) (fun _ _ => rfl)
            obtain ⟨t,pt,hb⟩ := (ih bodyCtx (.nil (v := b)) rfl).1
            exact ⟨⟨_,.arr (properPackage 0) pt,.lam (properPackage 0) hb⟩,
              fun hs hl => False.elim (demand ⟨hs,hl⟩)⟩
      | cons _ _ _ _ => cases count
  | @lamSucc v a b protect g k m made edge body ih =>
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
          have bodyCtx := envExtendBy ctx false pt (fun yes => by obtain ⟨n,rfl⟩ := decl yes; exact packages _ n) (by simp)
          have body := ih bodyCtx (pendingWeaken rest t) (by simpa using count)
          obtain ⟨outTy,pout,hout⟩ := body.1
          refine ⟨⟨outTy,pout,spineReplay hout hu pt⟩,?_⟩
          intro hs hl
          obtain ⟨n,hn⟩ := body.2 hs hl
          exact ⟨n,spineReplay hn hu pt⟩
  | @app v a b protect g k f u called edge fn arg ihf ihu =>
      have argReady := ihu ctx (.nil (v := a)) rfl
      exact ihf ctx (.cons (rules.called called) edge argReady tail)
        (by simpa using count)
  | @supply t q protect g u n m v pt admitT value body ih =>
    have p := pt (d := d)
    have bodyCtx := envExtendBy ctx false p (fun _ => admitT) (by simp)
    have under := ih bodyCtx (pendingWeaken tail t) (by simpa using count)
    obtain ⟨out,pout,hout⟩ := under.1
    have operand := value ctx
    refine ⟨⟨_,pout,spineReplay hout operand p⟩,?_⟩
    intro yes low
    obtain ⟨n,hn⟩ := under.2 yes low
    exact ⟨n,spineReplay hn operand p⟩

private theorem toBy (source : Marked edges prod use S protect g k m v) :
    MarkedBy edges prod use S (Allowed edges prod use) protect g k m v := by
  induction source with
  | var h => exact .var h
  | lamZero flag made edge _ ih => exact .lamZero flag made edge ih
  | lamSucc made edge _ ih => exact .lamSucc made edge ih
  | app called edge _ _ hf hu => exact .app called edge hf hu
  | supply scheme value route _ ih =>
    exact .supply (properPrefix _ scheme.proper) (Or.inr ⟨_,_,rfl,scheme,route⟩) (fun env => value env) ih
  | supplyPackage value _ ih => exact .supply (properPackage _) (Or.inl ⟨_,rfl⟩) (fun env => value env) ih

theorem closedRules (source : MarkedBy edges prod use S (Rule edges prod use) [] [] 0 m v)
    (determ : FunctionalOn edges prod) (rules : Split edges prod use S L) :
    ∃ t, Proper [] t ∧ SystemF [] [] m t := by
  have ctx : EnvBy (Rule edges prod use) S [] [] [] [] := by intro i a loc; simp at loc
  exact (synthBy (fun h => h) (fun _ n => ruleOfAllowed (Or.inl ⟨n,rfl⟩)) rules determ source ctx .nil rfl).1

/-- Public context-indexed typing theorem for a zero-pending marked term. -/
theorem typing (source : Marked edges prod use S protect g 0 m v)
    (determ : FunctionalOn edges prod)
    (rules : Split edges prod use S L)
    (ctx : Env edges prod use S protect d g e) :
    ∃ t, Proper d t ∧ SystemF d e m t := by
  exact (synthBy (fun h => ruleOfAllowed h) (fun _ n => Or.inl ⟨n,rfl⟩) rules determ (toBy source) ctx (.nil (v := v)) rfl).1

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
