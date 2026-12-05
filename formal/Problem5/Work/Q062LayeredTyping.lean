import Problem5.Work.Q062LowLabels
import Problem5.Work.Q062OneConflict
import Problem5.Work.Q062SpineReplay

namespace Problem5.Work.Q062LayeredTyping

open Omega Q043ConsumerSets Q048OpenTails Q062OneConflict
open Q013 (renameTerm)
open Q062LowLabels (Outputs)
open Q045ConflictOrder (OnlyConflict)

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

private def LiftTyping := ∀ {d e m t}, SystemF d e m t →
  SystemF (.star :: d) (e.map (Ty.rename Nat.succ)) m (t.rename Nat.succ)

private def Replay := ∀ {d a e b us t u},
  SystemF d (a :: e) (applyArgs b (us.map (renameTerm Nat.succ))) t →
  SystemF d e u a → Proper d a → SystemF d e (applyArgs (.app (.lam b) u) us) t

private theorem prefixRename (n : Nat) (t : Ty) (r : Nat → Nat) :
    (prefixTy n t).rename r = prefixTy n (t.rename r) := by
  induction n generalizing t r with
  | zero => rfl
  | succ n ih => simp [prefixTy,Ty.rename,← ih t r,Q006Confluence.tyRR,upRen]

private theorem packageRename (n : Nat) : (packageTy n).rename Nat.succ = packageTy n := by
  simp only [packageTy,Ty.rename,prefixRename]
  rfl

/-- A finite list of arbitrary typed operands preserves the existence of a package. -/
private theorem packageStep (lift : LiftTyping) (h : SystemF d e f (packageTy n))
    (hu : SystemF d e u t) (pt : Proper d t) :
    ∃ j, SystemF d e (.app f u) (packageTy j) := by
  cases n with
  | zero =>
    exact ⟨0, .app (openPackage h (.arr pt (properPackage 0))) hu⟩
  | succ n =>
    refine ⟨n, .gen ?_⟩
    have h' := lift h
    rw [packageRename] at h'
    have opened := openPackage h' (t := Ty.var 0) (.var rfl)
    have pu : Proper (.star :: d) (t.rename Nat.succ) := properRen (r := Nat.succ) pt (fun _ h => h)
    have applied := (SystemF.inst opened pu).app (lift hu)
    simpa [prefixTy,instantiate,Ty.subst,Q006Confluence.tySR,Q006Confluence.tyIdentity] using applied

private def Ready {V : Type} (sel low : V → Prop) (d : List Kind) (e : List Ty)
    (m : Term) (v : V) : Prop :=
  (∃ t, Proper d t ∧ SystemF d e m t) ∧
    (sel v → low v → ∃ n, SystemF d e m (packageTy n))

private def Env {V : Type} (sel : V → Prop) (d : List Kind) (g : List V) (e : List Ty) :=
  ∀ (i : Nat) v, g[i]? = some v → ∃ t, e[i]? = some t ∧ Proper d t ∧ (sel v → ∃ n, t = packageTy n)

private theorem packed (h : SystemF d e m (packageTy n)) : Ready S L d e m v :=
  ⟨⟨_,properPackage n,h⟩,fun _ _ => ⟨n,h⟩⟩

private theorem envLift (ctx : Env S d g e) : Env S (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  obtain ⟨t,atT,proper,hs⟩ := ctx _ _ atI
  refine ⟨_,by simp [atT],properRen (r := Nat.succ) proper (fun _ h => h),?_⟩
  intro yes
  obtain ⟨n,rfl⟩ := hs yes
  exact ⟨n,packageRename n⟩

private theorem envExtend (ctx : Env S d g e) (p : Proper d t) (allow : S a → ∃ n, t = packageTy n) :
    Env S d (a :: g) (t :: e) := by
  intro i v atI
  cases i with
  | zero => cases atI; exact ⟨_,rfl,p,allow⟩
  | succ i => exact ctx _ _ atI

private inductive Pending {V : Type} (edges : V → Option (V × V)) (sel low : V → Prop)
    (d : List Kind) (e : List Ty) : V → List Term → V → Prop where
  | nil : Pending edges sel low d e v [] v
  | cons : sel v → edges v = some (a,b) → Ready sel low d e u a →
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

private theorem consumePackage (lift : LiftTyping) (tail : Pending edges S L d e v us z)
    (h : SystemF d e m (packageTy n)) : ∃ k, SystemF d e (applyArgs m us) (packageTy k) := by
  induction tail generalizing m n with
  | nil => exact ⟨n,h⟩
  | cons _ _ ready _ ih =>
    obtain ⟨_,pt,hu⟩ := ready.1
    obtain ⟨j,hj⟩ := packageStep lift h hu pt
    exact ih hj

/-- A two-level assignment to the arrow-equation graph. Only an input used
    as a function can impose the last condition. -/
structure Split {V : Type} (edges : V → Option (V × V)) (prod use S L : V → Prop) : Prop where
  called : ∀ {v}, use v → S v
  body : ∀ {v a b}, prod v → S v → edges v = some (a,b) → S b
  output : ∀ {v a b}, L v → edges v = some (a,b) → L b
  input : ∀ {v a b}, prod v → S v → edges v = some (a,b) → S a → ¬L v ∧ L a

private theorem synth (lift : LiftTyping) (replay : Replay)
    (rules : Split edges prod use S L) (source : Incidence edges prod use g m v)
    (ctx : Env S d g e) (tail : Pending edges S L d e v us z) :
    Ready S L d e (applyArgs m us) z := by
  classical
  induction source generalizing d e us z with
  | @var g i v found =>
    obtain ⟨t,whereAt,proper,decl⟩ := ctx _ _ found
    cases tail with
    | nil =>
      refine ⟨⟨_,proper,.var whereAt proper⟩,?_⟩
      intro sel _
      obtain ⟨p,rfl⟩ := decl sel
      exact ⟨p,.var whereAt proper⟩
    | cons sel edge ready rest =>
      obtain ⟨p,rfl⟩ := decl sel
      obtain ⟨k,h⟩ := consumePackage lift (.cons sel edge ready rest)
        (SystemF.var whereAt proper)
      exact packed h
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
        obtain ⟨n,package⟩ := body.2 (rules.body made demand.1 edge) (rules.output demand.2 edge)
        have opened := openPackage package (t := Ty.var 1) (Proper.var rfl)
        apply packed (n := n+1)
        apply SystemF.gen
        apply SystemF.gen
        apply SystemF.lam (Proper.var rfl)
        simpa only [prefixRename,applyArgs,Ty.rename] using opened
      · have bodyCtx := envExtend ctx (a := a) (properPackage 0) (fun _ => ⟨0,rfl⟩)
        obtain ⟨t,pt,hb⟩ := (ih bodyCtx (.nil (v := b))).1
        exact ⟨⟨_, .arr (properPackage 0) pt, .lam (properPackage 0) hb⟩,
          fun hs hl => False.elim (demand ⟨hs,hl⟩)⟩
    | @cons _ nextA nextB u restArgs z selected called arg rest =>
      rw [edge] at called
      cases called
      have supplier : ∃ t, Proper d t ∧ SystemF d e u t ∧ (S a → ∃ n, t = packageTy n) := by
        by_cases yes : S a
        · obtain ⟨n,hu⟩ := arg.2 yes (rules.input made selected edge yes).2
          exact ⟨_,properPackage n,hu,fun _ => ⟨n,rfl⟩⟩
        · obtain ⟨_,pt,hu⟩ := arg.1
          exact ⟨_,pt,hu,fun hs => False.elim (yes hs)⟩
      obtain ⟨t,pt,hu,decl⟩ := supplier
      have body := ih (envExtend ctx pt decl) (pendingWeaken rest t)
      obtain ⟨outTy,pout,hout⟩ := body.1
      refine ⟨⟨outTy,pout,replay hout hu pt⟩,?_⟩
      intro hs hl
      obtain ⟨n,hn⟩ := body.2 hs hl
      exact ⟨n,replay hn hu pt⟩

/-- A selected lambda class with a selected binder. -/
def Conflict (edges : V → Option (V × V)) (prod S : V → Prop) (v : V) :=
  prod v ∧ S v ∧ ∃ a b, edges v = some (a,b) ∧ S a

/-- One conflicting input can feed another conflict using output edges only.
    A zero-length output path counts. -/
def Depends (edges : V → Option (V × V)) (prod S : V → Prop) (v j : V) :=
  Conflict edges prod S v ∧ Conflict edges prod S j ∧
    ∃ a b, edges v = some (a,b) ∧ Outputs edges a j

private def Low (edges : V → Option (V × V)) (prod S : V → Prop) (j : V) :=
  ∃ v a b, Conflict edges prod S v ∧ edges v = some (a,b) ∧ Outputs edges a j

private theorem splitOfSeparated (apart : ∀ v j, ¬ Depends edges prod (Required edges prod use) v j) :
    Split edges prod use (Required edges prod use) (Low edges prod (Required edges prod use)) := by
  refine ⟨fun h => .used h, fun made yes edge => .body yes made edge, ?_, ?_⟩
  · rintro v a b ⟨u,x,y,bad,hit,path⟩ edge
    exact ⟨u,x,y,bad,hit,path.snoc edge⟩
  · intro v a b made yes edge input
    have bad : Conflict edges prod (Required edges prod use) v := ⟨made,yes,a,b,edge,input⟩
    refine ⟨?_,v,a,b,bad,edge,.refl⟩
    rintro ⟨u,x,y,hu,hit,path⟩
    exact apart u v ⟨hu,bad,x,y,hit,path⟩

private theorem noSelf (fits : Q038SourceSemantics.Fits edges vals) :
    ¬ Depends edges prod S v v := by
  rintro ⟨_,_,a,b,hit,path⟩
  exact Q062LowLabels.noOutputReturn fits hit path

private theorem uniqueApart {V : Type} {edges : V → Option (V × V)} {prod S : V → Prop} {r : V} {vals : V → Q038SourceSemantics.Value} (fits : Q038SourceSemantics.Fits edges vals)
    (only : OnlyConflict edges S prod r) (u v : V) : ¬ Depends edges prod S u v := by
  intro dep
  obtain ⟨made,yes,a,b,hit,inp⟩ := dep.1
  obtain ⟨made',yes',a',b',hit',inp'⟩ := dep.2.1
  have ur := only made yes hit inp
  have vr := only made' yes' hit' inp'
  obtain rfl : u = v := ur.trans vr.symm
  exact noSelf fits dep

private theorem synthAtRoot (lift : LiftTyping) (replay : Replay) (rules : Split edges prod use S L)
    (term : Incidence edges prod use g m v) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  have env : Env S [] g (g.map (fun _ => packageTy 0)) := by
    intro i v found
    exact ⟨_,by simp [found],properPackage 0,fun _ => ⟨0,rfl⟩⟩
  exact (synth lift replay rules term env .nil).1

private theorem appsEq (m : Term) (us : List Term) : applyArgs m us = Q062SpineReplay.apps m us := by
  induction us generalizing m with
  | nil => rfl
  | cons u us ih => exact ih (.app m u)

private theorem replayTyping : Replay := by
  intro d a e b us t u hb hu pt
  rw [appsEq] at hb ⊢
  exact Q062SpineReplay.spineReplay hb hu pt

/-- Direct System F typing for any two-level assignment and any literal incidence derivation. -/
theorem graphSplit (source : Incidence edges prod use g m v) (rules : Split edges prod use S L) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t :=
  synthAtRoot (fun h => Q062SpineReplay.liftGen h) replayTyping rules source
/-- The graph may have any number of conflicts as long as their inputs do not
    reach any conflicting class along output-only paths. All raw redexes stay in place. -/
theorem graphSeparated (source : Incidence edges prod use g m v)
    (apart : ∀ i j, ¬ Depends edges prod (Required edges prod use) i j) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t :=
  graphSplit source (splitOfSeparated apart)

/-- A graph assignment coming from positive types rules out self-dependence,
    so at most one conflicting class always suffices for strict System F. -/
theorem graphOneConflict (source : Incidence edges prod use g m v)
    (fits : Q038SourceSemantics.Fits edges vals)
    (only : OnlyConflict edges (Required edges prod use) prod r) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t :=
  graphSeparated source (uniqueApart fits only)

/-- Apply the criterion to ordinary positive recursive typing. The graph
    certificate identifies the term sites represented by its vertices. -/
theorem positiveOneConflict {V : Type} {edges : V → Option (V × V)} {prod use : V → Prop}
    {g : List V} {m : Term} {v r : V} (source : Incidence edges prod use g m v)
    (pos : Positive.HasType ctx m ty) {repr : V → Q038SourceSemantics.Site m}
    (supports : Q038SourceSemantics.Supported m repr edges)
    (only : OnlyConflict edges (Required edges prod use) prod r) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  obtain ⟨sites,_,laws⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  exact graphOneConflict source (supports _ sites laws) only

/-- Every supported incidence graph of a separating subject contains two
    distinct conflicts, with an output-only path connecting input to head. -/
theorem separatorNeedsLinkedConflicts {V : Type} {edges : V → Option (V × V)} {prod use : V → Prop}
    {g : List V} {m : Term} {v : V} (source : Incidence edges prod use g m v)
    (pos : Positive.HasType ctx m ty) {repr : V → Q038SourceSemantics.Site m}
    (supports : Q038SourceSemantics.Supported m repr edges) (noTarget : ¬ Omega.Typable m) :
    ∃ i j, i ≠ j ∧ Depends edges prod (Required edges prod use) i j := by
  classical
  obtain ⟨sites,_,laws⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  have fits := supports _ sites laws
  apply Classical.byContradiction
  intro noPair
  have apart : ∀ i j, ¬ Depends edges prod (Required edges prod use) i j := by
    intro i j dep
    by_cases eq : i = j
    · cases eq
      exact noSelf fits dep
    · exact noPair ⟨i,j,eq,dep⟩
  obtain ⟨t,_,ht⟩ := graphSeparated source apart
  exact noTarget ⟨[],_,t,by simp +contextual [kindOf (properPackage (d := []) 0)],embed ht⟩

end Problem5.Work.Q062LayeredTyping
