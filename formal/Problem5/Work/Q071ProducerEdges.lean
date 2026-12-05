import Problem5.Work.Q041SingleProducer
import Problem5.Work.Q062LowLabels
import Problem5.Work.Q062OneConflict
import Problem5.Work.Q062SpineReplay

namespace Problem5.Work.Q071ProducerEdges

open Omega Q043ConsumerSets Q048OpenTails Q062OneConflict
open Q013 (renameTerm)
open Q062SpineReplay (apps liftGen spineReplay)
open Q062LowLabels (Outputs)
open Q045ConflictOrder (OnlyConflict)

/-- Alternate outgoing edges may annotate different calls to the same variable. -/
inductive Annotations {V : Type} (edge : V → V → V → Prop) (prod use : V → Prop) :
    List V → Term → V → Prop where
  | var : g[i]? = some v → Annotations edge prod use g (.var i) v
  | lam : prod v → edge v a b → Annotations edge prod use (a::g) m b →
      Annotations edge prod use g (.lam m) v
  | app : use v → edge v a b → Annotations edge prod use g f v → Annotations edge prod use g u a →
      Annotations edge prod use g (.app f u) b

/-- A value-producing lambda must agree with any call at its class. -/
def FunctionalOn (edge : V → V → V → Prop) (prod : V → Prop) :=
  ∀ {v a b x y}, prod v → edge v a b → edge v x y → a = x ∧ b = y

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
  exact ⟨n,packageRen n⟩

private theorem envExtend (ctx : Env S d g e) (p : Proper d t) (allow : S a → ∃ n, t = packageTy n) :
    Env S d (a :: g) (t :: e) := by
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

/-- A two-level assignment to the arrow-equation graph. Only an input used
    as a function can impose the last condition. -/
structure Split {V : Type} (edges : V → V → V → Prop) (prod use S L : V → Prop) : Prop where
  called : ∀ {v}, use v → S v
  body : ∀ {v a b}, prod v → S v → edges v a b → S b
  output : ∀ {v a b}, prod v → S v → L v → edges v a b → L b
  input : ∀ {v a b}, prod v → S v → edges v a b → S a → ¬L v ∧ L a

private theorem synth
    (rules : Split edges prod use S L) (determ : FunctionalOn edges prod)
    (source : Annotations edges prod use g m v)
    (ctx : Env S d g e) (tail : Pending edges S L d e v us z) :
    Ready S L d e (apps m us) z := by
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
      obtain ⟨k,h⟩ := consumePackage (.cons sel edge ready rest)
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
        obtain ⟨n,package⟩ := body.2 (rules.body made demand.1 edge) (rules.output made demand.1 demand.2 edge)
        have opened := openPackage package (t := Ty.var 1) (Proper.var rfl)
        apply packed (n := n+1)
        apply SystemF.gen
        apply SystemF.gen
        apply SystemF.lam (Proper.var rfl)
        simpa only [prefixRen,apps,Ty.rename] using opened
      · have bodyCtx := envExtend ctx (a := a) (properPackage 0) (fun _ => ⟨0,rfl⟩)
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
      have body := ih (envExtend ctx pt decl) (pendingWeaken rest t)
      obtain ⟨outTy,pout,hout⟩ := body.1
      refine ⟨⟨outTy,pout,spineReplay hout hu pt⟩,?_⟩
      intro hs hl
      obtain ⟨n,hn⟩ := body.2 hs hl
      exact ⟨n,spineReplay hn hu pt⟩

/-- Direct System F typing for any two-level assignment and any literal incidence derivation. -/
theorem typing (source : Annotations edges prod use g m v) (determ : FunctionalOn edges prod)
    (rules : Split edges prod use S L) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  have env : Env S [] g (g.map (fun _ => packageTy 0)) := by
    intro i v found
    exact ⟨_,by simp [found],properPackage 0,fun _ => ⟨0,rfl⟩⟩
  exact (synth rules determ source env .nil).1

/-- Selection propagates from an applied class to the output of each selected lambda. -/
inductive Need (edge : V → V → V → Prop) (prod use : V → Prop) : V → Prop where
  | call : use v → Need edge prod use v
  | result : Need edge prod use v → prod v → edge v a b → Need edge prod use b

/-- Only selected producers must package their result when they occur without an argument. -/
inductive Through (edge : V → V → V → Prop) (prod sel : V → Prop) : V → V → Prop where
  | refl : Through edge prod sel i i
  | next : prod i → sel i → edge i a b → Through edge prod sel b j → Through edge prod sel i j

private theorem throughSnoc (p : Through edge prod sel i j) (made : prod j) (yes : sel j) (hit : edge j a b) :
    Through edge prod sel i b := by
  induction p with
  | refl => exact .next made yes hit .refl
  | next hp hy he _ ih => exact .next hp hy he (ih made yes hit)

def ConflictAt (edge : V → V → V → Prop) (prod sel : V → Prop) (i a b : V) :=
  prod i ∧ sel i ∧ edge i a b ∧ sel a

/-- Both heads conflict. Between the first input and the second head one
    traverses only outputs of selected classes that have lambda producers. -/
def Link (edge : V → V → V → Prop) (prod sel : V → Prop) (i j : V) :=
  ∃ a b c k, ConflictAt edge prod sel i a b ∧ ConflictAt edge prod sel j c k ∧ Through edge prod sel a j

private def Low (edge : V → V → V → Prop) (prod sel : V → Prop) (v : V) :=
  ∃ head a b, ConflictAt edge prod sel head a b ∧ Through edge prod sel a v

theorem splitOfNoLink (none : ∀ i j, ¬Link edge prod (Need edge prod use) i j) :
    ∃ L, Split edge prod use (Need edge prod use) L := by
  refine ⟨Low edge prod (Need edge prod use),?_⟩
  refine ⟨fun h => .call h,fun made yes hit => .result yes made hit,?_,?_⟩
  · rintro j a b made yes ⟨v,x,y,bad,path⟩ hit
    exact ⟨v,x,y,bad,throughSnoc path made yes hit⟩
  · intro v a b made yes hit inside
    have bad : ConflictAt edge prod (Need edge prod use) v a b := ⟨made,yes,hit,inside⟩
    refine ⟨?_,v,a,b,bad,.refl⟩
    rintro ⟨j,x,y,hj,p⟩
    exact none j v ⟨x,y,a,b,hj,bad,p⟩

theorem noLinkTyping (ann : Annotations edge prod use g m v) (det : FunctionalOn edge prod)
    (none : ∀ i j, ¬Link edge prod (Need edge prod use) i j) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  obtain ⟨_,rules⟩ := splitOfNoLink none
  exact typing ann det rules

open Q038SourceSemantics (Value arrow)
def Realized (edge : V → V → V → Prop) (vals : V → Value) :=
  ∀ {i a b}, edge i a b → vals i = arrow (vals a) (vals b)

private theorem semanticPath (p : Through edge prod sel i j) (real : Realized edge vals) :
    Q062LowLabels.Outputs Q041SingleProducer.edge (vals i) (vals j) := by
  induction p with
  | refl => exact .refl
  | next _ _ e _ ih => exact .next (Q041SingleProducer.edgeSpec (real e)) ih

theorem noSelfLink (real : Realized edge vals) : ¬Link edge prod sel i i := by
  rintro ⟨a,b,_,_,bad,_,p⟩
  exact Q062LowLabels.noOutputReturn (vals := id) (fun _ _ _ h => Q041SingleProducer.edgeSound h)
    (Q041SingleProducer.edgeSpec (real bad.2.2.1)) (semanticPath p real)

theorem oneConflictTyping {V : Type} {edge : V → V → V → Prop} {prod use : V → Prop} {r v : V}
    {g : List V} {m : Term} {vals : V → Value}
    (ann : Annotations edge prod use g m v) (det : FunctionalOn edge prod) (real : Realized edge vals)
    (only : ∀ {i a b}, ConflictAt edge prod (Need edge prod use) i a b → i = r) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  apply noLinkTyping ann det
  intro i j link
  obtain ⟨a,b,c,k,bad,other,path⟩ := link
  obtain rfl : i = j := (only bad).trans (only other).symm
  exact noSelfLink (edge := edge) (prod := prod) (sel := Need edge prod use) (vals := vals)
    (i := i) real ⟨a,b,c,k,bad,other,path⟩

/-- Every realized annotation of a separator retains a link between two distinct producers. -/
theorem separatorNeedsProducerLink {V : Type} {edge : V → V → V → Prop} {prod use : V → Prop}
    {g : List V} {m : Term} {v : V} {vals : V → Value}
    (ann : Annotations edge prod use g m v) (det : FunctionalOn edge prod)
    (real : Realized edge vals) (noTarget : ¬ Omega.Typable m) :
    ∃ i j, i ≠ j ∧ Link edge prod (Need edge prod use) i j := by
  classical
  apply Classical.byContradiction
  intro absent
  have apart : ∀ i j, ¬Link edge prod (Need edge prod use) i j := by
    intro i j link
    by_cases same : i = j
    · subst j
      exact noSelfLink (edge := edge) (prod := prod) (sel := Need edge prod use)
        (vals := vals) (i := i) real link
    · exact absent ⟨i,j,same,link⟩
  obtain ⟨t,_,typed⟩ := noLinkTyping ann det apart
  exact noTarget ⟨[],_,t,by simp +contextual [kindOf (properPackage (d := []) 0)],embed typed⟩

end Problem5.Work.Q071ProducerEdges
