
/- Review excerpt from the Q099 open-context draft. Append to a scratch
   copy of Q091OpenMarked.lean only. See publication-and-branches.md. -/
namespace Problem5.Work.Q091OpenMarked

open Omega Q043ConsumerSets Q048OpenTails Q062OneConflict Q071ProducerEdges
open Q078PackageInterface (PackageCaller FirstInput)
open Q080DelayedTyping (Route)
open Q013 (renameTerm)
open Q062SpineReplay (apps liftGen spineReplay)

/-- `EnvExtra` extends the old package/caller declaration family with one
    caller-supplied family.  The old `Allowed` branch remains available for
    every ordinary binder; the extra branch is intended for a finite protocol
    declaration whose pending uses are replayed by `typingWithExtra`. -/
def EnvExtra (edges : V → V → V → Prop) (prod use sel : V → Prop)
    (extra : V → Ty → Prop) (protect : List Bool) (d : List Kind)
    (g : List V) (e : List Ty) : Prop :=
  ∀ (i : Nat) v, g[i]? = some v →
    ∃ t, e[i]? = some t ∧ Proper d t ∧
      (sel v → (Allowed edges prod use v t ∨ extra v t)) ∧
      (protect[i]? = some true → sel v → t = packageTy 0)

private theorem envExtraLift
    (ctx : EnvExtra edges prod use sel extra protect d g e)
    (extraRen : ∀ {v t}, extra v t → extra v (t.rename Nat.succ)) :
    EnvExtra edges prod use sel extra protect (.star :: d) g
      (e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  obtain ⟨t,atT,proper,allowed,guarded⟩ := ctx _ _ atI
  refine ⟨_,by simp [atT],properRen (r := Nat.succ) proper (fun _ h => h),?_,?_⟩
  · intro yes
    rcases allowed yes with ⟨old⟩ | extraAt
    · rcases old with ⟨n,rfl⟩ | ⟨k,base,rfl,scheme,route⟩
      · exact Or.inl (Or.inl ⟨n,packageRen n⟩)
      · rw [prefixRen,scheme.stable]
        exact Or.inl (Or.inr ⟨k,base,rfl,scheme,route⟩)
    · exact Or.inr (extraRen extraAt)
  · intro isProtected yes
    simpa only [packageRen] using congrArg (Ty.rename Nat.succ) (guarded isProtected yes)

private theorem envExtraExtend
    (ctx : EnvExtra edges prod use sel extra protect d g e)
    (flag : Bool) (p : Proper d t)
    (allow : sel a → (Allowed edges prod use a t ∨ extra a t))
    (guard : flag = true → sel a → t = packageTy 0) :
    EnvExtra edges prod use sel extra (flag :: protect) d (a :: g) (t :: e) := by
  intro i v atI
  cases i with
  | zero =>
      cases atI
      exact ⟨_,rfl,p,allow,by simpa using guard⟩
  | succ i =>
      obtain ⟨u,loc,pu,ua,ug⟩ := ctx _ _ atI
      exact ⟨_,by simpa using loc,pu,ua,by simpa using ug⟩

/-! The protocol extension keeps the old `Allowed` family unchanged.  Only a
    declaration in `extra` is delegated to the caller's pending-use theorem;
    all ordinary package/caller declarations follow the original replay. -/
private theorem synthExtra
    {V : Type} {edges : V → V → V → Prop} {prod use S L : V → Prop}
    {protect : List Bool} {g : List V} {k : Nat} {m : Term} {v : V}
    {d : List Kind} {e : List Ty} {us : List Term} {z : V}
    {extra : V → Ty → Prop}
    (extraRen : ∀ {v t}, extra v t → extra v (t.rename Nat.succ))
    (extraUse : ∀ {d : List Kind} {e : List Ty} {i : Nat} {g : List V}
      {v : V} {us : List Term} {z : V} {t : Ty},
      g[i]? = some v → e[i]? = some t → Proper d t → extra v t →
      Pending edges S L d e v us z →
      Ready S L d e (apps (.var i) us) z)
    (supplyExtra : ∀ {d : List Kind} {e : List Ty} {g : List V}
      {protect : List Bool} {u : Term} {t : Ty},
      (∀ {d e}, Env edges prod use S protect d g e →
        SystemF d e u t) →
      EnvExtra edges prod use S extra protect d g e →
        SystemF d e u t)
    (rules : Split edges prod use S L) (determ : FunctionalOn edges prod)
    (source : Marked edges prod use S protect g k m v)
    (ctx : EnvExtra edges prod use S extra protect d g e)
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
          intro sel low
          rcases allowed sel with ⟨old⟩ | extraAt
          · rcases old with ⟨p,rfl⟩ | ⟨_,_,rfl,_,route⟩
            · exact ⟨p,.var whereAt proper⟩
            · exact False.elim (route.high rules sel low)
          · exact (extraUse found whereAt proper extraAt (.nil (v := v))).2 sel low
      | cons sel edge ready rest =>
          rcases allowed sel with ⟨old⟩ | extraAt
          · rcases old with ⟨p,rfl⟩ | ⟨k',base,rfl,scheme,route⟩
            · obtain ⟨_,h⟩ := consumePackage (.cons sel edge ready rest)
                (SystemF.var whereAt proper)
              exact packed h
            · exact consumeDelayed route scheme rules determ
                (.cons sel edge ready rest) (.var whereAt proper)
          · exact extraUse found whereAt proper extraAt
              (.cons sel edge ready rest)
  | @lamZero protect g m v a b flag made edge body ih =>
      cases tail with
      | nil =>
          by_cases demand : S v ∧ L v
          · have free : ¬S a := fun yes =>
              (rules.input made demand.1 edge yes).1 demand.2
            have bodyCtx := envExtraLift (envExtraLift ctx extraRen) extraRen
            have bodyCtx := envExtraExtend bodyCtx flag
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
          · have bodyCtx := envExtraExtend ctx flag (a := a)
              (properPackage 0)
              (fun _ => Or.inl (Or.inl ⟨0,rfl⟩)) (fun _ _ => rfl)
            obtain ⟨t,pt,hb⟩ :=
              (ih bodyCtx (.nil (v := b)) rfl).1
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
          have bodyCtx := envExtraExtend ctx false pt (fun yes =>
            Or.inl (Or.inl (decl yes))) (by simp)
          have body := ih bodyCtx
            (pendingWeaken rest t) (by simpa using count)
          obtain ⟨outTy,pout,hout⟩ := body.1
          refine ⟨⟨outTy,pout,spineReplay hout hu pt⟩,?_⟩
          intro hs hl
          obtain ⟨n,hn⟩ := body.2 hs hl
          exact ⟨n,spineReplay hn hu pt⟩
  | @app protect g f u v a b k called edge fn arg ihf ihu =>
      have argReady := ihu ctx (.nil (v := a)) rfl
      exact ihf ctx
        (.cons (rules.called called) edge argReady tail)
        (by simpa using count)
  | @supply protect g m u v q n k t scheme value route body ih =>
      have pt := properPrefix k (scheme.proper (d := d))
      have bodyCtx := envExtraExtend ctx false pt
        (fun _ => Or.inl (Or.inr ⟨k,t,rfl,scheme,route⟩)) (by simp)
      have under := ih bodyCtx
        (pendingWeaken tail (prefixTy k t)) (by simpa using count)
      obtain ⟨out,pout,hout⟩ := under.1
      have operand := supplyExtra value ctx
      refine ⟨⟨out,pout,spineReplay hout operand pt⟩,?_⟩
      intro yes low
      obtain ⟨n,hn⟩ := under.2 yes low
      exact ⟨n,spineReplay hn operand pt⟩
  | @supplyPackage protect g m u v q n r value body ih =>
      have pt : Proper d (packageTy r) := properPackage r
      have bodyCtx := envExtraExtend ctx false pt (a := q)
        (fun _ => Or.inl (Or.inl ⟨r,rfl⟩)) (by simp)
      have under := ih bodyCtx
        (pendingWeaken tail (packageTy r)) (by simpa using count)
      obtain ⟨out,pout,hout⟩ := under.1
      have operand := supplyExtra value ctx
      refine ⟨⟨out,pout,spineReplay hout operand pt⟩,?_⟩
      intro yes low
      obtain ⟨n,hn⟩ := under.2 yes low
      exact ⟨n,spineReplay hn operand pt⟩

/-- Conditional replay requires lifting, use at each selected variable
    and preservation of the original supplier typings. -/
theorem typingWithExtra
    {V : Type} {edges : V → V → V → Prop} {prod use S L : V → Prop}
    {protect : List Bool} {g : List V} {m : Term} {v : V}
    {d : List Kind} {e : List Ty}
    {extra : V → Ty → Prop}
    (extraRen : ∀ {v t}, extra v t → extra v (t.rename Nat.succ))
    (extraUse : ∀ {d : List Kind} {e : List Ty} {i : Nat} {g : List V}
      {v : V} {us : List Term} {z : V} {t : Ty},
      g[i]? = some v → e[i]? = some t → Proper d t → extra v t →
      Pending edges S L d e v us z →
      Ready S L d e (apps (.var i) us) z)
    (supplyExtra : ∀ {d : List Kind} {e : List Ty} {g : List V}
      {protect : List Bool} {u : Term} {t : Ty},
      (∀ {d e}, Env edges prod use S protect d g e →
        SystemF d e u t) →
      EnvExtra edges prod use S extra protect d g e →
        SystemF d e u t)
    (source : Marked edges prod use S protect g 0 m v)
    (determ : FunctionalOn edges prod)
    (rules : Split edges prod use S L)
    (ctx : EnvExtra edges prod use S extra protect d g e) :
    ∃ t, Proper d t ∧ SystemF d e m t := by
  exact (synthExtra (extra := extra) extraRen extraUse supplyExtra rules determ source ctx
    (.nil (v := v)) rfl).1

end Problem5.Work.Q091OpenMarked
