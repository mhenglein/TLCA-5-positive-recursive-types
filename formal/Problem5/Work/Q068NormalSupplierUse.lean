import Problem5.Work.Q068NormalSupplier

namespace Problem5.Work.Q068NormalSupplierUse

open Omega Q006Confluence Q068NormalSupplier
open Q010 (unary)
open Q048OpenTails (packageTy prefixTy prefixRen)
open Q062SpineReplay (apps)

private theorem prefixSub (n : Nat) (b : Ty) (s : Nat → Ty) :
    (prefixTy n b).subst s = prefixTy n (b.subst s) := by
  induction n generalizing s b with
  | zero => rfl
  | succ _ ih => simp only [prefixTy,Ty.subst,liftSub,tySR,← ih b s,tyRS]

private theorem packSub (n : Nat) (F : Ty) (s : Nat → Ty) :
    (pack n F).subst s = pack n (F.subst s) := by
  simp only [pack,Ty.subst,prefixSub,tySR,tyRS,liftSub]

private theorem arrowsSub (D : Nat) (fs : List Ty) (out : Ty) (s : Nat → Ty) :
    (fs.foldl (fun t F => Ty.arr (pack D F) t) out).subst s =
    (fs.map (Ty.subst s)).foldl (fun t F => Ty.arr (pack D F) t) (out.subst s) := by
  induction fs generalizing out with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.foldl_cons,ih,Ty.subst,packSub]

private theorem signatureSub (D m j : Nat) (fs : List Ty) (s : Nat → Ty) :
    (signature D m j fs).subst s = signature D m j (fs.map (Ty.subst s)) := by
  simp only [signature,arrowsSub,packSub]
  congr 2
  simp only [familyAt,List.getElem?_map]
  cases fs[j]? <;> rfl

private theorem schemeSub (D m j n : Nat) (fs : List Ty) (s : Nat → Ty) :
    (scheme D m j n fs).subst s = scheme D m j n (fs.map (Ty.subst s)) := by
  induction n generalizing fs s with
  | zero => exact signatureSub D m j fs s
  | succ n ih =>
    simp only [scheme,Ty.subst,ih,List.map_cons,List.map_map,Function.comp_def,liftSub,tySR,tyRS]

/-- Specialize all leading constructors on an arbitrary operator declaration.
    The choices are in application order, outermost binder first. -/
theorem specialize (Fs : List Ty) (kinds : ∀ F ∈ Fs, HasKind d F unary)
    (op : HasType d g f (scheme D m j Fs.length known)) :
    HasType d g f (signature D m j (Fs.reverse ++ known)) := by
  induction Fs generalizing known with
  | nil => exact op
  | cons F Fs ih =>
    have one := op.inst (kinds F (by simp))
    have mapId : known.map (fun x : Ty => x) = known := List.map_id known
    have rest : HasType d g f (scheme D m j Fs.length (F :: known)) := by
      simpa only [instantiate,schemeSub,List.map_cons,Ty.subst,List.map_map,Function.comp_def,
        tySR,tyIdentity,mapId] using one
    simpa [List.reverse_cons,List.append_assoc] using ih (fun G h => kinds G (by simp [h])) rest

/-- F(R) = prefix_p R. Its offset p is chosen independently per binder and use. -/
def offset (p : Nat) : Ty := .abs .star (prefixTy p (.var 0))

private theorem offsetKind (p : Nat) : HasKind d (offset p) unary :=
  .abs (Q043ConsumerSets.kindOf (Q048OpenTails.properPrefix p (.var rfl)))

private theorem prefixAdd (n p : Nat) (t : Ty) : prefixTy n (prefixTy p t) = prefixTy (n+p) t := by
  induction n with
  | zero => simp [prefixTy]
  | succ n ih => simp [prefixTy,Nat.succ_add,ih]

private theorem prefixConv (n : Nat) (h : Conv a b) : Conv (prefixTy n a) (prefixTy n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .all (.arr .refl (Q023Normalization.convRename ih Nat.succ))

theorem offsetPackage (n p : Nat) : Conv (pack n (offset p)) (packageTy (n+p)) := by
  apply Conv.all
  rw [←prefixAdd]
  apply prefixConv
  exact Conv.beta.trans (by simp [Ty.rename,prefixRen,instantiate,prefixSub,Ty.subst]; exact .refl)

/-- Universality over the final return lets a smaller ordinary package meet a larger demand. -/
theorem promote (h : HasType d g m (packageTy n)) (enough : n ≤ k) : HasType d g m (packageTy k) := by
  have lifted := Q015Reduction.typeLiftFull h .star
  have tail := Q043ConsumerSets.kindOf (Q048OpenTails.properPrefix (k-n)
    (Q043ConsumerSets.Proper.var (i := 0) (d := .star :: d) rfl))
  have use := lifted.inst tail
  apply HasType.gen
  simpa [packageTy,Ty.rename,prefixRen,instantiate,prefixSub,Ty.subst,upRen,prefixAdd,
    Nat.add_sub_cancel' enough] using use


private def actualFamily (D : Nat) (q : Nat × Term) := offset (q.1-D)

private theorem feed (qs : List (Nat × Term))
    (args : ∀ q ∈ qs, HasType d g q.2 (packageTy q.1))
    (op : HasType d g f ((qs.map (actualFamily D)).foldl (fun t F => Ty.arr (pack D F) t) out)) :
    HasType d g (apps f (qs.reverse.map Prod.snd)) out := by
  induction qs generalizing out with
  | nil => exact op
  | cons q qs ih =>
    have mid := ih (out := Ty.arr (pack D (actualFamily D q)) out)
      (fun r mem => args r (by simp [mem])) op
    have given := promote (args q (by simp)) (k := D+(q.1-D)) (by omega)
    have arg : HasType d g q.2 (pack D (actualFamily D q)) :=
      .conv given (offsetPackage D (q.1-D)).sym (packKind D (offsetKind _))
    simpa [List.reverse_cons,apps,Q062SpineReplay.apps_append] using mid.app arg

/-- Use a single supplier declaration at arbitrary incoming ranks.
    The list is in de Bruijn order (index zero is the last supplied argument).
    An input below D is promoted, and an input above D retains its excess
    across the m calls of the selected head. -/
theorem applyPackages (qs : List (Nat × Term)) (index : j < qs.length)
    (op : HasType d g f (scheme D m j qs.length []))
    (args : ∀ q ∈ qs, HasType d g q.2 (packageTy q.1)) :
    HasType d g (apps f (qs.reverse.map Prod.snd))
      (packageTy ((D-m) + (qs[j].1-D))) := by
  let fs := qs.map (actualFamily D)
  have valid : ∀ F ∈ fs.reverse, HasKind d F unary := by
    intro F mem
    have src : F ∈ qs.map (actualFamily D) := List.mem_reverse.mp mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp src
    exact offsetKind _
  have ht := specialize fs.reverse valid (known := []) (by simpa [fs] using op)
  have fn : HasType d g f (signature D m j fs) := by simpa using ht
  have result := feed qs args fn
  have atHead : familyAt fs j = actualFamily D qs[j] := by
    simp [familyAt,fs,List.getElem?_eq_getElem index]
  rw [atHead] at result
  exact .conv result (offsetPackage _ _) (Q043ConsumerSets.kindOf (Q048OpenTails.properPackage _))

end Problem5.Work.Q068NormalSupplierUse
