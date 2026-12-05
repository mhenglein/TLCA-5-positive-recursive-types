import Problem5.Work.Q078UnaryPackage
import Problem5.Work.Q016Identity

namespace Problem5.Work.Q080PrefixContexts

open Omega Q043ConsumerSets Q048OpenTails
open Q016Identity (nest)

/-- The environments after introducing n arbitrary proper input types, from outside inward. -/
def kinds : Nat → List Kind → List Kind
  | 0, d => d
  | n+1, d => kinds n (.star :: d)

def ctx : Nat → List Ty → List Ty
  | 0, g => g
  | n+1, g => ctx n (.var 0 :: g.map (Ty.rename Nat.succ))

def lift : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => lift n (t.rename Nat.succ)

theorem close (n : Nat) (h : SystemF (kinds n d) (ctx n g) m (lift n t)) :
    SystemF d g (nest n m) (prefixTy n t) := by
  induction n generalizing d g t with
  | zero => exact h
  | succ n ih =>
    have inner := ih (d := .star :: d) (g := .var 0 :: g.map (Ty.rename Nat.succ))
      (t := t.rename Nat.succ) h
    exact .gen (.lam (.var rfl) (by simpa only [prefixRen] using inner))

theorem liftProper (p : Proper d t) (n : Nat) : Proper (kinds n d) (lift n t) := by
  induction n generalizing d t with
  | zero => exact p
  | succ n ih => exact ih (properRen (r := Nat.succ) p (fun _ h => h))

theorem existing (h : g[i]? = some t) (n : Nat) :
    (ctx n g)[n+i]? = some (lift n t) := by
  induction n generalizing g i t with
  | zero => simpa [ctx,lift] using h
  | succ n ih =>
    have h' : (Ty.var 0 :: g.map (Ty.rename Nat.succ))[i+1]? = some (t.rename Nat.succ) := by simp [h]
    simpa only [Nat.succ_add,Nat.add_succ,ctx,lift] using ih h'

theorem introduced (n : Nat) (i : Nat) (hi : i < n) (g : List Ty) (d : List Kind) :
    ∃ t, (ctx n g)[i]? = some t ∧ Proper (kinds n d) t := by
  induction n generalizing d g i with
  | zero => omega
  | succ n ih =>
    by_cases inside : i < n
    · exact ih _ inside _ _
    · have eq : i = n := by omega
      subst i
      have fresh : (Ty.var 0 :: g.map (Ty.rename Nat.succ))[0]? = some (.var 0) := rfl
      exact ⟨_,by simpa only [ctx,Nat.add_zero] using existing fresh n,liftProper (d := .star :: d) (Proper.var (i := 0) rfl) n⟩

theorem liftPrefix (k n : Nat) (t : Ty) : lift n (prefixTy k t) = prefixTy k (lift n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simpa only [lift,prefixRen] using ih (t.rename Nat.succ)

theorem liftClosed (stable : t.rename Nat.succ = t) (n : Nat) : lift n t = t := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [lift,stable] using ih

/-- Wrap a body whose returned input has a known prefix. Each other leading binder
    receives its own fresh arbitrary proper type and may occur bare in the body. -/
theorem around (pre post D H : Nat) (b : Term)
    (body : ∀ {d g t}, Proper d t →
      (∀ i, i < pre+1+post → ∃ a, g[i]? = some a ∧ Proper d a ∧ (i = post → a = prefixTy D t)) →
      SystemF d g b (prefixTy H t)) :
    SystemF d g (nest pre (.lam (nest post b))) (prefixTy pre (Q078UnaryPackage.callerScheme D (post+H))) := by
  let d0 := kinds pre d
  let g0 := ctx pre g
  let ds := Kind.star :: d0
  let base := Ty.var 0
  let gs := prefixTy D base :: g0.map (Ty.rename Nat.succ)
  have rp : Proper ds base := .var rfl
  have types (i : Nat) (hi : i < pre+1+post) :
      ∃ a, (ctx post gs)[i]? = some a ∧ Proper (kinds post ds) a ∧
        (i = post → a = prefixTy D (lift post base)) := by
    by_cases below : i < post
    · obtain ⟨t,loc,great⟩ := introduced post i below gs ds
      exact ⟨_,loc,great,fun eq => (Nat.ne_of_lt below eq).elim⟩
    by_cases atHead : i = post
    · subst i
      have start : gs[0]? = some (prefixTy D base) := rfl
      exact ⟨_,by simpa using existing start post,liftProper (properPrefix D rp) post,fun _ => liftPrefix D post base⟩
    · let j := i-(post+1)
      have less : j < pre := by dsimp [j]; omega
      obtain ⟨t,loc,pr⟩ := introduced pre j less g d
      have afterKind : Proper ds (t.rename Nat.succ) := properRen pr (fun _ h => h)
      have first : gs[j+1]? = some (t.rename Nat.succ) := by simp [gs,g0,loc]
      have index : post+(j+1) = i := by dsimp [j]; omega
      exact ⟨_,index ▸ existing first post,liftProper afterKind post,fun eq => (atHead eq).elim⟩
  have typed := body (liftProper rp post) types
  have inside : SystemF ds gs (nest post b) (prefixTy post (prefixTy H base)) :=
    close post (by rw [liftPrefix]; exact typed)
  have head : SystemF d0 g0 (.lam (nest post b)) (Q078UnaryPackage.callerScheme D (post+H)) := by
    apply SystemF.gen
    apply SystemF.lam (properPrefix D rp)
    simpa only [Q078UnaryPackage.prefixAdd] using inside
  apply close pre
  rwa [liftClosed (Q078UnaryPackage.generalCaller D (post+H)).stable]

end Problem5.Work.Q080PrefixContexts
