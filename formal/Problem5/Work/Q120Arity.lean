import Problem5.Work.Q115ShapeTyping
import Problem5.Work.Q015Reduction

namespace Problem5.Work.Q120Arity
open Omega
open Q015Reduction (Good goodConsFull genGoodFull)
open Q001Basis (InScope)
open Q115ShapeTyping (Shape shape)
open Q039LinearExpansion (nodes)

/-- Power n a gives n successive applications at arbitrary input types.
The result after an application may depend on the chosen input type. -/
private inductive Power : Nat → Ty → Prop where
  | zero : Power 0 a
  | more : Power n b → Power (n+1) (.all .star (.arr (.var 0) b))

private theorem down (e : Power n a) (le : i ≤ n) : Power i a := by
  induction e generalizing i with
  | zero => have : i = 0 := by omega
            exact this ▸ Power.zero
  | more h ih =>
    cases i with
    | zero => exact .zero
    | succ => exact .more (ih (by omega))

private theorem stable (e : Power n a) (s : Nat → Ty) : Power n (a.subst s) := by
  induction e generalizing s with
  | zero => exact .zero
  | more h ih => exact .more (ih (liftSub s))

private def canonical : Nat → Ty
  | 0 => .all .star (.var 0)
  | n+1 => .all .star (.arr (.var 0) (canonical n))

private theorem canonicalKind (n : Nat) : HasKind d (canonical n) .star := by
  induction n generalizing d with
  | zero => exact .all (.var rfl)
  | succ n ih => exact .all (.arr (.var rfl) ih)

private theorem canonicalPower (n : Nat) : Power n (canonical n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .more ih

/-- Use a common lower bound on the power of every declaration.
Under a lambda try a fresh type variable first, then a fixed domain. -/
def rank (r : Nat) : Shape → Option Nat
  | .var => some r
  | .lam b =>
    match rank 0 b with
    | some n => some (n+1)
    | none => (rank r b).map (fun _ => 0)
  | .app (.lam b) u => (rank r u).bind fun n => rank (min n r) b
  | .app f u => do
    let n ← rank r f
    let _ ← rank r u
    if n == 0 then none else some (n-1)

private def Context (r : Nat) (g : List Ty) := ∀ a ∈ g, Power r a

private theorem cons (gok : Context r g) (pin : Power n a) :
    Context (min n r) (a::g) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact down pin (Nat.min_le_left ..)
  · exact down (gok _ h) (Nat.min_le_right ..)

private def Result (d : List Kind) (g : List Ty) (m : Term) (r : Nat) :=
  ∃ a, HasType d g m a ∧ Power r a

private theorem invoke (hf : Result d g f (n+1)) (hu : Result d g u i) :
    Result d g (.app f u) n := by
  obtain ⟨t,ht,pt⟩ := hf
  obtain ⟨a,ha,_⟩ := hu
  cases pt with
  | more p =>
    exact ⟨_,.app (.inst ht (Q012.resultKind ha)) ha,stable p _⟩

private theorem sound (m : Term) (enough : nodes m ≤ fuel) (gok : Good d g)
    (sc : InScope g.length m) (ctx : Context r g)
    (hit : rank r (shape m) = some n) : Result d g m n := by
  induction fuel generalizing m d g r n with
  | zero => cases m <;> simp [nodes] at enough
  | succ fuel ih =>
    cases m with
    | var i =>
      cases hit
      have atI := List.getElem?_eq_getElem (l := g) (i := i) sc
      exact ⟨_,.var atI (gok _ _ atI),ctx _ (List.mem_of_getElem? atI)⟩
    | lam b =>
      rw [shape,rank] at hit
      rw [nodes] at enough
      split at hit
      next j success =>
        cases hit
        have ext := goodConsFull (a := .var 0) (.var rfl) (genGoodFull gok .star)
        obtain ⟨_,h,p⟩ := ih b (by omega) ext (by simpa [InScope] using sc)
          (fun _ _ => .zero) success
        exact ⟨_,.gen (.lam (.var rfl) h),.more p⟩
      next =>
        obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
        have ext := goodConsFull (canonicalKind r) gok
        obtain ⟨_,h,_⟩ := ih b (by omega) ext sc
          (by simpa using cons ctx (canonicalPower r)) ok
        exact ⟨_,.lam (canonicalKind _) h,.zero⟩
    | app f u =>
      rw [nodes] at enough
      have applyBoth (ok : ((rank r (shape f)).bind fun i =>
          (rank r (shape u)).bind fun _ => if i == 0 then none else some (i-1)) = some n) :
          Result d g (.app f u) n := by
        obtain ⟨i,left,rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨j,right,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases i with
        | zero => contradiction
        | succ i =>
          have : i = n := by simpa using eq
          subst n
          exact invoke (ih f (by omega) gok sc.1 ctx left) (ih u (by omega) gok sc.2 ctx right)
      cases f with
      | lam b =>
        rw [shape,shape,rank] at hit
        obtain ⟨j,arg,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨_,h,p⟩ := ih u (by omega) gok sc.2 ctx arg
        rw [nodes] at enough
        have kind := Q012.resultKind h
        obtain ⟨_,hb,pb⟩ := ih b (by omega) (goodConsFull kind gok) sc.1 (cons ctx p) rest
        exact ⟨_,.app (.lam kind hb) h,pb⟩
      | app | var => exact applyBoth hit

theorem typable (sc : InScope 0 m) (hit : (rank r (shape m)).isSome = true) :
    Typable m := by
  obtain ⟨_,hr⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨_,typed,_⟩ := sound m (Nat.le_refl _) (g := []) (d := []) (by simp [Good])
    sc (by simp [Context]) hr
  exact ⟨[],[],_,by simp,typed⟩

end Problem5.Work.Q120Arity
