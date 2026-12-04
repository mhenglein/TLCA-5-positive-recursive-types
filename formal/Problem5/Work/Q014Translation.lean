import Problem5.Omega
import Problem5.Positive

namespace Problem5.Work.Q014Translation

open Omega

/-- A consumer can demand n further D-arguments before observing a tail. -/
def prefixTy (q : Ty) : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => .arr q (prefixTy q n t)

private theorem prefixKind (hq : HasKind d q .star) (ht : HasKind d t .star) (n : Nat) :
    HasKind d (prefixTy q n t) .star := by
  induction n with
  | zero => exact ht
  | succ n ih => exact .arr hq ih

private theorem prefixAdd (q : Ty) (n m : Nat) (t : Ty) :
    prefixTy q (n+m) t = prefixTy q n (prefixTy q m t) := by
  induction n with
  | zero => simp [prefixTy]
  | succ n ih => simp [Nat.succ_add, prefixTy, ih]

/-- The higher-kinded selector returns the branch specified by its index.
    All three type applications erase. -/
private abbrev mapKind := Kind.arr .star .star
abbrev choiceKind := Kind.arr .star mapKind

private def twice (t : Ty) := (t.rename Nat.succ).rename Nat.succ
private def thrice (t : Ty) := (twice t).rename Nat.succ
private abbrev atPair (b x y : Ty) := Ty.app (.app b x) y

def selectorTy (b : Ty) : Ty :=
  .all mapKind (.all .star (.all .star
    (.arr (.app (.var 2) (.var 1))
      (.arr (.app (.var 2) (.var 0))
        (.app (.var 2) (atPair (thrice b) (.var 1) (.var 0)))))))

private theorem cancel (t : Ty) (r : Nat → Nat) (s : Nat → Ty)
    (h : ∀ i, s (r i) = .var i) : (t.rename r).subst s = t := by
  induction t generalizing r s with
  | var i => exact h i
  | arr _ _ ha hb | app _ _ ha hb => simp [Ty.rename, Ty.subst, ha r s h, hb r s h]
  | abs _ _ ih | all _ _ ih =>
    simp only [Ty.rename, Ty.subst]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => simp [upRen, liftSub, h, Ty.rename]

private theorem renTwice (t : Ty) (r s : Nat → Nat) :
    (t.rename r).rename s = t.rename (s ∘ r) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ h j | app _ _ h j => simp [Ty.rename,h,j]
  | abs _ _ h | all _ _ h =>
    simp only [Ty.rename,h]
    congr 2
    funext i
    cases i <;> rfl

private theorem weakenKind (h : HasKind d t k)
    (r : Nat → Nat) (lookup : ∀ i k, d[i]? = some k → e[r i]? = some k) :
    HasKind e (t.rename r) k := by
  induction h generalizing e r with
  | var atI => exact .var (lookup _ _ atI)
  | arr _ _ a b => exact .arr (a _ lookup) (b _ lookup)
  | app _ _ a b => exact .app (a _ lookup) (b _ lookup)
  | all _ ih | abs _ ih =>
    first | apply HasKind.all | apply HasKind.abs
    apply ih
    intro i _ eq
    cases i with
    | zero => exact eq
    | succ n => exact lookup _ _ eq

/-- The same selector assumption is specialized at the requested result context. -/
theorem specialize (h : HasType d g c (selectorTy b)) (hf : HasKind d f mapKind)
    (hx : HasKind d x .star) (hy : HasKind d y .star) :
    HasType d g c (.arr (.app f x) (.arr (.app f y) (.app f (atPair b x y)))) := by
  have h1 := HasType.inst h hf
  have h2 := HasType.inst h1 hx
  have h3 := HasType.inst h2 hy
  let put := fun (a : Ty) => fun | 0 => a | i+1 => Ty.var i
  have drop1 (t a : Ty) : (t.rename Nat.succ).subst (put a) = t :=
    cancel t _ _ (fun _ => rfl)
  have drop2 (t a : Ty) : (twice t).subst (liftSub (put a)) = t.rename Nat.succ := by
    rw [twice, renTwice]
    have eq : Nat.succ ∘ Nat.succ = upRen Nat.succ ∘ Nat.succ := by funext i; rfl
    rw [eq, ← renTwice]
    exact cancel _ _ _ (fun i => by cases i <;> rfl)
  have drop3 (t a : Ty) : (thrice t).subst (liftSub (liftSub (put a))) = twice t := by
    have eq : (thrice t) = (twice t).rename (upRen (upRen Nat.succ)) := by
      simp only [thrice, twice, renTwice]
      rfl
    rw [eq]
    exact cancel _ _ _ (fun i => by cases i with
      | zero => rfl
      | succ i => cases i <;> rfl)
  let fAt := (((twice f).subst (liftSub (put x))).subst (put y))
  let bAt := ((((thrice b).subst (liftSub (liftSub (put f)))).subst
    (liftSub (put x))).subst (put y))
  let xAt := (x.rename Nat.succ).subst (put y)
  change HasType d g c (.arr (.app fAt xAt) (.arr (.app fAt y) (.app fAt (atPair bAt xAt y)))) at h3
  simpa only [fAt, bAt, xAt, drop3, drop2, drop1] using h3

private def prefixMap (q : Ty) (n : Nat) : Ty :=
  .abs .star (prefixTy (q.rename Nat.succ) n (.var 0))

private theorem prefixMapKind (hq : HasKind d q .star) (n : Nat) :
    HasKind d (prefixMap q n) mapKind :=
  .abs (prefixKind (weakenKind hq Nat.succ (fun _ _ found => found)) (.var rfl) n)

private theorem prefixBeta (q : Ty) (n : Nat) (t : Ty) :
    Conv (.app (prefixMap q n) t) (prefixTy q n t) := by
  apply Conv.trans Conv.beta
  have back : instantiate (q.rename Nat.succ) t = q :=
    cancel q Nat.succ _ (fun _ => rfl)
  have eq : instantiate (prefixTy (q.rename Nat.succ) n (.var 0)) t = prefixTy q n t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change Ty.arr (instantiate (q.rename Nat.succ) t) _ = Ty.arr q _
      rw [back]
      exact congrArg (Ty.arr q) ih
  rw [eq]
  exact .refl

inductive Expr where
  | seed (m : Term)
  | push (body : Expr)
  | peel (stream : Expr) (argument : Term)
  | select (selector : Term) (first second : Expr)

def Expr.term : Expr → Term
  | .seed m => m
  | .push p => .lam p.term
  | .peel p u => .app p.term u
  | .select c p s => .app (.app c p.term) s.term

/-- Largest prefix needed from any seed to guarantee n outgoing arguments. -/
def Expr.need : Expr → Nat → Nat
  | .seed _, n => n
  | .push p, n => p.need (n - 1)
  | .peel p _, n => p.need (n+1)
  | .select _ p s, n => max (p.need n) (s.need n)

/-- Leaves in a common target environment. Different seed tails and different
    selector indices are allowed. A push binds an actual argument of type q. -/
inductive Supplies (d : List Kind) (q : Ty) (depth : Nat) : List Ty → Expr → Prop where
  | seed : HasKind d t .star → HasType d g m (prefixTy q depth t) → Supplies d q depth g (.seed m)
  | push : Supplies d q depth (q :: g) p → Supplies d q depth g (.push p)
  | peel : Supplies d q depth g p → HasType d g u q → Supplies d q depth g (.peel p u)
  | select : HasKind d b choiceKind → HasType d g c (selectorTy b) →
      Supplies d q depth g p → Supplies d q depth g s → Supplies d q depth g (.select c p s)

private theorem selectPrefix (hc : HasType d g c (selectorTy b)) (hb : HasKind d b choiceKind)
    (hq : HasKind d q .star) (hx : HasKind d x .star) (hy : HasKind d y .star)
    (tx : HasType d g m (prefixTy q n x)) (ty : HasType d g u (prefixTy q n y)) :
    HasType d g (.app (.app c m) u) (prefixTy q n (atPair b x y)) := by
  have out := HasKind.app (HasKind.app hb hx) hy
  have map := prefixMapKind hq n
  have selector := specialize hc map hx hy
  have left := HasType.conv tx (prefixBeta q n x).sym (HasKind.app map hx)
  have right := HasType.conv ty (prefixBeta q n y).sym (HasKind.app map hy)
  exact .conv (.app (.app selector left) right) (prefixBeta q n _) (prefixKind hq out n)

theorem streamTranslation (h : Supplies d q depth g p) (hq : HasKind d q .star)
    (enough : p.need n ≤ depth) :
    ∃ t, HasKind d t .star ∧ HasType d g p.term (prefixTy q n t) := by
  induction h generalizing n with
  | @seed t g m ht hm =>
    change n ≤ depth at enough
    have eq : depth = n + (depth - n) := by omega
    rw [eq, prefixAdd] at hm
    exact ⟨_, prefixKind hq ht (depth-n), hm⟩
  | @push g p _ ih =>
    cases n with
    | zero =>
      obtain ⟨t, ht, typed⟩ := ih (n := 0) enough
      exact ⟨.arr q t, .arr hq ht, .lam hq typed⟩
    | succ n =>
      obtain ⟨t, ht, typed⟩ := ih (n := n) enough
      exact ⟨t, ht, .lam hq typed⟩
  | peel _ hu ih =>
    obtain ⟨t, ht, typed⟩ := ih (n := n+1) enough
    exact ⟨t, ht, .app typed hu⟩
  | @select b g c p s hb hc _ _ ihp ihs =>
    obtain ⟨hp, hs⟩ := Nat.max_le.mp enough
    obtain ⟨x, hx, tx⟩ := ihp hp
    obtain ⟨y, hy, ty⟩ := ihs hs
    exact ⟨_, .app (.app hb hx) hy, selectPrefix hc hb hq hx hy tx ty⟩

def leftIndex := Ty.abs .star (.abs .star (.var 1))
def rightIndex := Ty.abs .star (.abs .star (.var 0))

private theorem selectorKind (hb : HasKind d b choiceKind) : HasKind d (selectorTy b) .star := by
  have h1 : HasKind (mapKind :: d) (b.rename Nat.succ) choiceKind :=
    weakenKind hb _ (fun _ _ h => h)
  have h2 : HasKind (.star :: mapKind :: d) (twice b) choiceKind :=
    weakenKind h1 Nat.succ (fun _ _ h => h)
  have h3 : HasKind (.star :: .star :: mapKind :: d) (thrice b) choiceKind :=
    weakenKind h2 Nat.succ (fun _ _ h => h)
  exact .all (.all (.all (.arr (.app (.var rfl) (.var rfl)) (.arr (.app (.var rfl) (.var rfl))
    (.app (.var rfl) (.app (.app h3 (.var rfl)) (.var rfl)))))))

private theorem leftKind : HasKind d leftIndex choiceKind := .abs (.abs (.var rfl))
private theorem rightKind : HasKind d rightIndex choiceKind := .abs (.abs (.var rfl))

def second : Term := .lam (.lam (.var 0))

theorem leftSelector : HasType d g Term.kestrel (selectorTy leftIndex) := by
  apply HasType.gen; apply HasType.gen; apply HasType.gen
  apply HasType.lam (.app (.var rfl) (.var rfl)); apply HasType.lam (.app (.var rfl) (.var rfl))
  have indexEq : Conv (atPair leftIndex (.var 1) (.var 0)) (.var 1) := by
    apply Conv.trans (Conv.app (Conv.beta (k := .star) (b := .abs .star (.var 1)) (a := .var 1)) .refl)
    exact Conv.beta (k := .star) (b := .var 2) (a := .var 0)
  exact .conv (.var (i := 1) rfl (.app (.var rfl) (.var rfl)))
    (.app .refl indexEq.sym)
    (.app (.var rfl) (.app (.app leftKind (.var rfl)) (.var rfl)))

theorem rightSelector : HasType d g second (selectorTy rightIndex) := by
  apply HasType.gen; apply HasType.gen; apply HasType.gen
  apply HasType.lam (.app (.var rfl) (.var rfl)); apply HasType.lam (.app (.var rfl) (.var rfl))
  have indexEq : Conv (atPair rightIndex (.var 1) (.var 0)) (.var 0) := by
    apply Conv.trans (Conv.app (Conv.beta (k := .star) (b := .abs .star (.var 0)) (a := .var 1)) .refl)
    exact Conv.beta (k := .star) (b := .var 0) (a := .var 0)
  exact .conv (.var (i := 0) rfl (.app (.var rfl) (.var rfl)))
    (.app .refl indexEq.sym)
    (.app (.var rfl) (.app (.app rightKind (.var rfl)) (.var rfl)))

/-- F = λc x a. (c (λy.x) x) a. At an abstract selector index the residual
    type depends on that index, even with one fixed type for x. -/
def client : Term := .lam (.lam (.lam (.app (.app (.app (.var 2) (.lam (.var 2))) (.var 1)) (.var 0))))

theorem clientTyping (hb : HasKind d b choiceKind) (hq : HasKind d q .star) (ht : HasKind d t .star) :
    HasType d g client (.arr (selectorTy b) (.arr (.arr q t) (.arr q (atPair b (.arr q t) t)))) := by
  have hs := selectorKind hb
  have hx := HasKind.arr hq ht
  apply HasType.lam hs
  apply HasType.lam hx
  apply HasType.lam hq
  have c : HasType d (q :: .arr q t :: selectorTy b :: g) (.var 2) (selectorTy b) := .var rfl hs
  have answer := selectPrefix (n := 1) c hb hq hx ht
    (m := .lam (.var 2)) (.lam hq (.var rfl hx)) (u := .var 1) (.var rfl hx)
  exact .app answer (.var rfl hq)

/-- Applying one function variable to both closed selector implementations. -/
def shared (f : Term) : Term := .lam (.app (.lam (.app (.app (.var 1)
  (.app (.var 0) Term.kestrel)) (.app (.var 0) second))) f)

private abbrev base := Ty.all .star (.arr (.var 0) (.var 0))
private theorem baseKind : HasKind d base .star := .all (.arr (.var rfl) (.var rfl))

private theorem appendContext (h : HasType d g m t) (e : List Ty) : HasType d (g ++ e) m t := by
  induction h generalizing e with
  | var lookup hk =>
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp lookup
    exact .var (by simp [List.getElem?_append, lt, eq]) hk
  | lam hk _ ih => exact .lam hk (ih e)
  | app _ _ ihf ihu => exact .app (ihf e) (ihu e)
  | gen _ ih => apply HasType.gen; simpa using ih (e.map (Ty.rename Nat.succ))
  | inst _ hk ih => exact .inst (ih e) hk
  | conv _ eq hk ih => exact .conv (ih e) eq hk

private theorem substKind (h : HasKind d t k)
    (look : ∀ (i : Nat) j, d[i]? = some j → HasKind e (s i) j) : HasKind e (t.subst s) k := by
  induction h generalizing e s with
  | var eq => exact look _ _ eq
  | arr _ _ ih jh => exact .arr (ih look) (jh look)
  | app _ _ ih jh => exact .app (ih look) (jh look)
  | all _ ih | abs _ ih =>
    first | apply HasKind.all | apply HasKind.abs
    apply ih
    intro i j eq
    cases i with
    | zero => exact .var eq
    | succ i => exact weakenKind (look i j eq) Nat.succ (fun _ _ h => h)

private theorem instKind (h : HasKind [choiceKind] t .star) (kb : HasKind [] b choiceKind) :
    HasKind [] (instantiate t b) .star := by
  apply substKind h
  intro i j eq
  cases i with
  | zero => simp at eq; subst j; exact kb
  | succ i => simp at eq

theorem sharedClient (ht : HasKind [choiceKind] t .star)
    (hf : HasType [choiceKind] [] f (.arr (selectorTy (.var 0)) t)) : Typable (shared f) := by
  let ft := Ty.all choiceKind (.arr (selectorTy (.var 0)) t)
  have kf : HasKind [] ft .star := .all (.arr (selectorKind (.var rfl)) ht)
  have kl := instKind ht (b := leftIndex) leftKind
  have kr := instKind ht (b := rightIndex) rightKind
  let consumer := Ty.arr (instantiate t leftIndex) (.arr (instantiate t rightIndex) base)
  have kh : HasKind [] consumer .star := .arr kl (.arr kr baseKind)
  have supplied : HasType [] [] f ft := .gen hf
  have varF : HasType [] [ft,consumer] (.var 0) ft := .var rfl kf
  have left : HasType [] _ (.var 0) (.arr (selectorTy leftIndex) (instantiate t leftIndex)) :=
    HasType.inst varF leftKind
  have right : HasType [] _ (.var 0) (.arr (selectorTy rightIndex) (instantiate t rightIndex)) :=
    HasType.inst varF rightKind
  exact ⟨[], [], _, by simp, .lam kh (.app (.lam kf (.app (.app (.var rfl kh)
    (.app left leftSelector)) (.app right rightSelector))) (appendContext supplied [consumer]))⟩

/-- At nesting level k the surrounding pushes bind k unused data arguments.
    The shared a, x and c are then at k, k+1 and k+2. -/
def branches : Nat → Nat → Expr
  | 0, k => .seed (.var (k+1))
  | m+1, k => .peel (.select (.var (k+2)) (.push (branches m (k+1))) (branches m k)) (.var k)

def branchingClient (m : Nat) : Term := .lam (.lam (.lam ((branches m 0).term)))

theorem branchDemand (m k n : Nat) : (branches m k).need n = n+m := by
  induction m generalizing k n with
  | zero => rfl
  | succ m ih =>
    change max ((branches m (k+1)).need n) ((branches m k).need (n+1)) = n + (m+1)
    rw [ih, ih]
    omega

private theorem pushedLookup (k j : Nat) (hit : g[j]? = some v) :
    (List.replicate k q ++ g)[k+j]? = some v := by simp [List.getElem?_append, hit]

private theorem branchInputs (hb : HasKind d b choiceKind) (hq : HasKind d q .star)
    (ht : HasKind d t .star) (depth m k : Nat) :
    Supplies d q depth (List.replicate k q ++ [q, prefixTy q depth t, selectorTy b]) (branches m k) := by
  induction m generalizing k with
  | zero =>
    exact .seed ht (.var (pushedLookup k 1 rfl) (prefixKind hq ht depth))
  | succ m ih =>
    apply Supplies.peel
    · apply Supplies.select hb (.var (pushedLookup k 2 rfl) (selectorKind hb))
      · apply Supplies.push
        simpa [List.replicate_succ] using ih (k+1)
      · exact ih k
    · exact .var (by simp) hq

/-- For each depth m, both calls of the higher-order input share a scheme. -/
theorem allSharedBranches (m : Nat) : Typable (shared (branchingClient m)) := by
  have hb : HasKind [choiceKind] (.var 0) choiceKind := .var rfl
  have supplies := branchInputs hb (q := base) baseKind (t := base) baseKind m m 0
  obtain ⟨res, hr, proof⟩ := streamTranslation supplies baseKind (n := 0) (by simp [branchDemand])
  have kx := prefixKind (d := [choiceKind]) baseKind (t := base) baseKind m
  exact sharedClient (.arr kx (.arr baseKind hr))
    (.lam (selectorKind hb) (.lam kx (.lam baseKind proof)))

/-- Simple types in the stream domain, interpreted with every atom inhabited. -/
inductive SimpleTy where
  | atom (id : Nat)
  | arr (a b : SimpleTy)

inductive StreamTy where
  | atom (id : Nat)
  | stream
  | arr (a b : StreamTy)

def SimpleTy.embed : SimpleTy → StreamTy
  | .atom i => .atom i
  | .arr a b => .arr a.embed b.embed

inductive Source (dom : SimpleTy) : List StreamTy → Term → StreamTy → Prop where
  | var : g[i]? = some a → Source dom g (.var i) a
  | lam : Source dom (a :: g) m b → Source dom g (.lam m) (.arr a b)
  | app : Source dom g f (.arr a b) → Source dom g u a → Source dom g (.app f u) b
  | fold : Source dom g m (.arr dom.embed .stream) → Source dom g m .stream
  | unfold : Source dom g m .stream → Source dom g m (.arr dom.embed .stream)

def SimpleTy.code (r : Nat → Nat) : SimpleTy → Positive.Ty
  | .atom i => .var (r i)
  | .arr a b => .arr (a.code r) (b.code r)

def streamCode (dom : SimpleTy) := Positive.Ty.mu (.arr (dom.code Nat.succ) (.var 0))

def StreamTy.code (dom : SimpleTy) : StreamTy → Positive.Ty
  | .atom i => .var i
  | .stream => streamCode dom
  | .arr a b => .arr (a.code dom) (b.code dom)

private theorem simpleOK (a : SimpleTy) (r : Nat → Nat) : Positive.valid (a.code r) = true := by
  induction a with
  | atom => rfl
  | arr a b ih jh => simp [SimpleTy.code, Positive.valid, ih, jh]

private theorem noBoundOccurs (a : SimpleTy) (p : Bool) :
    Positive.sameSign 0 p (a.code Nat.succ) = true := by
  induction a generalizing p with
  | atom => rfl
  | arr a b ih jh => simp [SimpleTy.code, Positive.sameSign, ih, jh]

private theorem typeOK (a : StreamTy) (dom : SimpleTy) : Positive.valid (a.code dom) = true := by
  induction a with
  | atom => rfl
  | stream => simp [StreamTy.code, streamCode, Positive.valid, Positive.sameSign, noBoundOccurs, simpleOK]
  | arr a b ih jh => simp [StreamTy.code, Positive.valid, ih, jh]

private theorem openStream (dom : SimpleTy) :
    Positive.unfoldBody (.arr (dom.code Nat.succ) (.var 0)) =
      .arr (dom.embed.code dom) (streamCode dom) := by
  have restore (a : SimpleTy) : (a.code Nat.succ).subst
      (fun | 0 => streamCode dom | i+1 => .var i) = a.embed.code dom := by
    induction a with
    | atom => rfl
    | arr a b ih jh => simp only [SimpleTy.code, SimpleTy.embed, StreamTy.code, Positive.Ty.subst, ih, jh]
  exact congrArg (fun arg => Positive.Ty.arr arg (streamCode dom)) (restore dom)

theorem sourcePositive (h : Source dom g m t) :
    Positive.HasType (g.map (StreamTy.code dom)) m (t.code dom) := by
  induction h with
  | var lookup => exact .var (by simp [lookup]) (typeOK _ _)
  | lam _ ih => exact .lam (typeOK _ _) ih
  | app _ _ ih jh => exact .app ih jh
  | fold _ ih => exact .fold (typeOK .stream dom) (by rw [openStream]; exact ih)
  | unfold _ ih => simpa only [openStream, StreamTy.code] using
      (Positive.HasType.unfold (b := .arr (dom.code Nat.succ) (.var 0)) ih)

private abbrev pick := StreamTy.arr .stream (.arr .stream .stream)

private theorem branchSource (dom : SimpleTy) (m k : Nat) :
    Source dom (List.replicate k dom.embed ++ [dom.embed, .stream, pick]) (branches m k).term .stream := by
  induction m generalizing k with
  | zero => exact .var (pushedLookup k 1 rfl)
  | succ m ih =>
    have body : Source dom (dom.embed :: (List.replicate k dom.embed ++ [dom.embed, .stream, pick]))
        (branches m (k+1)).term .stream := by simpa [List.replicate_succ] using ih (k+1)
    exact .app (.unfold (.app (.app (.var (pushedLookup k 2 rfl)) (.fold (.lam body))) (ih k)))
      (.var (by simp))

/-- The same fully closed family admits arbitrary simple data domains.
    The higher-order consumer h has the result atom 0. -/
theorem allSharedSource (dom : SimpleTy) (m : Nat) :
    let fn := StreamTy.arr .stream (.arr dom.embed .stream)
    let h := StreamTy.arr fn (.arr fn (.atom 0))
    Source dom [] (shared (branchingClient m)) (.arr h (.atom 0)) := by
  intro fn h
  have weakened {g t a} (s : Source dom g t a) (e : List StreamTy) : Source dom (g ++ e) t a := by
    induction s generalizing e with
    | var lookup =>
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp lookup
      exact .var (by simp [List.getElem?_append, lt, eq])
    | lam _ ih => exact .lam (ih e)
    | app _ _ ih jh => exact .app (ih e) (jh e)
    | fold _ ih => exact .fold (ih e)
    | unfold _ ih => exact .unfold (ih e)
  have f : Source dom [] (branchingClient m) (.arr pick fn) :=
    .lam (.lam (.lam (branchSource dom m 0)))
  exact .lam (.app (.lam (.app (.app (.var rfl) (.app (.var rfl) (.lam (.lam (.var rfl)))))
    (.app (.var rfl) (.lam (.lam (.var rfl)))))) (weakened f [h]))

def StreamTy.live : StreamTy → Prop
  | .atom _ => True
  | .stream => False
  | .arr a b => a.live → b.live

private theorem simpleLive (a : SimpleTy) : a.embed.live := by
  induction a with
  | atom => trivial
  | arr a b _ hb => exact fun _ => hb

theorem origin (h : Source dom g m a) (env : ∀ (n : Nat) (t : StreamTy), g[n]? = some t → t.live) : a.live := by
  induction h with
  | var lookup => exact env _ _ lookup
  | lam _ ih =>
    intro x; apply ih; intro i t lookup
    cases i with
    | zero => simp at lookup; subst t; exact x
    | succ i => exact env i t lookup
  | app _ _ ihf ihu => exact ihf env (ihu env)
  | fold _ ih => exact ih env (simpleLive dom)
  | unfold _ ih => exact fun _ => ih env

theorem noClosedStream : ¬ Source dom [] m .stream := by
  intro h
  exact origin h (by intro n t eq; simp at eq)

end Problem5.Work.Q014Translation
