import Problem5.Work.Q005
import Problem5.Positive

namespace Problem5.Work.Q005Domains

private def push (b : Bool) (env : Nat → Bool) : Nat → Bool
  | 0 => b
  | i+1 => env i

/-- Read the left input of an arrow with reversed sign. At a positive
binder, evaluating its body at false gives the least Boolean fixed point. -/
def value (env : Nat → Bool) : Positive.Ty → Bool
  | .var i => env i
  | .arr a _ => !(value env a)
  | .mu b => value (push false env) b

private theorem valueRename (t : Positive.Ty) (r : Nat → Nat) (env : Nat → Bool) :
    value env (t.rename r) = value (fun i => env (r i)) t := by
  induction t generalizing env r with
  | var => rfl
  | arr _ _ ih _ => simp [Positive.Ty.rename, value, ih]
  | mu b ih =>
    simp only [Positive.Ty.rename, value, ih]
    congr 1
    funext i
    cases i <;> rfl

private theorem valueSubst (t : Positive.Ty) (s : Nat → Positive.Ty) (env : Nat → Bool) :
    value env (t.subst s) = value (fun i => value env (s i)) t := by
  induction t generalizing env s with
  | var => rfl
  | arr _ _ ih _ => simp [Positive.Ty.subst, value, ih]
  | mu b ih =>
    simp only [Positive.Ty.subst, value, ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => exact valueRename (s i) Nat.succ (push false env)

private theorem polarity (t : Positive.Ty) (i : Nat) (p : Bool) (env env' : Nat → Bool)
    (lo : env i = false) (hi : env' i = true)
    (other : ∀ j, j ≠ i → env j = env' j)
    (ok : Positive.sameSign i p t = true) (here : value env t = p) :
    value env' t = p := by
  induction t generalizing env env' i p with
  | var j =>
    change env j = p at here
    change env' j = p
    by_cases eq : j = i
    · subst j
      simp [Positive.sameSign] at ok
      simp_all
    · exact (other j eq).symm.trans here
  | arr a b ih _ =>
    have sign := (Bool.and_eq_true_iff.mp ok).1
    have h : value env a = !p := by
      change (!(value env a)) = p at here
      rw [← here, Bool.not_not]
    have next := ih i (!p) env env' lo hi other sign h
    simp [value, next]
  | mu b ih =>
    apply ih (i+1) p (push false env) (push false env') lo hi _ ok here
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact other j (fun eq => hj (congrArg Nat.succ eq))

theorem unfoldValue (env : Nat → Bool) (b : Positive.Ty)
    (ok : Positive.valid (.mu b) = true) :
    value env (Positive.unfoldBody b) = value env (.mu b) := by
  unfold Positive.unfoldBody
  rw [valueSubst]
  refine Eq.trans (b := value (push (value (push false env) b) env) b) ?_ ?_
  · apply congrArg (fun ρ => value ρ b)
    funext i
    cases i <;> rfl
  change value (push (value (push false env) b) env) b = value (push false env) b
  cases h : value (push false env) b with
  | false => exact h
  | true =>
    apply polarity b 0 true (push false env) (push true env) rfl rfl _ (Bool.and_eq_true_iff.mp ok).2 h
    intro j hj
    cases j with
    | zero => exact False.elim (hj rfl)
    | succ => rfl

open Positive (sameSign valid)

private theorem signRename (t : Positive.Ty) (i j : Nat) (p : Bool) (r : Nat → Nat)
    (hr : ∀ k, r k = j ↔ k = i) : sameSign j p (t.rename r) = sameSign i p t := by
  induction t generalizing i j p r with
  | var k =>
    by_cases eq : k = i
    · subst k
      simp [Positive.Ty.rename, sameSign, (hr i).mpr rfl]
    · have ne : r k ≠ j := fun h => eq ((hr k).mp h)
      simp [Positive.Ty.rename, sameSign, bne, beq_eq_false_iff_ne.mpr eq, beq_eq_false_iff_ne.mpr ne]
  | arr _ _ ha hb => simp [Positive.Ty.rename, sameSign, ha _ _ _ _ hr, hb _ _ _ _ hr]
  | mu b ih =>
    apply ih
    intro k
    cases k <;> simp [upRen, hr]

private theorem freshRename (t : Positive.Ty) (j : Nat) (p : Bool) (r : Nat → Nat)
    (hr : ∀ k, r k ≠ j) : sameSign j p (t.rename r) = true := by
  induction t generalizing j p r with
  | var k => simp [Positive.Ty.rename, sameSign, hr]
  | arr _ _ ha hb => simp [Positive.Ty.rename, sameSign, ha _ _ _ hr, hb _ _ _ hr]
  | mu b ih =>
    apply ih
    intro k
    cases k <;> simp [upRen, hr]

private theorem validRename (t : Positive.Ty) (r : Nat → Nat) :
    valid (t.rename r) = valid t := by
  induction t generalizing r with
  | var => rfl
  | arr _ _ ha hb => simp [Positive.Ty.rename, valid, ha, hb]
  | mu b ih =>
    simp only [Positive.Ty.rename, valid, ih]
    rw [signRename b 0 0 true (upRen r) (by intro k; cases k <;> simp [upRen])]

private def lift (s : Nat → Positive.Ty) : Nat → Positive.Ty
  | 0 => .var 0
  | n+1 => (s n).rename Nat.succ

private theorem signSub (t : Positive.Ty) (s : Nat → Positive.Ty) (i : Nat) (p : Bool)
    (hs : s i = .var i) (ho : ∀ n, n ≠ i → ∀ v, sameSign i v (s n) = true) :
    sameSign i p (t.subst s) = sameSign i p t := by
  induction t generalizing s i p with
  | var k =>
    by_cases h : k = i
    · subst k; simp [Positive.Ty.subst, hs]
    · simp [Positive.Ty.subst, sameSign, h, ho k h p]
  | arr _ _ ha hb => simp [Positive.Ty.subst, sameSign, ha _ _ _ hs ho, hb _ _ _ hs ho]
  | mu b ih =>
    change sameSign (i+1) p (b.subst (lift s)) = sameSign (i+1) p b
    apply ih
    · simp [lift, hs, Positive.Ty.rename]
    · intro n ne v
      cases n with
      | zero => simp [lift, sameSign]
      | succ k =>
        apply Eq.trans (signRename _ i (i+1) v Nat.succ (by simp))
        exact ho k (fun e => ne (congrArg Nat.succ e)) v

private theorem validSub (t : Positive.Ty) (s : Nat → Positive.Ty)
    (hs : ∀ i, valid (s i) = true) (ht : valid t = true) : valid (t.subst s) = true := by
  induction t generalizing s with
  | var k => exact hs k
  | arr a b ha hb =>
    exact Bool.and_eq_true_iff.mpr ⟨ha _ hs (Bool.and_eq_true_iff.mp ht).1,
      hb _ hs (Bool.and_eq_true_iff.mp ht).2⟩
  | mu b ih =>
    change valid (.mu (b.subst (lift s))) = true
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply ih _ _ (Bool.and_eq_true_iff.mp ht).1
      intro k
      cases k with
      | zero => rfl
      | succ i => exact (validRename _ _).trans (hs i)
    · rw [signSub b (lift s) 0 true rfl (by
        intro k ne v
        cases k with
        | zero => exact False.elim (ne rfl)
        | succ i => exact freshRename _ 0 v Nat.succ (by simp))]
      exact (Bool.and_eq_true_iff.mp ht).2

private theorem resultValid (h : Positive.HasType g m a) : valid a = true := by
  induction h with
  | var _ ok => exact ok
  | lam ok _ ih => exact Bool.and_eq_true_iff.mpr ⟨ok, ih⟩
  | app _ _ ih _ => exact (Bool.and_eq_true_iff.mp ih).2
  | fold ok _ _ => exact ok
  | unfold _ ih =>
    apply validSub _ _ _ (Bool.and_eq_true_iff.mp ih).1
    intro i
    cases i with
    | zero => exact ih
    | succ => rfl

/-- A necessary colour assignment for all positive derivations. Application
does not constrain its result colour. -/
inductive Colored : List Bool → Term → Bool → Prop where
  | var : g[i]? = some a → Colored g (.var i) a
  | lam : Colored (a :: g) m b → Colored g (.lam m) (!a)
  | app : Colored g f (!a) → Colored g u a → Colored g (.app f u) b

theorem positiveColored (env : Nat → Bool) (h : Positive.HasType g m a) :
    Colored (g.map (value env)) m (value env a) := by
  induction h with
  | var found _ => exact .var (by simp [found])
  | lam _ _ ih => exact .lam ih
  | app _ _ ihf ihu => exact .app ihf ihu
  | fold ok _ ih => rw [unfoldValue _ _ ok] at ih; exact ih
  | unfold h ih => rw [unfoldValue _ _ (resultValid h)]; exact ih

abbrev Edge (n : Nat) := Fin n × Fin n

def edgeTerm (e : Edge n) : Term := .app (.var (e.1.val+1)) (.var (e.2.val+1))

/-- Open vertex variables start at 1. The collector h has index 0. -/
def graphTerm : List (Edge n) → Term
  | [] => .var 0
  | e :: es => .app (graphTerm es) (edgeTerm e)

def Bipartite (es : List (Edge n)) : Prop :=
  ∃ c : Fin n → Bool, ∀ e ∈ es, c e.1 = !(c e.2)

private theorem edgeColor (he : Colored g (edgeTerm e) b) :
    g[e.1.val+1]?.getD false = !g[e.2.val+1]?.getD false := by
  cases he with
  | app fn arg =>
    cases fn with
    | var hf =>
      cases arg with
      | var ha => simp [hf, ha]

private theorem graphColors {es : List (Edge n)} (hc : Colored g (graphTerm es) b) :
    ∀ e ∈ es, g[e.1.val+1]?.getD false = !g[e.2.val+1]?.getD false := by
  induction es generalizing b with
  | nil => simp
  | cons e es ih =>
    cases hc with
    | app fn arg =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hs
      · exact edgeColor arg
      · exact ih fn v hs

theorem graphNecessary (ht : Positive.Typable (graphTerm es)) : Bipartite es := by
  obtain ⟨g, a, _, h⟩ := ht
  let env : Nat → Bool := fun _ => false
  exact ⟨fun i => (g.map (value env))[i.val+1]?.getD false, graphColors (positiveColored env h)⟩

/-- A collector with k argument slots. -/
private def slots (arrow : α → α → α) (q : α) : Nat → α → α
  | 0, a => a
  | k+1, a => slots arrow q k (arrow q a)

private theorem collectTyping (typing : Term → α → Prop) (arrow : α → α → α)
    (app : ∀ {f u a b}, typing f (arrow a b) → typing u a → typing (.app f u) b)
    (q : α) (es : List (Edge n)) (a : α)
    (collector : typing (.var 0) (slots arrow q es.length a))
    (edges : ∀ e ∈ es, typing (edgeTerm e) q) : typing (graphTerm es) a := by
  induction es generalizing a with
  | nil => exact collector
  | cons e es ih =>
    exact app (ih _ collector (fun v hv => edges v (List.mem_cons_of_mem e hv)))
      (edges e (List.mem_cons_self ..))

private def posQ := Positive.Ty.arr (.var 0) (.var 0)
-- The free atom of q must be lifted under μ.
private def carrierBody := Positive.Ty.arr (.arr (.var 0) (.arr (.var 1) (.var 1)))
  (.arr (.var 1) (.var 1))
private def carrierA := Positive.Ty.mu carrierBody
private def carrierB := Positive.Ty.arr carrierA posQ

private def carrier : Bool → Positive.Ty
  | false => carrierA
  | true => carrierB

private theorem carrierValid (b : Bool) : valid (carrier b) = true := by cases b <;> rfl

private theorem positiveCall (c : Bool) (f : Positive.HasType g m (carrier (!c)))
    (u : Positive.HasType g t (carrier c)) : Positive.HasType g (.app m t) posQ := by
  cases c with
  | false => exact .app f u
  | true => exact .app (.unfold f) u

private theorem validSlots (k : Nat) (ha : valid a = true) :
    valid (slots Positive.Ty.arr posQ k a) = true := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih => exact ih (Bool.and_eq_true_iff.mpr ⟨rfl, ha⟩)

theorem graphPositiveIff (es : List (Edge n)) : Positive.Typable (graphTerm es) ↔ Bipartite es := by
  refine ⟨graphNecessary, ?_⟩
  rintro ⟨c, oddEdge⟩
  let h := slots Positive.Ty.arr posQ es.length posQ
  let vertices := List.ofFn (fun i : Fin n => carrier (c i))
  have hok : valid h = true := validSlots _ rfl
  have vertex (i : Fin n) : Positive.HasType (h :: vertices) (.var (i.val+1)) (carrier (c i)) :=
    .var (by simp [vertices]) (carrierValid _)
  refine ⟨h :: vertices, posQ, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hok
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact carrierValid _
  · apply collectTyping (Positive.HasType (h :: vertices)) Positive.Ty.arr Positive.HasType.app
      posQ es posQ (.var rfl hok)
    intro e he
    have f := vertex e.1
    rw [oddEdge e he] at f
    exact positiveCall _ f (vertex e.2)

open Omega
private theorem pk : HasKind d Q005.polyId .star := .all (.arr (.var rfl) (.var rfl))

private theorem kindSlots (n : Nat) (ha : HasKind d a .star) :
    HasKind d (slots Ty.arr Q005.polyId n a) .star := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih => exact ih (.arr pk ha)

theorem graphOmega (es : List (Edge n)) : Omega.Typable (graphTerm es) := by
  let h := slots Ty.arr Q005.polyId es.length Q005.polyId
  let vertices := List.replicate n Q005.polyId
  have hk : HasKind [] h .star := kindSlots _ pk
  have vertex (i : Fin n) : HasType [] (h :: vertices) (.var (i.val+1)) Q005.polyId :=
    .var (by simp [vertices, i.isLt]) pk
  refine ⟨[], h :: vertices, Q005.polyId, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hk
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
      exact pk
  · apply collectTyping (HasType [] (h :: vertices)) Ty.arr HasType.app Q005.polyId es Q005.polyId
      (.var rfl hk)
    intro e _
    have f : HasType [] (h :: vertices) (.var (e.1.val+1)) (.arr Q005.polyId Q005.polyId) :=
      .inst (vertex e.1) pk
    exact .app f (vertex e.2)

/-- Closed suppliers: F₀ = λz.I and Fₙ₊₁ = λz.z Fₙ. -/
def supplier : Nat → Term
  | 0 => .lam Term.identity
  | n+1 => .lam (.app (.var 0) (supplier n))

/-- H(X) = X → P, where P is the closed polymorphic identity type. -/
private def power : Nat → Ty → Ty
  | 0, a => a
  | k+1, a => .arr (power k a) Q005.polyId

private def tower (n : Nat) := Ty.all .star (power (2*n+1) (.var 0))

private theorem powerKind (k : Nat) (ha : HasKind d a .star) : HasKind d (power k a) .star := by
  induction k with
  | zero => exact ha
  | succ _ ih => exact .arr ih pk

private theorem towerKind (n : Nat) : HasKind d (tower n) .star := .all (powerKind _ (.var rfl))

private theorem powerSub (k : Nat) (s : Nat → Ty) (a : Ty) :
    (power k a).subst s = power k (a.subst s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change .arr ((power k a).subst s) Q005.polyId = Ty.arr (power k (a.subst s)) Q005.polyId
    rw [ih]

private theorem powerAdd (k j : Nat) (a : Ty) : power k (power j a) = power (j+k) a := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun x => Ty.arr x Q005.polyId) ih

private theorem specialize (hf : HasType d g f (tower n)) (ha : HasKind d a .star) :
    HasType d g f (power (2*n+1) a) := by
  have h := HasType.inst (b := power (2*n+1) (.var 0)) hf ha
  simpa [instantiate, powerSub, Ty.subst] using h

private theorem supplierAt (n : Nat) (ha : HasKind d a .star) :
    HasType d g (supplier n) (power (2*n+1) a) := by
  induction n generalizing g with
  | zero => exact .lam ha (.gen (.lam (.var rfl) (.var rfl (.var rfl))))
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega]
    exact .lam (.arr (powerKind _ ha) pk)
      (.app (.var rfl (.arr (powerKind _ ha) pk)) ih)

private theorem supplierOmega (n : Nat) : HasType d g (supplier n) (tower n) :=
  .gen (supplierAt n (.var rfl))

private theorem towerCall (hf : HasType d g f (tower m)) (hu : HasType d g u (tower n)) :
    HasType d g (.app f u) Q005.polyId := by
  have fn := specialize hf (powerKind (2*n+1) (pk (d := d)))
  have arg := specialize hu (powerKind (2*m) (pk (d := d)))
  change HasType d g f (.arr (power (2*m) (power (2*n+1) Q005.polyId)) Q005.polyId) at fn
  rw [powerAdd] at fn arg
  rw [Nat.add_comm (2*m) (2*n+1)] at arg
  exact .app fn arg

/-- A fixed vertex has a closed arrow type. Other vertices retain the
supplier's quantified tower. The input of a fixed vertex has depth l. -/
def planned (fixed : Bool) (l n : Nat) : Ty :=
  if fixed then power (l+1) Q005.polyId else tower n

private theorem towerAtDepth (ht : HasType d g t (tower n)) (h : 2*n+1 ≤ k) :
    HasType d g t (power k Q005.polyId) := by
  have hi := specialize ht (powerKind (k-(2*n+1)) (pk (d := d)))
  rw [powerAdd, Nat.sub_add_cancel h] at hi
  exact hi

theorem supplierPlanned (h : 2*n+1 ≤ l) (fixed : Bool) :
    HasType d g (supplier n) (planned fixed l n) := by
  cases fixed with
  | false => exact supplierOmega n
  | true => exact towerAtDepth (supplierOmega n) (Nat.le_succ_of_le h)

private theorem plannedKind (fixed : Bool) (l n : Nat) : HasKind d (planned fixed l n) .star := by
  cases fixed with
  | false => exact towerKind n
  | true => exact powerKind _ pk

private theorem plannedCall (iFixed jFixed : Bool) (li lj m n : Nat)
    (grade : iFixed = true → jFixed = true → li = lj+1)
    (leftRoom : 2*n+1 ≤ li) (rightRoom : 2*m+1 ≤ lj)
    (hf : HasType d g f (planned iFixed li m)) (hu : HasType d g u (planned jFixed lj n)) :
    HasType d g (.app f u) Q005.polyId := by
  cases iFixed <;> cases jFixed
  · exact towerCall hf hu
  · have head := towerAtDepth (k := lj+2) hf (by omega)
    exact .app head hu
  · exact .app hf (towerAtDepth hu leftRoom)
  · rw [grade rfl rfl] at hf
    exact .app hf hu

/-- Any choice of fixed vertices works if their induced edges fall one level
each. The context accepts the specified closed suppliers at every vertex. -/
theorem graphPlanned (es : List (Edge n)) (fixed : Fin n → Bool) (l m : Fin n → Nat) (b : Nat)
    (bound : ∀ i, 2 * m i + 1 ≤ b)
    (grade : ∀ e ∈ es, fixed e.1 = true → fixed e.2 = true → l e.1 = l e.2 + 1) :
    let decl := fun i => planned (fixed i) (b + l i) (m i)
    let collector := slots Ty.arr Q005.polyId es.length Q005.polyId
    let ctx := collector :: List.ofFn decl
    HasType [] ctx (graphTerm es) Q005.polyId ∧ (∀ i, HasType [] [] (supplier (m i)) (decl i)) ∧
      (∀ a ∈ ctx, HasKind [] a .star) := by
  intro decl collector ctx
  have hk : HasKind [] collector .star := kindSlots _ pk
  have vk (i) : HasKind [] (decl i) .star := plannedKind _ _ _
  have vertex (i : Fin n) : HasType [] ctx (.var (i.val+1)) (decl i) :=
    .var (by simp [ctx]) (vk i)
  refine ⟨?_, fun i => supplierPlanned (Nat.le_add_right_of_le (bound i)) _, ?_⟩
  · apply collectTyping (HasType [] ctx) Ty.arr HasType.app Q005.polyId es Q005.polyId (.var rfl hk)
    intro e he
    apply plannedCall (fixed e.1) (fixed e.2) (b+l e.1) (b+l e.2) (m e.1) (m e.2) _ _ _
      (vertex e.1) (vertex e.2)
    · intro iFix jFix
      rw [grade e he iFix jFix, Nat.add_succ]
    · exact Nat.le_add_right_of_le (bound e.2)
    · exact Nat.le_add_right_of_le (bound e.1)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hk
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact vk i

private theorem supplierPositive (n : Nat) : ∀ g, Positive.HasType g (supplier n) carrierA ∧
    Positive.HasType g (supplier n) carrierB := by
  induction n with
  | zero =>
    intro g
    exact ⟨.fold (b := carrierBody)
      rfl (.lam rfl (.lam rfl (.var rfl rfl))), .lam rfl (.lam rfl (.var rfl rfl))⟩
  | succ n ih =>
    intro g
    constructor
    · apply Positive.HasType.fold (b := carrierBody) rfl
      exact .lam rfl (.app (.var rfl rfl) (ih _).1)
    · exact .lam rfl (.app (.unfold (b := carrierBody) (.var rfl rfl)) (ih _).2)

/-- M = λo c.(λf g.c (o f g) (f g) (g f)) Fₘ Fₙ. -/
def client (m n : Nat) : Term :=
  let f := Term.var 1
  let g := Term.var 0
  let test := Term.app (.app (.var 3) f) g
  let body := Term.app (.app (.app (.var 2) test) (.app f g)) (.app g f)
  .lam (.lam (.app (.app (.lam (.lam body)) (supplier m)) (supplier n)))

private def combine3 (ar : α → α → α) (q : α) := ar q (ar q (ar q q))

theorem clientOuterPositive (m n : Nat) : Positive.Typable (Q005.outer (client m n)) := by
  let ar := Positive.Ty.arr
  let q := posQ
  let o := ar carrierA (ar carrierB q)
  let c := combine3 ar q
  let v := ar c q
  let h := ar v (ar v q)
  have fwd {g} : Positive.HasType g Q005.forward o :=
    .lam rfl (.lam rfl (.app (.unfold (b := carrierBody) (.var rfl rfl)) (.var rfl rfl)))
  have rev {g} : Positive.HasType g Q005.reverseApply o :=
    .lam rfl (.lam rfl (.app (.var rfl rfl) (.var rfl rfl)))
  have actual : Positive.HasType [h] (client m n) (ar o v) := by
    apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app _ (supplierPositive n _).2
    apply Positive.HasType.app _ (supplierPositive m _).1
    apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    exact .app (.app (.app (.var rfl rfl) (.app (.app (.var rfl rfl) (.var rfl rfl)) (.var rfl rfl)))
      (.app (.unfold (b := carrierBody) (.var rfl rfl)) (.var rfl rfl))) (.app (.var rfl rfl) (.var rfl rfl))
  refine ⟨[h], q, ?_, .app (.lam rfl (.app (.app (.var rfl rfl) (.app (.var rfl rfl) fwd))
    (.app (.var rfl rfl) rev))) actual⟩
  intro t ht
  simp only [List.mem_singleton] at ht
  subst t
  rfl

theorem clientOuterOmega (m n : Nat) : Omega.Typable (Q005.outer (client m n)) := by
  let q := Q005.polyId
  let o := Ty.arr (tower m) (.arr (tower n) q)
  let c := combine3 Ty.arr q
  let v := Ty.arr c q
  let h := Ty.arr v (.arr v q)
  have km := towerKind (d := []) m
  have kn := towerKind (d := []) n
  have ko : HasKind [] o .star := .arr km (.arr kn pk)
  have kc : HasKind [] c .star := .arr pk (.arr pk (.arr pk pk))
  have kv : HasKind [] v .star := .arr kc pk
  have kh : HasKind [] h .star := .arr kv (.arr kv pk)
  have fwd {g} : HasType [] g Q005.forward o :=
    .lam km (.lam kn (towerCall (.var rfl km) (.var rfl kn)))
  have rev {g} : HasType [] g Q005.reverseApply o :=
    .lam km (.lam kn (towerCall (.var rfl kn) (.var rfl km)))
  have actual : HasType [] [h] (client m n) (.arr o v) := by
    apply HasType.lam ko
    apply HasType.lam kc
    apply HasType.app _ (supplierOmega n)
    apply HasType.app _ (supplierOmega m)
    apply HasType.lam km
    apply HasType.lam kn
    exact .app (.app (.app (.var rfl kc) (.app (.app (.var rfl ko) (.var rfl km)) (.var rfl kn)))
      (towerCall (.var rfl km) (.var rfl kn))) (towerCall (.var rfl kn) (.var rfl km))
  have kr : HasKind [] (.arr o v) .star := .arr ko kv
  refine ⟨[], [h], q, ?_, .app (.lam kr (.app (.app (.var rfl kh) (.app (.var rfl kr) fwd))
    (.app (.var rfl kr) rev))) actual⟩
  intro t ht
  simp only [List.mem_singleton] at ht
  subst t
  exact kh

/-- The two literal calls use the first and second binders directly. -/
def direct : Term :=
  .lam (.lam (.app (.app (.lam (.lam (.var 1))) (.app (.var 1) (.var 0)))
    (.app (.var 0) (.var 1))))

theorem directPositive : Positive.HasType [] direct (.arr carrierA (.arr carrierB posQ)) :=
  .lam rfl (.lam rfl (.app (.app (.lam rfl (.lam rfl (.var rfl rfl)))
    (.app (.unfold (b := carrierBody) (.var rfl rfl)) (.var rfl rfl)))
    (.app (.var rfl rfl) (.var rfl rfl))))

theorem directOuterOmega : Omega.Typable (Q005.outer direct) := by
  let k := Q005.constantTy
  let o := Q005.otherShared
  let z := Q005.payload
  let w := Ty.arr k z
  let v := Ty.arr k w
  let h := Ty.arr v (.arr v z)
  have kz : HasKind [] z .star := .arr (.all (.var rfl)) (.all (.var rfl))
  have kk : HasKind [] k .star :=
    .all (.arr (.var rfl) (.arr (.all (.var rfl)) (.all (.var rfl))))
  have kw : HasKind [] w .star := .arr kk kz
  have ko : HasKind [] o .star := .arr kk kw
  have kv : HasKind [] v .star := .arr kk kw
  have kh : HasKind [] h .star := .arr kv (.arr kv kz)
  have actual : HasType [] [h] direct (.arr o v) := by
    apply HasType.lam ko
    apply HasType.lam kk
    have x : HasType [] [k,o,h] (.var 1) o := .var rfl ko
    have y : HasType [] [k,o,h] (.var 0) k := .var rfl kk
    have yAt : HasType [] [k,o,h] (.var 0) (.arr o z) := .inst y ko
    exact .app (.app (.lam kw (.lam kz (.var rfl kw))) (.app x y)) (.app yAt x)
  have kr : HasKind [] (.arr o v) .star := .arr ko kv
  refine ⟨[], [h], z, ?_, .app (.lam kr (.app (.app (.var rfl kh)
    (.app (.var rfl kr) Q005.otherOperands.1)) (.app (.var rfl kr) Q005.otherOperands.2))) actual⟩
  intro t ht
  simp only [List.mem_singleton] at ht
  subst t
  exact kh

/-- The literal closed S combinator from the coordinator's six-leaf test. -/
def sComb : Term :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

private theorem sSimple (ka : HasKind d a .star) (kb : HasKind d b .star)
    (kc : HasKind d c .star) :
    HasType d g sComb (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) := by
  have kf := ka.arr (kb.arr kc)
  have kg := ka.arr kb
  exact .lam kf (.lam kg (.lam ka (.app (.app (.var rfl kf) (.var rfl ka))
    (.app (.var rfl kg) (.var rfl ka)))))

/-- The binder x:∀X.X can be instantiated independently in f x and g x. -/
theorem doubleSHead (ku : HasKind d u .star) (ka : HasKind d a .star)
    (kb : HasKind d b .star) (kc : HasKind d c .star)
    (hh : HasType d g h (.arr u (.arr a b))) :
    HasType d g (.app (.app sComb sComb) h) (.arr Q005.bottom (.arr a c)) := by
  let f := Ty.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))
  let t := Ty.arr u (.arr a b)
  have karg := ka.arr (kb.arr kc)
  have kf : HasKind d f .star := karg.arr ((ka.arr kb).arr (ka.arr kc))
  have kt : HasKind d t .star := ku.arr (ka.arr kb)
  have kbot : HasKind d Q005.bottom .star := .all (.var rfl)
  have x : HasType d (Q005.bottom :: t :: f :: g) (.var 0) Q005.bottom := .var rfl kbot
  have outer : HasType d g sComb (.arr f (.arr t (.arr Q005.bottom (.arr a c)))) :=
    .lam kf (.lam kt (.lam kbot (.app (.app (.var rfl kf) (.inst x karg))
      (.app (.var rfl kt) (.inst x ku)))))
  exact .app (.app outer (sSimple ka kb kc)) hh

def sixS : Term := .app (.app sComb sComb) (.app sComb (.app sComb (.app sComb sComb)))

theorem sixSTypable : Omega.Typable sixS := by
  let p := Q005.polyId
  have k : HasKind [] p .star := pk
  have step {u a b : Ty} {h : Term} (ku : HasKind [] u .star) (ka : HasKind [] a .star)
      (kb : HasKind [] b .star) (hh : HasType [] [] h (.arr u (.arr a b))) :
      HasType [] [] (.app sComb h) (.arr (.arr u a) (.arr u b)) :=
    .app (sSimple ku ka kb) hh
  have kd := k.arr (k.arr k)
  have ka := k.arr k
  have h1 := step kd ka ka (sSimple k k k)
  have h2 := step (kd.arr ka) kd ka h1
  have h3 := step ((kd.arr ka).arr kd) (kd.arr ka) ka h2
  exact ⟨[], [], _, by simp, doubleSHead (((kd.arr ka).arr kd).arr (kd.arr ka))
    ((kd.arr ka).arr kd) ka k h3⟩

end Problem5.Work.Q005Domains
