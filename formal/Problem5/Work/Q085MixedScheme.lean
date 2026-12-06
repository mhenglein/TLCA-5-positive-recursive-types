import Problem5.Work.Q084SupplierSpine
import Problem5.Work.Q081FiniteArguments
import Problem5.Work.Q078UnaryPackage

namespace Problem5.Work.Q085MixedScheme

open Omega Q043ConsumerSets Q048OpenTails
open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ RawBounded RawScope)
open Q071Principal (Selected)
open Q075Origin (pending)
open Q078UnaryPackage (callerScheme)
open Q084SupplierSpine (Binding)
open Q006Confluence (tySR tyIdentity)

/-!
This file isolates the type-theoretic part of Q085.

The graph proof identifies one unmatched lambda on the function/body path.  The
two path relations below record exactly the information needed by the typing
proof.  They deliberately do not mention principal-graph edges: a graph-side
worker can construct them from `Q084SupplierSpine.selectedBinder` and the
quietness lemmas, while this file only replays the term.

`BeforePath q k` means that the selected binder is still ahead, with `q`
unmatched lambdas before it and `k` arguments waiting on the current path.
`AfterPath P q k` means that the selected binder is already in the context,
the terminal variable has `P` total pending arguments, and `q` unmatched
lambdas and `k` external arguments remain at the current node.
-/

def BeforeEnv {V : Type} (S : V → Prop)
    (d : List Kind) (g : List V) (e : List Ty) : Prop :=
  ∀ (i : Nat) v, g[i]? = some v →
    ∃ t, e[i]? = some t ∧ Proper d t ∧ (S v → t = packageTy 0)

def AfterEnv {V : Type} (S : V → Prop) (D : Nat) (r : Ty) (special : Nat)
    (d : List Kind) (g : List V) (e : List Ty) : Prop :=
  ∀ (i : Nat) v, g[i]? = some v →
    ∃ t, e[i]? = some t ∧ Proper d t ∧
      (i = special → t = prefixTy D r) ∧
      (i ≠ special → S v → t = packageTy 0)

def SideBefore {V : Type} (S : V → Prop) (g : List V) (u : Term) : Prop :=
  ∀ {d : List Kind} {e : List Ty}, BeforeEnv S d g e →
    ∃ a, Proper d a ∧ SystemF d e u a

def SideAfter {V : Type} (D : Nat) (S : V → Prop) (g : List V) (u : Term) : Prop :=
  ∀ {r : Ty} {special : Nat} {d : List Kind} {e : List Ty},
    AfterEnv S D r special d g e → Proper d r →
    ∃ a, Proper d a ∧ SystemF d e u a

/-! A small public adapter for C101.  The path relations only ask for an
arbitrary strict typing of a side argument.  This adapter records the exact
`Q081FiniteArguments.synthesize` invocation used to provide it at a zero-
pending argument occurrence. -/
theorem finiteSide
    {W u : Term} {d : List Kind} {e : List Ty} {D : Nat} {r : Ty}
    (bound : RawBounded 0 W)
    (quiet : ∀ {b} (q : Occ W (.lam b)), 0 < pending q →
      ¬ Selected W (Q071Principal.vertex (Q071Principal.Literal W)
        (Q062PrincipalGraph.embedSite q .binder)))
    (budget : ∀ {m} (q : Occ W m), pending q ≤ D)
    (proper : Proper d r) (p : Occ W u) {ss : List (Site W)}
    (scope : RawScope W p ss)
    (env : Q081FiniteArguments.Env W ss d e D r)
    (zero : pending p = 0) :
    ∃ a, Proper d a ∧ SystemF d e u a := by
  obtain ⟨a,pa,typed,_⟩ := Q081FiniteArguments.synthesize bound quiet budget
    proper p scope env [] (by simp [zero]) (by simp)
  exact ⟨a,pa,typed⟩

/-! Raw binding transitions used when turning `selectedBinder` into a path.
    These are kept public so the graph-side worker need not unfold the private
    helper in Q084. -/

theorem bindingApp (f u : Term) (k : Nat) :
    Q084SupplierSpine.binding (.app f u) k = Q084SupplierSpine.binding f (k+1) := rfl

theorem bindingLamSuccFrame {b : Term} {k q : Nat}
    (h : Q084SupplierSpine.binding b k = .frame q) :
    Q084SupplierSpine.binding (.lam b) (k+1) = .frame q := by
  simp only [Q084SupplierSpine.binding, Nat.pred_succ]
  rw [h]
  rfl

theorem bindingLamSuccFrameInv {b : Term} {k q : Nat}
    (h : Q084SupplierSpine.binding (.lam b) (k+1) = .frame q) :
    Q084SupplierSpine.binding b k = .frame q := by
  cases body : Q084SupplierSpine.binding b k with
  | outside i =>
      cases i with
      | zero =>
          rw [Q084SupplierSpine.binding, Nat.pred_succ, body] at h
          change Binding.supplied = Binding.frame q at h
          contradiction
      | succ i =>
          rw [Q084SupplierSpine.binding, Nat.pred_succ, body] at h
          change Binding.outside i = Binding.frame q at h
          contradiction
  | supplied =>
      rw [Q084SupplierSpine.binding, Nat.pred_succ, body] at h
      change Binding.supplied = Binding.frame q at h
      contradiction
  | frame r =>
      rw [Q084SupplierSpine.binding, Nat.pred_succ, body] at h
      change Binding.frame r = Binding.frame q at h
      cases h
      exact rfl

theorem bindingLamSuccOutside {b : Term} {k i : Nat}
    (h : Q084SupplierSpine.binding b k = .outside (i+1)) :
    Q084SupplierSpine.binding (.lam b) (k+1) = .outside i := by
  simp only [Q084SupplierSpine.binding, Nat.pred_succ]
  rw [h]
  rfl

theorem bindingLamSuccSupplied {b : Term} {k : Nat}
    (h : Q084SupplierSpine.binding b k = .outside 0) :
    Q084SupplierSpine.binding (.lam b) (k+1) = .supplied := by
  simp only [Q084SupplierSpine.binding, Nat.pred_succ]
  rw [h]
  rfl

theorem bindingLamZeroFrame {b : Term} {q : Nat}
    (h : Q084SupplierSpine.binding b 0 = .frame q) :
    Q084SupplierSpine.binding (.lam b) 0 = .frame (q+1) := by
  simp only [Q084SupplierSpine.binding, Nat.pred_zero]
  rw [h]
  rfl

theorem bindingLamZeroSelected {b : Term}
    (h : Q084SupplierSpine.binding b 0 = .outside 0) :
    Q084SupplierSpine.binding (.lam b) 0 = .frame 0 := by
  simp only [Q084SupplierSpine.binding, Nat.pred_zero]
  rw [h]
  rfl

theorem bindingLamZeroOutside {b : Term} {i : Nat}
    (h : Q084SupplierSpine.binding b 0 = .outside (i+1)) :
    Q084SupplierSpine.binding (.lam b) 0 = .outside i := by
  simp only [Q084SupplierSpine.binding, Nat.pred_zero]
  rw [h]
  rfl

theorem bindingLamZeroFrameInv {b : Term} {q : Nat}
    (h : Q084SupplierSpine.binding (.lam b) 0 = .frame q) :
    (q = 0 ∧ Q084SupplierSpine.binding b 0 = .outside 0) ∨
      (∃ r, q = r+1 ∧ Q084SupplierSpine.binding b 0 = .frame r) := by
  cases body : Q084SupplierSpine.binding b 0 with
  | outside i =>
      cases i with
      | zero =>
          rw [Q084SupplierSpine.binding, Nat.pred_zero, body] at h
          change Binding.frame 0 = Binding.frame q at h
          cases h
          left
          exact ⟨rfl,rfl⟩
      | succ i =>
          rw [Q084SupplierSpine.binding, Nat.pred_zero, body] at h
          change Binding.outside i = Binding.frame q at h
          contradiction
  | supplied =>
      rw [Q084SupplierSpine.binding, Nat.pred_zero, body] at h
      change Binding.supplied = Binding.frame q at h
      contradiction
  | frame r =>
      rw [Q084SupplierSpine.binding, Nat.pred_zero, body] at h
      change Binding.frame (r+1) = Binding.frame q at h
      have eq : q = r+1 := by cases h; rfl
      right
      exact ⟨r,eq,rfl⟩

inductive AfterPath {V : Type} (S : V → Prop) (P D : Nat) :
    Nat → Nat → List V → Term → V → Prop where
  | var {i g v} (selected : S v) (atI : g[i]? = some v) :
      AfterPath S P D 0 P g (.var i) v
  | app {q k g f u v b}
      (side : SideAfter D S g u)
      (selected : S v)
      (fn : AfterPath S P D q (k+1) g f v) :
      AfterPath S P D q k g (.app f u) b
  | lamMatched {q k g a b c}
      (waiting : 0 < k)
      (selected : S c) (unselected : ¬ S a) (bodySelected : S b)
      (body : AfterPath S P D q (k-1) (a :: g) bTerm b) :
      AfterPath S P D q k g (.lam bTerm) c
  | lamFrame {q g a b c}
      (remaining : 0 < q)
      (selected : S c) (unselected : ¬ S a) (bodySelected : S b)
      (body : AfterPath S P D (q-1) 0 (a :: g) bTerm b) :
      AfterPath S P D q 0 g (.lam bTerm) c

inductive BeforePath {V : Type} (S : V → Prop) (P D H : Nat) :
    Nat → Nat → List V → Term → V → Prop where
  | app {q k g f u v b}
      (side : SideBefore S g u)
      (selected : S v)
      (fn : BeforePath S P D H q (k+1) g f v) :
      BeforePath S P D H q k g (.app f u) b
  | lamMatched {q k g a b c}
      (waiting : 0 < k)
      (selected : S c) (unselected : ¬ S a) (bodySelected : S b)
      (body : BeforePath S P D H q (k-1) (a :: g) bTerm b) :
      BeforePath S P D H q k g (.lam bTerm) c
  | lamFrame {q g a b c}
      (remaining : 0 < q)
      (selected : S c) (unselected : ¬ S a) (bodySelected : S b)
      (body : BeforePath S P D H (q-1) 0 (a :: g) bTerm b) :
      BeforePath S P D H q 0 g (.lam bTerm) c
  | special {q g a b c}
      (selected : S c) (bodySelected : S b)
      (same : H = q + (D-P))
      (body : AfterPath S P D q 0 (a :: g) bTerm b) :
      BeforePath S P D H 0 0 g (.lam bTerm) c

/-! Context operations used by the two inductions. -/

private theorem beforeLift {S : V → Prop}
    (env : BeforeEnv S d g e) :
    BeforeEnv S (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  obtain ⟨t,loc,proper,selected⟩ := env i v atI
  refine ⟨t.rename Nat.succ, ?_, properRen (r := Nat.succ) proper (fun _ h => h), ?_⟩
  · simp [loc]
  · intro yes
    rw [selected yes]
    simp only [Q062OneConflict.packageRen]

private theorem beforeExtend {S : V → Prop}
    (env : BeforeEnv S d g e) (proper : Proper d t)
    (unselected : ¬ S a) :
    BeforeEnv S d (a :: g) (t :: e) := by
  intro i v atI
  cases i with
  | zero => cases atI; exact ⟨t,rfl,proper,fun yes => (unselected yes).elim⟩
  | succ i => exact env i v atI

private theorem afterLift {S : V → Prop}
    (env : AfterEnv S D r special d g e) :
    AfterEnv S D (r.rename Nat.succ) special (.star :: d)
      g (e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  obtain ⟨t,loc,proper,atSpecial,selected⟩ := env i v atI
  refine ⟨t.rename Nat.succ, ?_, properRen (r := Nat.succ) proper (fun _ h => h), ?_, ?_⟩
  · simp [loc]
  · intro eq
    rw [atSpecial eq, Q048OpenTails.prefixRen]
  · intro ne yes
    rw [selected ne yes]
    simp only [Q062OneConflict.packageRen]

private theorem afterExtend {S : V → Prop}
    (env : AfterEnv S D r special d g e) (proper : Proper d t)
    (unselected : ¬ S a) :
    AfterEnv S D r (special+1) d (a :: g) (t :: e) := by
  intro i v atI
  cases i with
  | zero =>
      cases atI
      refine ⟨t,rfl,proper,?_,?_⟩
      · intro eq; omega
      · intro _ yes; exact (unselected yes).elim
  | succ i =>
      obtain ⟨u,loc,pu,atSpecial,selected⟩ := env i v atI
      refine ⟨u,by simp [loc],pu,?_,?_⟩
      · intro eq; apply atSpecial; omega
      · intro ne yes; apply selected (by omega) yes

private theorem afterSpecial {S : V → Prop}
    (env : BeforeEnv S d g e) :
    AfterEnv S D (.var 0) 0 (.star :: d) (a :: g)
      (prefixTy D (.var 0) :: e.map (Ty.rename Nat.succ)) := by
  intro i v atI
  cases i with
  | zero =>
      cases atI
      exact ⟨prefixTy D (.var 0),rfl,properPrefix D (.var rfl),by intro _; rfl,
        fun _ _ => by omega⟩
  | succ i =>
      obtain ⟨t,loc,proper,selected⟩ := env i v atI
      refine ⟨t.rename Nat.succ,?_,properRen (r := Nat.succ) proper (fun _ h => h),?_,?_⟩
      · simp [loc]
      · intro eq; omega
      · intro ne yes
        rw [selected yes]
        simp only [Q062OneConflict.packageRen]

private theorem popPrefix {n : Nat}
    (head : SystemF d e f (prefixTy (n+1) t))
    (arg : SystemF d e u a) (proper : Proper d a) :
    SystemF d e (.app f u) (prefixTy n t) := by
  have opened := SystemF.inst head proper
  simpa [prefixTy,instantiate,Ty.subst,tySR,tyIdentity] using opened.app arg

private theorem callerStable (D H : Nat) :
    (callerScheme D H).rename Nat.succ = callerScheme D H := by
  simp [callerScheme,Ty.rename,Q048OpenTails.prefixRen,upRen]

/-! The post-selected induction.  At a variable, the special declaration has
    exactly `prefixTy D r`; `P` is the total number of arguments that will be
    consumed before the final result. -/

theorem afterType {V : Type} {S : V → Prop} {P D q k special : Nat}
    {r : Ty} {d : List Kind} {g : List V} {e : List Ty}
    {m : Term} {v : V}
    (path : AfterPath S P D q k g m v)
    (env : AfterEnv S D r special d g e)
    (tail : Proper d r)
    (bound : P ≤ D) :
    SystemF d e m (prefixTy (D-P+k+q) r) := by
  induction path generalizing d e r special with
  | @var i g v selected atI =>
      obtain ⟨t,loc,proper,atSpecial,selectedType⟩ := env i v atI
      have target : D-P+P = D := by omega
      by_cases here : i = special
      · rw [atSpecial here] at loc
        simpa [target] using (SystemF.var loc (properPrefix D tail))
      · rw [selectedType here selected] at loc
        have hvar : SystemF d e (.var _) (packageTy 0) :=
          .var loc (properPackage 0)
        simpa [target,prefixTy] using Q048OpenTails.openPackage hvar (properPrefix D tail)
  | @app q k g f u v b side selected fn ih =>
      obtain ⟨a,proper,typed⟩ := side env tail
      have head := ih (env := env) (r := r) tail
      have head' : SystemF d e f
          (prefixTy ((D-P+k+q)+1) r) := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using head
      have used := popPrefix head' typed proper
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using used
  | @lamMatched bTerm q k g a b c waiting selected unselected bodySelected body ih =>
      have lifted := afterLift env
      have bodyEnv := afterExtend lifted (t := Ty.var 0) (Proper.var rfl) unselected
      have bodyTyped := ih (r := r.rename Nat.succ) (special := special+1)
        bodyEnv (properRen (r := Nat.succ) tail (fun _ h => h))
      have result := SystemF.gen (.lam (.var rfl) bodyTyped)
      have hp : D-P+P = D := Nat.sub_add_cancel bound
      have count : D-P+k+q = (D-P+(k-1)+q)+1 := by omega
      rw [count]
      simpa only [prefixTy,Q048OpenTails.prefixRen] using result
  | @lamFrame bTerm q g a b c remaining selected unselected bodySelected body ih =>
      have lifted := afterLift env
      have bodyEnv := afterExtend lifted (t := Ty.var 0) (Proper.var rfl) unselected
      have bodyTyped := ih (r := r.rename Nat.succ) (special := special+1)
        bodyEnv (properRen (r := Nat.succ) tail (fun _ h => h))
      have result := SystemF.gen (.lam (.var rfl) bodyTyped)
      have hp : D-P+P = D := Nat.sub_add_cancel bound
      have count : D-P+0+q = (D-P+0+(q-1))+1 := by omega
      rw [count]
      simpa only [prefixTy,Q048OpenTails.prefixRen,callerStable,Nat.add_zero] using result

/-! The pre-selected induction.  Every ordinary frame contributes one outer
    prefix.  The marked frame is the only place where a caller scheme is
    introduced. -/

theorem beforeType {V : Type} {S : V → Prop} {P D H q k : Nat}
    {d : List Kind} {g : List V} {e : List Ty} {m : Term} {v : V}
    (path : BeforePath S P D H q k g m v)
    (env : BeforeEnv S d g e)
    (bound : P ≤ D) :
    SystemF d e m (prefixTy (q+k) (callerScheme D H)) := by
  induction path generalizing d e with
  | @app q k g f u v b side selected fn ih =>
      obtain ⟨a,proper,typed⟩ := side env
      have head := ih (env := env)
      have used := popPrefix head typed proper
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using used
  | @lamMatched bTerm q k g a b c waiting selected unselected bodySelected body ih =>
      have lifted := beforeLift env
      have bodyEnv := beforeExtend lifted (t := Ty.var 0) (Proper.var rfl) unselected
      have bodyTyped := ih bodyEnv
      have result := SystemF.gen (.lam (.var rfl) bodyTyped)
      have count : q+k = (q+(k-1))+1 := by omega
      rw [count]
      simpa only [prefixTy,Q048OpenTails.prefixRen,callerStable] using result
  | @lamFrame bTerm q g a b c remaining selected unselected bodySelected body ih =>
      have lifted := beforeLift env
      have bodyEnv := beforeExtend lifted (t := Ty.var 0) (Proper.var rfl) unselected
      have bodyTyped := ih bodyEnv
      have result := SystemF.gen (.lam (.var rfl) bodyTyped)
      have count : q = (q-1)+1 := by omega
      rw [count]
      simpa only [prefixTy,Q048OpenTails.prefixRen,callerStable,Nat.add_zero] using result
  | @special bTerm q g a b c selected bodySelected same body =>
      have env' := afterSpecial (D := D) (a := a) env
      have bodyTyped := afterType (D := D) (r := .var 0) (special := 0)
        body env' (Proper.var (i := 0) rfl) bound
      have codomain : prefixTy (D-P+q) (.var 0) = prefixTy H (.var 0) := by
        rw [same]
        simp [Nat.add_comm]
      have lam : SystemF (.star :: d)
          (e.map (Ty.rename Nat.succ))
          (.lam bTerm)
          (.arr (prefixTy D (.var 0)) (prefixTy H (.var 0))) := by
        apply SystemF.lam (properPrefix D (Proper.var (i := 0) rfl))
        simpa [codomain] using bodyTyped
      have result := SystemF.gen lam
      simpa [callerScheme,prefixTy] using result

/-- The exact uniform scheme expected by Q085 once the graph worker supplies
    the indexed mixed-spine witness.  `F` is the total number of unmatched
    frames and `P` is the terminal pending count. -/
theorem mixedSchemeOfPath {V : Type} {S : V → Prop}
    {W : Term} {v : V} (F j P D : Nat)
    (path : BeforePath S P D (F-1-j+(D-P)) j 0 [] W v)
    (bound : P ≤ D) :
    ∀ {d : List Kind} {e : List Ty},
      SystemF d e W
        (prefixTy j (callerScheme D (F-1-j+(D-P)))) := by
  intro d e
  apply beforeType path
  · intro i v atI
    simp at atI
  · exact bound

end Problem5.Work.Q085MixedScheme
