import Problem5.Work.Q110Spine
import Problem5.Work.Q110Tower

namespace Problem5.Work.Q110TowerFlat
open Omega Q001Basis Q110Unary Q110UnaryNecessary Q110Tower
open Q025UniversalDomains (bottom bottomKind)

local macro "reuse%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

def Active (i : Nat) : Term → Prop
  | .var _ => False
  | .lam b => Active (i+1) b
  | .app (.var j) u => i = j ∨ Active i u
  | .app _ _ => False

private theorem rigid (un : Unary b) (sc : InScope Γ.length b)
    (ok : ∀ j, j < Γ.length → i ≠ j → Γ[j]? = some Role.uniform)
    (off : ¬ Active i b) : ∃ r, Derive Γ b r := by
  induction b generalizing i Γ with
  | var j => exact ⟨_,.var (getElem?_pos Γ j (show j < Γ.length from sc))⟩
  | lam b ih =>
    have step : ∀ j, j < (.uniform :: Γ).length → i+1 ≠ j →
        (.uniform :: Γ)[j]? = some Role.uniform := by
      intro j lt ne
      cases j with
      | zero => rfl
      | succ j => exact ok j (Nat.lt_of_succ_lt_succ lt) (by omega)
    obtain ⟨_,h⟩ := ih un sc step off
    exact ⟨_,.lam h⟩
  | app f u _ ih =>
    cases f with
    | lam | app => contradiction
    | var j =>
      rw [Active] at off
      obtain ⟨_,a⟩ := ih un sc.2 ok (fun yes => off (.inr yes))
      exact ⟨_,.call (.var (ok _ sc.1 (fun e => off (.inl e)))) a⟩

theorem silent (un : Unary b) (sc : InScope (k+2) b) (seed : j < k)
    (off : ¬ Active 0 b) (n : Nat) :
    Omega.Typable (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b)))) := by
  let env := List.replicate k Role.uniform
  have ok : ∀ i, i < (.plain :: .uniform :: env).length → 0 ≠ i →
      (.plain :: .uniform :: env)[i]? = some Role.uniform := by
    intro i lt ne
    cases i with
    | zero => contradiction
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => simp [env] at lt; simp [env,lt]
  obtain ⟨_,a⟩ := rigid (Γ := .plain :: .uniform :: env) un (by simpa [env]) ok off
  have t : Derive (.shared .uniform :: env) (chain j n) .uniform := by
    induction n with
    | zero => exact .var (by simp [env,seed])
    | succ _ ih => exact .feed (.var rfl) ih
  exact (reuse% Q110UnarySurface close) (.bind (.shared (.uniform a)) t)

/-- A lambda and a bare g always count. In the general arrow test
a call headed by g counts too. -/
def Needs (general : Bool) (i : Nat) : Term → Prop
  | .var j => i = j
  | .lam _ => True
  | .app (.var j) _ => general = true ∧ i = j
  | .app _ _ => True

/-- The public test omits g g, separately excluded by positivity. -/
def Special (general : Bool) (i : Nat) : Term → Prop
  | .var _ => False
  | .lam b => Special general (i+1) b
  | .app (.var j) u =>
    (i = j ∧ match u with | .var _ => False | _ => Needs general i u) ∨ Special general i u
  | .app _ _ => False

private def At (Γ : List Ty) (i : Nat) (a b : Ty) :=
  ∀ j : Nat, j < Γ.length → Γ[j]? = some (if i = j then Ty.arr a b else bottom)

private theorem push (ok : At Γ i a b) : At (bottom :: Γ) (i+1) a b := by
  intro j lt
  cases j with
  | zero => rfl
  | succ j => simpa using ok j (Nat.lt_of_succ_lt_succ lt)

private def Typed (general : Bool) (d : List Kind) (Γ : List Ty) (u : Term) (i : Nat) :=
  (∃ t, HasType d Γ u t) ∧ (¬ Needs general i u → ∀ t, HasKind d t .star → HasType d Γ u t)

private theorem inputTyping (ka : HasKind d a .star) (kb : HasKind d b .star)
    (un : Unary u) (sc : InScope Γ.length u) (ok : At Γ i a b)
    (clear : Q110Spine.forbidden u = false)
    (mode : general = false → a = bottom ∧ b = bottom)
    (off : ¬ Special general i u) : Typed general d Γ u i := by
  induction u generalizing Γ i with
  | var j =>
    have loc := ok j sc
    by_cases eq : i = j
    · rw [if_pos eq] at loc
      exact ⟨⟨_,.var loc (.arr ka kb)⟩,fun h => (h eq).elim⟩
    · rw [if_neg eq] at loc
      exact ⟨⟨_,.var loc bottomKind⟩,fun _ _ kt => .inst (.var loc bottomKind) kt⟩
  | lam u ih =>
    obtain ⟨⟨_,h⟩,_⟩ := ih un sc (push ok) clear off
    exact ⟨⟨_,.lam bottomKind h⟩,fun h => (h True.intro).elim⟩
  | app f u _ ih =>
    cases f with
    | lam | app => contradiction
    | var j =>
      rw [Special.eq_def] at off
      rw [Q110Spine.forbidden, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at clear
      obtain ⟨⟨_,h⟩,arg⟩ := ih un sc.2 ok clear.2 (fun hit => off (.inr hit))
      have loc := ok j sc.1
      by_cases eq : i = j
      · rw [if_pos eq] at loc
        have no : ¬ Needs general i u := by
          intro hit
          cases u with
          | var l =>
            have same : i = l := hit
            have := clear.1.1
            simp [Q110Spine.conflict,Q110Spine.head,← eq,← same] at this
          | lam | app => exact off (.inl ⟨eq,hit⟩)
        have y := HasType.app (.var loc (.arr ka kb)) (arg no a ka)
        refine ⟨⟨_,y⟩,?_⟩
        intro noCall t kt
        cases general with
        | true => exact (noCall ⟨rfl,eq⟩).elim
        | false =>
          rw [(mode rfl).2] at y
          exact .inst y kt
      · rw [if_neg eq] at loc
        have poly : ∀ t, HasKind d t .star → HasType d Γ (.app (.var j) u) t :=
          fun _ kt => .app (.inst (.var loc bottomKind) (.arr (Q012.resultKind h) kt)) h
        exact ⟨⟨_,poly _ ka⟩,fun _ => poly⟩

private abbrev arrow := Ty.arr (.var 0) (.var 1)
private abbrev both (w : Ty) := Ty.all .star (.all .star (.arr arrow (.arr bottom w)))

private theorem run (step : HasType [] Γ (.var 0) (both w)) (start : Γ[j+1]? = some bottom)
    (n : Nat) : ∃ a b, HasType [] Γ (chain j n) (.arr a b) := by
  induction n with
  | zero => exact ⟨bottom,bottom,.inst (.var start bottomKind) (.arr bottomKind bottomKind)⟩
  | succ _ ih =>
    obtain ⟨a,b,h⟩ := ih
    have ks : HasKind [] a .star ∧ HasKind [] b .star := by
      cases Q012.resultKind h with | arr ha hb => exact ⟨ha,hb⟩
    have use := (step.inst ks.2).inst ks.1
    change HasType [] Γ (.var 0) (.arr (.arr a (instantiate (b.rename Nat.succ) a)) _) at use
    have back : instantiate (b.rename Nat.succ) a = b := by
      rw [instantiate,Q006Confluence.tySR]
      exact Q006Confluence.tyIdentity b
    rw [back] at use
    exact ⟨_,_,.app use h⟩

theorem flat (un : Unary b) (sc : InScope (k+2) b) (seed : j < k)
    (clear : Q110Spine.forbidden b = false) (off : ¬ Special true 1 b) (n : Nat) :
    Omega.Typable (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b)))) := by
  let env := List.replicate k bottom
  have ok : At (arrow :: env) 0 (.var 0) (.var 1) := by
    intro i lt
    cases i with
    | zero => rfl
    | succ i => simp [env] at lt; simp [env,lt]
  have ka : HasKind [.star,.star] (.var 0) .star := .var rfl
  obtain ⟨⟨w,h⟩,_⟩ := inputTyping ka (.var rfl) un (by simpa [env]) (push ok) clear (by simp) off
  have cb : HasType [] env (.lam (.lam b)) (both w) := by
    refine .gen (.gen (.lam (.arr ka (.var rfl)) (.lam bottomKind ?_)))
    simp only [env,List.map_replicate]
    exact h
  have kw := Q012.resultKind cb
  have loc : (both w :: env)[j+1]? = some bottom := by simp [env,seed]
  obtain ⟨_,_,t⟩ := run (.var rfl kw) loc n
  exact (reuse% Q110OuterCall closeBottom) (.app (.lam kw t) cb)

def Lambda : Term → Prop
  | .lam _ => True
  | _ => False

theorem loop (un : Unary b) (sc : InScope (k+2) b) (seed : j < k)
    (clear : Q110Spine.forbidden b = false) (act : Active 0 b)
    (noLam : ¬ Lambda b) (off : ¬ Special false 1 b) (n : Nat) :
    Omega.Typable (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b)))) := by
  let env := List.replicate k bottom
  let e := Ty.arr bottom bottom
  have ok : At (e :: env) 0 bottom bottom := by
    intro i lt
    cases i with
    | zero => rfl
    | succ i => simp [env] at lt; simp [env,lt]
  have free : ¬ Needs false 1 b := by
    cases b with
    | var => contradiction
    | lam => exact (noLam True.intro).elim
    | app f u => cases f <;> first | contradiction | simp [Needs]
  have body := (inputTyping (d := []) bottomKind bottomKind un (by simpa [env]) (push ok)
    clear (by simp) off).2 free bottom bottomKind
  have ke : HasKind [] e .star := .arr bottomKind bottomKind
  have cb : HasType [] env (.lam (.lam b)) (.arr e e) := .lam ke (.lam bottomKind body)
  have t : HasType [] (.arr e e :: env) (chain j n) e := by
    induction n with
    | zero => exact .inst (.var (by simp [env,seed]; rfl) bottomKind) ke
    | succ _ ih => exact .app (.var rfl (.arr ke ke)) ih
  exact (reuse% Q110OuterCall closeBottom) (.app (.lam (.arr ke ke) t) cb)

/-- Three independent tests and the higher-kind test on one raw iterator. -/
theorem necessary (un : Unary b)
    (sc : InScope 0 (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b)))))
    (pos : Positive.Typable (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b)))))
    (neg : ¬ Omega.Typable (closeTerm k (.app (.lam (chain j n)) (.lam (.lam b))))) :
    Active 0 b ∧ Special true 1 b ∧ (Lambda b ∨ Special false 1 b) ∧
      (Inputs 1 b → Calls (.callback :: List.replicate k .ordinary) (.lam b)) := by
  have scope := (reuse% Q110UnaryNecessary unclose) k sc
  have seed : j < k := by
    have bound : InScope (k+1) (chain j n) := scope.1
    clear scope pos neg sc
    induction n with
    | zero => exact Nat.lt_of_succ_lt_succ bound
    | succ n ih => exact ih bound.2
  have size : InScope (k+2) b := scope.2
  have peel : ∀ l m, Q110Spine.forbidden (closeTerm l m) = Q110Spine.forbidden m := by
    intro l
    induction l with
    | zero => intro m; rfl
    | succ l ih => intro m; exact ih (.lam m)
  have h := Q110Spine.necessary pos
  rw [peel,Q110Spine.forbidden,Bool.or_eq_false_iff] at h
  have clear : Q110Spine.forbidden b = false := h.2
  have act : Active 0 b := Classical.byContradiction fun off => neg (silent un size seed off n)
  refine ⟨act,Classical.byContradiction (fun off => neg (flat un size seed clear off n)),?_,
    fun args => Q110Tower.necessary un args sc pos neg⟩
  by_cases lam : Lambda b
  · exact .inl lam
  · exact .inr (Classical.byContradiction fun off => neg (loop un size seed clear act lam off n))

end Problem5.Work.Q110TowerFlat
