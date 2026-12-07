import Problem5.Work.Q004
import Problem5.Work.Q110FiniteTyping

namespace Problem5.Work.Q115ShapeTyping
open Omega
open Q004 (FType)
open Q001Basis (InScope)

inductive Shape where
  | var
  | lam (body : Shape)
  | app (fn arg : Shape)
  deriving DecidableEq, Inhabited

def shape : Term → Shape
  | .var _ => .var
  | .lam b => .lam (shape b)
  | .app f u => .app (shape f) (shape u)

private abbrev Typed (d : List Kind) (g : List FType) (m : Term) (a : FType) :=
  HasType d (g.map FType.type) m a.type

private theorem kind (t : FType) : HasKind d t.type .star := by
  induction t with
  | bot => exact .all (.var rfl)
  | arr _ _ ha hb => exact .arr ha hb

private def applyType : Option FType → Option FType → Option FType
  | some .bot, some _ => some .bot
  | some (.arr a b), some x => if x = .bot ∨ x = a then some b else none
  | _, _ => none

private theorem applySound {f u : Term}
    (hf : ∀ a, fn = some a → Typed d g f a) (hu : ∀ a, arg = some a → Typed d g u a)
    (ok : applyType fn arg = some t) : Typed d g (.app f u) t := by
  cases fn with
  | none => contradiction
  | some z =>
    cases arg with
    | none => cases z <;> contradiction
    | some x =>
      cases z with
      | bot =>
        cases ok
        exact .app (.inst (hf _ rfl) (kind (.arr x .bot))) (hu _ rfl)
      | arr a b =>
        by_cases h : x = .bot ∨ x = a
        · simp [applyType, h] at ok; subst t
          rcases h with rfl | rfl
          · exact .app (hf _ rfl) (.inst (hu _ rfl) (kind a))
          · exact .app (hf _ rfl) (hu _ rfl)
        · simp [applyType, h] at ok

private def infer : Nat → List FType → Term → Option FType
  | 0, _, _ => none
  | _+1, g, .var i => g[i]?
  | n+1, g, .lam b => (infer n (.bot :: g) b).map (.arr .bot)
  | n+1, g, .app (.lam b) u => (infer n g u).bind fun a => infer n (a :: g) b
  | n+1, g, .app f u => applyType (infer n g f) (infer n g u)

private theorem inferSound (fuel : Nat) (ok : infer fuel g m = some t) : Typed d g m t := by
  induction fuel generalizing g m t with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | var i =>
      change g[i]? = some t at ok
      exact .var (by simp [List.getElem?_map, ok]) (kind t)
    | lam b =>
      cases h : infer n (.bot :: g) b with
      | none => simp [infer, h] at ok
      | some a => simp [infer, h] at ok; subst t; exact .lam (kind .bot) (ih h)
    | app f u =>
      cases f with
      | lam b =>
        cases arg : infer n g u with
        | none => simp [infer, arg] at ok
        | some a =>
          simp only [infer, arg, Option.bind_some] at ok
          exact .app (.lam (kind a) (ih ok)) (ih arg)
      | var i => exact applySound (fun _ h => ih h) (fun _ h => ih h) ok
      | app l r => exact applySound (fun _ h => ih h) (fun _ h => ih h) ok

private def pairs (fs us : List (Option FType)) : List (Option FType) :=
  (fs.flatMap fun f => us.map (applyType f)).eraseDups

/-- Compute possible results for every choice of in-scope variable at each leaf. -/
private def outcomes : Nat → List FType → Shape → List (Option FType)
  | 0, _, _ => [none]
  | _+1, g, .var => (g.map some).eraseDups
  | n+1, g, .lam b => ((outcomes n (.bot :: g) b).map (Option.map (.arr .bot))).eraseDups
  | n+1, g, .app (.lam b) u =>
    ((outcomes n g u).flatMap fun
      | none => [none]
      | some a => outcomes n (a :: g) b).eraseDups
  | n+1, g, .app f u => pairs (outcomes n g f) (outcomes n g u)

private theorem inPairs (hf : f ∈ fs) (hu : u ∈ us) : applyType f u ∈ pairs fs us :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨u, hu, rfl⟩⟩)

private theorem covers (fuel : Nat) (closed : InScope g.length m) :
    infer fuel g m ∈ outcomes fuel g (shape m) := by
  induction fuel generalizing g m with
  | zero => exact List.mem_singleton.mpr rfl
  | succ n ih =>
    cases m with
    | var i =>
      change g[i]? ∈ (g.map some).eraseDups
      have loc := List.getElem?_eq_getElem (l := g) (i := i) closed
      rw [loc]
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, List.mem_of_getElem? loc, rfl⟩)
    | lam b =>
      apply List.mem_eraseDups.mpr
      exact List.mem_map.mpr ⟨infer n (.bot :: g) b, ih (g := .bot :: g) closed, rfl⟩
    | app f u =>
      obtain ⟨cf, cu⟩ := closed
      cases f with
      | lam b =>
        apply List.mem_eraseDups.mpr
        apply List.mem_flatMap.mpr
        refine ⟨infer n g u, ih cu, ?_⟩
        cases arg : infer n g u with
        | none => simp [infer, arg]
        | some a => simpa [infer, arg] using ih (g := a :: g) cf
      | var i => exact inPairs (ih cf) (ih cu)
      | app l r => exact inPairs (ih cf) (ih cu)

def easy (fuel : Nat) (s : Shape) : Bool := !(outcomes fuel [] s).contains none

/-- If every possible assignment succeeds, every closed term of this shape has a target typing. -/
theorem easySound (scope : InScope 0 m) (ok : easy fuel (shape m) = true) : Omega.Typable m := by
  have member := covers fuel (g := []) scope
  cases result : infer fuel [] m with
  | none =>
    rw [result] at member
    simp [easy] at ok
    exact False.elim (ok member)
  | some t => exact ⟨[], [], t.type, by simp, inferSound fuel result⟩

/-- The same inexpensive check on one concrete assignment of variables. -/
def direct (m : Term) : Bool := (infer 14 [] m).isSome

theorem directSound (ok : direct m = true) : Omega.Typable m := by
  obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨[], [], t.type, by simp, inferSound 14 found⟩

end Problem5.Work.Q115ShapeTyping
