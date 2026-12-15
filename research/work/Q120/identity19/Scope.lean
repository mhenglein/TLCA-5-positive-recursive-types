import Problem5.Work.Q120Data
import Problem5.Work.Q110DoubleBound

namespace Problem5.Work.Q120Identity19
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q115ShapeTyping (Shape shape)
open Q120Hints (Hint verified)

def subject (u : Term) : Term :=
  .app (.lam (.app (.var 0) (.app (.var 0) Term.identity))) u

theorem size (h : nodes u = 11) : nodes (subject u) = 19 := by
  change 7 + nodes u + 1 = 19
  rw [h]

theorem closed (h : InScope 0 u) : InScope 0 (subject u) :=
  ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, h⟩

/-- Keep the positive control on precisely this client. -/
theorem control : nodes Q110Double.callback = 12 ∧
    nodes (subject Q110Double.callback) = 20 ∧
    Positive.Typable (subject Q110Double.callback) ∧
    ¬ Omega.Typable (subject Q110Double.callback) :=
  ⟨rfl, Q110Double.size, ⟨[],_,by simp,Q110Double.positive⟩, Q110DoubleBound.noOmega⟩

def fill (d : Nat) : Shape → List Term
  | .var => (List.range d).map Term.var
  | .lam b => (fill (d+1) b).map Term.lam
  | .app f a => (fill d f).flatMap fun x => (fill d a).map (.app x)

private theorem filled (h : InScope d u) : u ∈ fill d (shape u) := by
  induction u generalizing d with
  | var i => exact List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩
  | lam b ih => exact List.mem_map.mpr ⟨b,ih h,rfl⟩
  | app f a hf ha =>
    exact List.mem_flatMap.mpr ⟨f,hf h.1,List.mem_map.mpr ⟨a,ha h.2,rfl⟩⟩

local macro "old%" id:ident : term => do
  let mod := `Problem5.Work.Q115ShapeCover
  return Lean.mkIdent (Lean.mkPrivateNameCore mod (mod ++ id.getId))

def patterns := (old% shapes) 11 11

private theorem listed (sc : InScope 0 u) (sz : nodes u = 11) :
    u ∈ patterns.flatMap (fill 0) := by
  have eq := (Q115ShapeCover.sizeShape u).trans sz
  have mem := (old% inShapes) (shape u) (Nat.le_of_eq eq)
  rw [eq] at mem
  exact List.mem_flatMap.mpr ⟨_,mem,filled sc⟩

/-- A direct marker must refer to an explicitly reserved argument.
All other hints are replayed on the complete application. -/
def accept (reserved : List Term) (u : Term) : Hint → Bool
  | .typed .direct => reserved.contains u
  | h => verified (subject u) h

def check (rs : List Term) : List Term → List Hint → Bool
  | [], [] => true
  | u::us, h::hs => accept rs u h && check rs us hs
  | _, _ => false

def Safe (u : Term) := Positive.Typable (subject u) → Omega.Typable (subject u)
def Done (rs : List Term) (ss : List Shape) :=
  ∀ u ∈ ss.flatMap (fill 0), InScope 0 u → u ∈ rs ∨ Safe u

private theorem sound (sc : InScope 0 u) (hit : accept rs u h = true) :
    u ∈ rs ∨ Safe u := by
  cases h with
  | negative => exact .inr fun hp => (Q120Hints.excludes (closed sc) hit hp).elim
  | typed e =>
    cases e with
    | direct => exact .inl (List.contains_iff_mem.mp hit)
    | cycle => contradiction
    | strict c =>
      have yes := Q120Check.targetSound (m := subject u) (e := .strict c) hit
      exact .inr fun _ => yes.resolve_left (by rintro (h|h) <;> cases h)
    | unary =>
      have yes := Q120Check.targetSound (m := subject u) (e := .unary) hit
      exact .inr fun _ => yes.resolve_left (by rintro (h|h) <;> cases h)

private theorem checked (ok : check rs us hs = true) (mem : u ∈ us) (sc : InScope 0 u) :
    u ∈ rs ∨ Safe u := by
  induction us generalizing hs with
  | nil => contradiction
  | cons v vs ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl|later
      · exact sound sc one
      · exact ih tail later

theorem batch (ok : check rs (ss.flatMap (fill 0)) hs = true) : Done rs ss :=
  fun _ h sc => checked ok h sc

theorem combine (a : Done rs xs) (b : Done rs ys) : Done rs (xs ++ ys) := by
  intro u h
  rw [List.flatMap_append] at h
  exact (List.mem_append.mp h).elim (a u) (b u)

theorem finish (all : Done rs ss) (eq : patterns = ss)
    (last : ∀ u ∈ rs, Omega.Typable (subject u))
    (sc : InScope 0 u) (sz : nodes u = 11) : Safe u := by
  subst ss
  exact (all u (listed sc sz) sc).elim (fun h _ => last u h) id

end Problem5.Work.Q120Identity19
