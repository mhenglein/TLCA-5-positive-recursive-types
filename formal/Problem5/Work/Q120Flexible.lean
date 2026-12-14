import Problem5.Work.Q118CoverageDepth

namespace Problem5.Work.Q120Flexible
open Q115ShapeTyping (Shape shape)
open Q039LinearExpansion (nodes)
open Q031FixedObserver (occurrences)
open Q001Basis (InScope)

local macro "finite%" id:ident : term => do
  let base := `Problem5.Work.Q110FiniteTyping
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev Scheme := finite% Scheme
private abbrev bot := finite% Scheme.bot
private abbrev infer := finite% infer
private abbrev applyResult := finite% applyResult
private abbrev lambdaResult := finite% lambdaResult

/-- All members accept any argument. A member applied to a member returns a member. -/
private inductive Flex : Scheme → Prop where
  | any : Flex bot
  | id : Flex (finite% Scheme.ident)
  | first : Flex (finite% Scheme.first)
  | three : Flex (finite% Scheme.firstThree)
  | const : Flex s → Flex ((finite% Scheme.const) s)

private theorem stable (h : Flex f) (u : Scheme) :
    ∃ r, applyResult f u = some r ∧ (Flex u → Flex r) := by
  cases h with
  | any => exact ⟨_,rfl,fun _ => .any⟩
  | id => exact ⟨_,rfl,fun h => h⟩
  | first => exact ⟨_,rfl,fun h => .const h⟩
  | three => exact ⟨_,rfl,fun h => .const (.const h)⟩
  | const h => exact ⟨_,rfl,fun _ => h⟩

private def short : Shape → Bool
  | .var | .lam .var | .lam (.lam .var) => true
  | _ => false

/-- A success certifies a typing. True also certifies membership in Flex. -/
def rank : Shape → Option Bool
  | .var => some true
  | .lam b => (rank b).map (fun x => x && short b)
  | .app (.lam b) u => if rank u == some true then rank b else none
  | .app f u => if rank f == some true then rank u else none

private theorem shortCases (hit : short (shape b) = true) :
    b = .var 0 ∨ b = .lam (.var 1) ∨ b = .lam (.lam (.var 2)) ∨ occurrences 0 b = 0 := by
  cases b with
  | app => contradiction
  | var i =>
    by_cases eq : i = 0 <;> simp [occurrences,eq,Ne.symm]
  | lam b =>
    cases b with
    | app => contradiction
    | var i =>
      by_cases eq : i = 1 <;> simp [occurrences,eq,Ne.symm]
    | lam b =>
      cases b with
      | lam | app => contradiction
      | var i =>
        by_cases eq : i = 2 <;> simp [occurrences,eq,Ne.symm]

private def Result (x : Bool) (res : Option Scheme) :=
  ∃ s, res = some s ∧ (x = true → Flex s)

private theorem wrap (body : Result x res) (b : Term) :
    Result (x && short (shape b)) (lambdaResult b res) := by
  obtain ⟨s,rfl,hs⟩ := body
  change Result _ (if b = .var 0 then some (finite% Scheme.ident)
    else if b = .lam (.var 1) then some (finite% Scheme.first)
    else if b = .lam (.lam (.var 2)) then some (finite% Scheme.firstThree)
    else if occurrences 0 b = 0 then some ((finite% Scheme.const) s)
    else some ((finite% Scheme.arr) bot s))
  split
  · exact ⟨_,rfl,fun _ => .id⟩
  next n0 =>
    split
    · exact ⟨_,rfl,fun _ => .first⟩
    next n1 =>
      split
      · exact ⟨_,rfl,fun _ => .three⟩
      next n2 =>
        split
        · exact ⟨_,rfl,fun h => .const (hs (Bool.and_eq_true_iff.mp h).1)⟩
        next nz =>
          refine ⟨_,rfl,fun h => ?_⟩
          rcases shortCases (Bool.and_eq_true_iff.mp h).2 with a | a | a | a <;> contradiction

private def Good (g : List Scheme) := ∀ s ∈ g, Flex s

private theorem goodCons (h : Good g) (f : Flex a) : Good (a::g) := by
  intro s mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact f
  · exact h s tail

private theorem sound {g : List Scheme} (m : Term) (bound : nodes m ≤ n) (scope : InScope g.length m)
    (good : Good g) (hit : rank (shape m) = some x) : Result x (infer n g m) := by
  induction n generalizing m g x with
  | zero => cases m <;> simp [nodes] at bound
  | succ n ih =>
    cases m with
    | var i =>
      exact ⟨g[i]'scope,List.getElem?_eq_getElem scope,fun _ => good _ (List.getElem_mem _)⟩
    | lam b =>
      rw [nodes] at bound
      rw [shape,rank] at hit
      obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact wrap (ih b (by omega) scope (goodCons good .any) hr) b
    | app f u =>
      rw [nodes] at bound
      have combine (ff : rank (shape f) = some true) (uu : rank (shape u) = some x)
          (other : ∀ b, f ≠ .lam b) : Result x (infer (n+1) g (.app f u)) := by
        obtain ⟨s,hs,fs⟩ := ih f (by omega) scope.1 good ff
        obtain ⟨a,ha,fa⟩ := ih u (by omega) scope.2 good uu
        obtain ⟨r,hr,fr⟩ := stable (fs rfl) a
        refine ⟨r,?_,fun t => fr (fa t)⟩
        cases f with
        | lam => exact (other _ rfl).elim
        | var | app =>
          change (infer n g u).bind (fun a =>
            (infer n g _).bind (fun s => applyResult s a)) = some r
          rw [ha,hs]
          exact hr
      cases f with
      | lam b =>
        change (if rank (shape u) == some true then rank (shape b) else none) = some x at hit
        split at hit
        next ok =>
          obtain ⟨s,hs,fs⟩ := ih u (x := true) (by omega) scope.2 good (beq_iff_eq.mp ok)
          rw [nodes] at bound
          change Result x ((infer n g u).bind (fun a => infer n (a :: g) b))
          rw [hs]
          exact ih b (by omega) scope.1 (goodCons good (fs rfl)) hit
        next => contradiction
      | var i =>
        exact combine rfl hit (by simp)
      | app a b =>
        change (if rank (shape (.app a b)) == some true then rank (shape u) else none) = some x at hit
        split at hit
        next ok => exact combine (beq_iff_eq.mp ok) hit (by simp)
        next => contradiction

theorem covered (sc : InScope 0 m) (ok : (rank (shape m)).isSome = true) :
    Q110FiniteTyping.covered m = true := by
  obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨r,e,_⟩ := sound m (Nat.le_refl _) (g := []) sc (by intro s hs; contradiction) h
  exact Bool.or_eq_true_iff.mpr (.inr (Option.isSome_iff_exists.mpr ⟨r,e⟩))

end Problem5.Work.Q120Flexible
