import Problem5.Work.Q110Erased
import Problem5.Work.Q110OrdinaryEleven

open Problem5 Problem5.Work Q115ShapeTyping
open Q031FixedObserver (occurrences)
open Q110Local (uses demand)
open Q110Spine (conflict head)

local macro "old%" id:ident : term => do
  let base := `Problem5.Work.Q110CoverageSeventeen
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev gen := old% shapes
private abbrev viable := old% viable
private abbrev close := old% closeShape
private abbrev leaves := old% leaves

private def keep (l : Nat) (f u : Term) : Bool :=
  !(conflict (head f) (head u)) &&
    match f with
    | .var i => decide (i < l) || (uses l 0 u && demand l 0 false u)
    | .lam b =>
        let n := occurrences 0 b
        Q110Head.nonvariable u && (decide (2 ≤ n) ||
          (n == 0 && uses l 0 u && demand l 0 false u)) &&
          (!(u == Term.identity || u == Term.kestrel) || Q110Saturated.bare 0 b)
    | .app _ _ => true

-- Within a surface lambda, require n further uses of its binder.
private def inside (k l n : Nat) : Shape → List Term
  | .var => if n == 0 then (List.range (l+k)).map Term.var
            else if n == 1 then [.var (l-1)] else []
  | .lam b => (inside k (l+1) n b).map Term.lam
  | .app f u =>
      (inside k l (n - leaves u) f).flatMap fun a =>
        (inside k l (n - occurrences (l-1) a) u).filterMap fun b =>
          if keep l a b then some (.app a b) else none

private def surface (k : Nat) (op : Bool) : Shape → List Term
  | .var => (List.range k).map Term.var
  | .lam b => (inside k 1 (if op then 2 else 0) b).map Term.lam
  | .app f u =>
      let args := surface k false u
      (surface k true f).flatMap fun a =>
        args.filterMap fun b => if keep 0 a b then some (.app a b) else none

private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\"lam\"," ++ serial b ++ "]"
  | .app f u => "[\"app\"," ++ serial f ++ "," ++ serial u ++ "]"

def main (args : List String) : IO Unit := do
  let [size] := args | throw (IO.userError "size required")
  let some n := size.toNat? | throw (IO.userError "natural size required")
  if n != 17 && n != 18 then throw (IO.userError "expected size 17 or 18")
  for k in (List.range (n-7)).reverse do
    let mut tested := 0
    let mut early := 0
    let mut ordinary := 0
    for i in [6:n-k-1] do
      let j := n-k-1-i
      if j == 1 && k == 0 then continue
      let us := (gen j j).filter (viable true)
      for f in gen i i do
        if !(viable true f) then continue
        if j == 1 then
          if let .lam _ := f then continue
        for u in us do
          let s := Shape.app f u
          if (Q118CoverageDepth.depth 0 (close k s)).isSome then continue
          for core in surface k false s do
            let m := Q001Basis.closeTerm k core
            tested := tested + 1
            if Q110FiniteTyping.covered m then early := early + 1
            else if Q110OrdinaryEleven.ordinary m then ordinary := ordinary + 1
            else IO.println (serial m)
    IO.println s!"row {k} {tested} {early} {ordinary}"
    (← IO.getStdout).flush

-- Both known terms must pass this search even though only one separates.
private def iterControl (middle : Bool) : Term :=
  let yz := Term.app (.var 1) (.var 0)
  let last := if middle then Term.app (.var 2) yz else yz
  let callback := Term.lam (.lam (.app (.var 1) (.lam (.app (.var 2) last))))
  .app (.lam (.app (.var 0) (.app (.var 0) Term.identity))) callback

private def retained (t : Term) : Bool :=
  let s := Q115ShapeTyping.shape t
  viable true s && !(Q118CoverageDepth.depth 0 s).isSome &&
    (surface 0 false s).contains t && !Q110FiniteTyping.covered t &&
    !Q110OrdinaryEleven.ordinary t

#guard retained (iterControl true) && retained (iterControl false)
