import Lean.Elab.Term
import Problem5.Work.Q120Stream

/- The readers emit constructor expressions only. No proof depends on
   correct decoding. Lean checks every generated expression and theorem. -/
namespace Problem5.Work.Q120Data
open Lean Q115ShapeTyping Q115SystemFCert Q120Hints Q120Check Omega

private def list (ty : Name) (xs : List Expr) :=
  xs.foldr (mkApp2 (mkApp (mkConst ``List.cons [0]) (mkConst ty)))
    (mkApp (mkConst ``List.nil [0]) (mkConst ty))

private def shapes (s : String) : Option Expr := do
  let mut stack : List Expr := []
  for c in s.toList.reverse do
    match c, stack with
    | 'v', _ => stack := mkConst ``Shape.var :: stack
    | 'L', a::xs => stack := mkApp (mkConst ``Shape.lam) a :: xs
    | 'A', a::b::xs => stack := mkApp2 (mkConst ``Shape.app) a b :: xs
    | _, _ => return ← none
  return list ``Shape stack

private def index (c : Char) : Option Nat :=
  if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat) else none

private def ty : Nat → List Char → Option (Expr × List Char)
  | 0, _ | _, [] => none
  | n+1, c::cs => do
    match c with
    | 'O' => return (mkApp2 (mkConst ``Ty.all) (mkConst ``Kind.star) (mkApp (mkConst ``Ty.var) (mkRawNatLit 0)), cs)
    | 'R' =>
      let (a,cs) ← ty n cs
      let (b,cs) ← ty n cs
      return (mkApp2 (mkConst ``Ty.arr) a b,cs)
    | 'U' =>
      let (a,cs) ← ty n cs
      return (mkApp2 (mkConst ``Ty.all) (mkConst ``Kind.star) a,cs)
    | _ => return (mkApp (mkConst ``Ty.var) (mkRawNatLit (← index c)),cs)

private def cert : Nat → List Char → Option (Expr × List Char)
  | 0, _ | _, [] => none
  | n+1, c::cs => do
    match c with
    | 'L' =>
      let (a,cs) ← ty n cs
      let (b,cs) ← cert n cs
      return (mkApp2 (mkConst ``Certificate.lam) a b,cs)
    | 'G' =>
      let (f,cs) ← cert n cs
      return (mkApp (mkConst ``Certificate.gen) f,cs)
    | 'I' =>
      let (f,cs) ← cert n cs
      let (a,cs) ← ty n cs
      return (mkApp2 (mkConst ``Certificate.inst) f a,cs)
    | 'A' =>
      let (f,cs) ← cert n cs
      let (u,cs) ← cert n cs
      return (mkApp2 (mkConst ``Certificate.app) f u,cs)
    | _ => return (mkApp (mkConst ``Certificate.var) (mkRawNatLit (← index c)),cs)

private def bit : Char → Option Bool
  | '0' => some false
  | '1' => some true
  | _ => none

private def merges : List Char → Option (List Merge)
  | [] => some []
  | i::j::b::xs => do return ((← index i, ← index j, ← bit b) :: (← merges xs))
  | _ => none

private def moves : List Char → Option (List Move)
  | [] => some []
  | i::b::xs => do return ((← index i, ← bit b) :: (← moves xs))
  | _ => none

private def hint (s : String) : Option Expr := do
  let typed := mkApp (mkConst ``Hint.typed)
  match s.toList with
  | ['D'] => return typed (mkConst ``Evidence.direct)
  | ['U'] => return typed (mkConst ``Evidence.unary)
  | 'S'::cs =>
    let (c,[]) ← cert cs.length cs | none
    return typed (mkApp (mkConst ``Evidence.strict) c)
  | 'N'::cs =>
    let [steps,start,walk] := (String.ofList cs).splitOn "." | none
    let some x := start.toNat? | none
    return mkApp3 (mkConst ``Hint.negative) (toExpr (← merges steps.toList))
      (mkRawNatLit x) (toExpr (← moves walk.toList))
  | _ => none

elab "patterns% " s:str : term => do
  let some e := shapes s.getString | throwError "invalid shape code"
  return e

elab "hints% " s:str : term => do
  let codes := s.getString
  let some es := (if codes.isEmpty then [] else codes.splitOn " ").mapM hint
    | throwError "invalid hint code"
  return list ``Hint es

end Problem5.Work.Q120Data
