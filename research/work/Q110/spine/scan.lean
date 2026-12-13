import Lean
import Problem5.Work.Q110Spine
open Problem5 Lean

private def readTerm : Nat → Json → Except String Problem5.Term
  | 0, _ => throw "term exceeds depth"
  | n+1, .arr #[.str "lam", b] => return .lam (← readTerm n b)
  | n+1, .arr #[.str "app", f, u] => return .app (← readTerm n f) (← readTerm n u)
  | _+1, v => return .var (← v.getNat?)

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let term ← IO.ofExcept ((Json.parse line).bind (readTerm 16))
    IO.println (if Work.Q110Spine.forbidden term then "1" else "0")
