import Problem5.Solution

/-!
Print the named calculi used by the published statement. CI compares this output
with the research library. The indexed calculi are copied verbatim and compared
as source files.
-/
open Problem5.Work

#print Q007.Named.Ty
#print Q007.Named.sameSign
#print Q007.Named.valid
#print Q007.Named.NamedSubst.subst
#print Q007.Named.NamedSubst.unfold
#print Q007.Named.HasType

#print Q006NormalAssignment.Expr
#print Q006NormalAssignment.update
#print Q006NormalAssignment.bind
#print Q006NormalAssignment.Expr.code
#print Q006NormalAssignment.Expr.free
#print Q006NormalAssignment.SameVar
#print Q006NormalAssignment.Alpha
#print Q006NormalAssignment.Replace
#print Q006NormalAssignment.Equal
#print Q006NormalAssignment.Entry
#print Q006NormalAssignment.index
#print Q006NormalAssignment.Kinding
#print Q006NormalAssignment.Subject
#print Q006NormalAssignment.Subject.code
#print Q006NormalAssignment.ContextAlpha
#print Q006NormalAssignment.Assign
