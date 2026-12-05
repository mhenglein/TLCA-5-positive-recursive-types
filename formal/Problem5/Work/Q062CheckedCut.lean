import Problem5.Work.Q062LayeredTyping

namespace Problem5.Work.Q062CheckedCut

open Q043ConsumerSets Q062LayeredTyping

/-- The finite certificate checks two bits per vertex and its actual children. -/
def checkVertex (edges : V → Option (V × V)) (prod use sel low : V → Bool) (v : V) : Bool :=
  (!use v || sel v) && match edges v with
    | none => true
    | some (a,b) =>
      (!low v || low b) && (!(prod v && sel v) || (sel b && (!sel a || (!low v && low a))))

theorem splitOfChecks (ok : ∀ v, checkVertex edges prod use sel low v = true) :
    Split edges (fun v => prod v) (fun v => use v) (fun v => sel v) (fun v => low v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v call
    have h := (Bool.and_eq_true_iff.mp (ok v)).1
    simpa [call] using h
  · intro v a b made selected edge
    have h := ok v
    simp [checkVertex,edge,made,selected] at h
    exact h.2.1
  · intro v a b lo edge
    have h := (Bool.and_eq_true_iff.mp (ok v)).2
    simp only [edge,Bool.and_eq_true] at h
    simpa [lo] using h.1
  · intro v a b made selected edge input
    have h := ok v
    simp [checkVertex,edge,made,selected,input] at h
    exact ⟨by simpa using h.2.2.1,h.2.2.2⟩

theorem certificate (inc : Incidence edges (fun v => prod v = true) (fun v => use v = true) g m v)
    (ok : ∀ v, checkVertex edges prod use sel low v = true) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => Q048OpenTails.packageTy 0)) m t :=
  graphSplit inc (splitOfChecks ok)

end Problem5.Work.Q062CheckedCut
