import Problem5.Work.Q119MixedCandidates
import Problem5.Work.Q119Iteration
import Problem5.Work.Q119Captured
import Problem5.Work.Q116PruningPositive
import Problem5.Work.Q117RebindingPositive
import Problem5.Work.Q110OneGapTarget

namespace Problem5.Work.Q119MixedResult
private abbrev Certificate := {m : Term // Omega.Typable m}

private def pack (ts : List Term) (ok : ∀ {m}, m ∈ ts → Omega.Typable m) : List Certificate :=
  ts.attach.map fun m => ⟨m.val, ok m.property⟩

private def earlier (i : Fin Q116PruningPositive.terms.length) : Certificate :=
  ⟨Q116PruningPositive.terms[i], Q116PruningPositive.typable (List.getElem_mem ..)⟩

private def previous : List Certificate :=
  [earlier ⟨10, by decide⟩, earlier ⟨16, by decide⟩, earlier ⟨11, by decide⟩,
   earlier ⟨18, by decide⟩, earlier ⟨13, by decide⟩, earlier ⟨12, by decide⟩,
   earlier ⟨20, by decide⟩, earlier ⟨22, by decide⟩, earlier ⟨14, by decide⟩,
   ⟨Q117RebindingPositive.terms[0], Q117RebindingPositive.typable (List.getElem_mem ..)⟩,
   ⟨Q117RebindingOmega.subject, Q117RebindingOmega.typable⟩,
   ⟨Q110Shorter.shortWitness, Q110OneGapTarget.shortWitnessOmega⟩]

private def captured : List Certificate :=
  [.single, .double, .feed].map fun use =>
    ⟨Q119Captured.subject use, Q119Captured.typable use⟩

private def certified : List Certificate :=
  pack Q119MixedCandidates.terms Q119MixedCandidates.typable ++
  pack Q119Iteration.mixedTerms Q119Iteration.mixedTypable ++ captured ++ previous ++
  pack Q119MixedCandidates.specialTerms Q119MixedCandidates.specialTypable

/-- Zero-based positions in the graph-positive mixed-edit census, in certificate order. -/
def indices : List Nat :=
  Q119MixedCandidates.strictIndices ++ Q119Iteration.mixedRows ++ [151, 266, 267] ++
  [158, 265, 272, 299, 300, 301, 329, 336, 337, 340, 339, 334] ++
  [88, 228, 263, 269, 328]

def candidates : List Term := certified.map Subtype.val

theorem count : candidates.length = 342 := by decide +kernel
theorem distinct : candidates.Nodup := by decide +kernel
theorem everyIndex : (List.range 342).all indices.contains = true := by decide +kernel

/-- Every term in the size-15-to-23 graph-positive mixed-edit table has an unrestricted Fω typing. -/
theorem typable (h : m ∈ candidates) : Omega.Typable m := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  exact c.property

end Problem5.Work.Q119MixedResult
