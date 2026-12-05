import Problem5.Work.IdentitySpectrum

namespace Problem5.Work.Q022Callbacks
open Omega Q020Spine Q023Normalization Q017IdentityTypes

/-- Constructor nodes, ignoring binder kinds and variable index magnitudes. -/
def nodes : Ty → Nat
  | .var _ => 1
  | .arr a b | .app a b => nodes a + nodes b + 1
  | .all _ b | .abs _ b => nodes b + 1

private theorem nodesRename (t : Ty) (r : Nat → Nat) : nodes (t.rename r) = nodes t := by
  induction t generalizing r <;> simp_all [Ty.rename, nodes]

private theorem vacuousNormal (ks : List Kind) (hn : BetaNormal t) :
    BetaNormal (vacuous ks t) := by
  induction ks generalizing t with
  | nil => exact hn
  | cons k ks ih => exact .all (ih (normalRename hn _))

private theorem vacuousNodes (ks : List Kind) (t : Ty) :
    nodes (vacuous ks t) = nodes t + ks.length := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => simp [vacuous,nodes,ih,nodesRename]; omega

/-- A rigid normal input of I can only gain nodes on reaching a normal output. -/
theorem rigidNormalSize (hu : BetaNormal u) (hv : BetaNormal v) (rigid : NoUniversal u)
    (typed : HasType d [] Term.identity (.arr u v)) : nodes u ≤ nodes v := by
  obtain ⟨ku,kv⟩ := (show HasKind d (.arr u v) .star from Q012.resultKind typed) |> fun
    | .arr a b => And.intro a b
  obtain ⟨ks,e⟩ := (SeparationCriteria.identityAtRigidDomain ku kv rigid).mp typed
  obtain ⟨_,l,r⟩ := Q006Confluence.convJoin e
  have eq := (normalStarEq hv l).symm.trans (normalStarEq (vacuousNormal ks hu) r)
  rw [eq,vacuousNodes]
  omega

/-- A shared answer in these two positions excludes the literal identity for all A,Q. -/
theorem noAnswerContraction : ¬HasType d [] Term.identity (.arr (.arr a q) q) := by
  intro h
  have hk := Q012.resultKind h
  cases hk with
  | arr kdom kq =>
    cases kdom with
    | arr ka _ =>
      obtain ⟨a',ha,ea⟩ := normalizeKind ka
      obtain ⟨q',hq,eq⟩ := normalizeKind kq
      have ka' := Q025UniversalDomains.normalKind ka ha ea
      have kq' := Q025UniversalDomains.normalKind kq hq eq
      have normalized := HasType.conv h (.arr (.arr ea eq) eq) (.arr (.arr ka' kq') kq')
      have bound := rigidNormalSize (.arr ha hq) hq (arrowNoUniversal _ _) normalized
      simp only [nodes] at bound
      omega

end Problem5.Work.Q022Callbacks
