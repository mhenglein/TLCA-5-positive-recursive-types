import Problem5.Work.Q097PermutationSites

namespace Problem5.Work.Q097PermutationLaws

open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context)
open Q072CanonicalCut (Laws)
open Q071ProducerEdges (FunctionalOn)
open Q076Contraction (slot)
open Q097PermutationSites

/-- Only the immediately applied lambda changes its result edge. -/
def Redirect (e : V → V → V → Prop) (h a b i x y : V) :=
  (i = h ∧ x = a ∧ y = b) ∨ (i ≠ h ∧ e i x y)

theorem functional (det : FunctionalOn e p) : FunctionalOn (Redirect e h a b) p := by
  intro i x y x' y' made one two
  rcases one with ⟨eq,rfl,rfl⟩|⟨ne,old⟩ <;> rcases two with ⟨eq',rfl,rfl⟩|⟨ne',old'⟩
  · exact ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  · exact det made old old'

private theorem unchanged (laws : Laws e p u g m l) (skip : ∀ s, l s ≠ h)
    (keep : ∀ {i a b}, i ≠ h → e i a b → e' i a b) : Laws e' p u g m l := by
  induction m generalizing g with
  | var => exact laws
  | lam b ih => exact ⟨laws.1,keep (skip .result) laws.2.1,ih laws.2.2 (fun s => skip (.body s))⟩
  | app f z hf hz =>
    exact ⟨laws.1,keep (skip (.fn .result)) laws.2.1,hf laws.2.2.1 (fun s => skip (.fn s)),
      hz laws.2.2.2 (fun s => skip (.arg s))⟩

private theorem slotNotRoot (c : Context) {s : Site m} (nz : s ≠ .result) : slot c s ≠ .result := by
  cases c <;> first | exact nz | intro eq; cases eq

/-- A local change of edge extends to any context, since the marked lambda's
    class occurs at its own literal site alone. -/
theorem around (c : Context) {l : Site (c.fill m) → V} {z : Site m} {f : Site n → Site m} (root : f .result = .result)
    (nz : z ≠ .result) (laws : Laws e p u g (c.fill m) l)
    (only : ∀ s, l s = h → s = slot c z)
    (keep : ∀ {i a b}, i ≠ h → e i a b → e' i a b)
    (hole : ∀ {g'}, Laws e p u g' m (fun s => l (slot c s)) →
      Laws e' p u g' n (fun s => l (slot c (f s)))) :
    Laws e' p u g (c.fill n) (fun s => l (liftMap f c s)) := by
  induction c generalizing g with
  | hole => exact hole laws
  | lam c ih =>
    refine ⟨laws.1,?_,ih laws.2.2 (fun s hs => Site.body.inj (only (.body s) hs)) @hole⟩
    change e' (l .result) (l .binder) (l (.body (liftMap f c .result)))
    rw [liftRoot f root]
    exact keep (fun eq => by cases only .result eq) laws.2.1
  | left c a ih =>
    have other (s : Site a) : l (.arg s) ≠ h := fun eq => by cases only (.arg s) eq
    refine ⟨?_,?_,ih laws.2.2.1 (fun s hs => Site.fn.inj (only (.fn s) hs)) @hole,
      unchanged laws.2.2.2 other @keep⟩
    · change u (l (.fn (liftMap f c .result))); rw [liftRoot f root]; exact laws.1
    · change e' (l (.fn (liftMap f c .result))) (l (.arg .result)) (l .result)
      rw [liftRoot f root]
      exact keep (fun eq => slotNotRoot c nz (Site.fn.inj (only (.fn .result) eq)).symm) laws.2.1
  | right a c ih =>
    have other (s : Site a) : l (.fn s) ≠ h := fun eq => by cases only (.fn s) eq
    refine ⟨laws.1,?_,unchanged laws.2.2.1 other @keep,
      ih laws.2.2.2 (fun s hs => Site.arg.inj (only (.arg s) hs)) @hole⟩
    change e' (l (.fn .result)) (l (.arg (liftMap f c .result))) (l .result)
    rw [liftRoot f root]
    exact keep (other _) laws.2.1

private abbrev oldRoot {b u v} : Site (old b u v) := .fn (.fn .result)
private abbrev newRoot {b u v} : Site (moved b u v) := .fn .result

theorem forward {l : Site (old b u v) → V} (laws : Laws e p k g (old b u v) l)
    (det : FunctionalOn e p) (only : ∀ s, l s = l oldRoot → s = oldRoot) :
    Laws (Redirect e (l oldRoot) (l (.fn (.arg .result))) (l .result)) p k g (moved b u v)
      (fun s => l (newToOld s)) := by
  let h := l oldRoot
  let E := Redirect e h (l (.fn (.arg .result))) (l .result)
  have inner := laws.2.2.1
  have z := inner.2.2.1
  obtain ⟨input,output⟩ := det z.1 z.2.1 inner.2.1
  change l (.fn (.fn (.body .result))) = l (.fn .result) at output
  have he : E h (l (.fn (.arg .result))) (l .result) := Or.inl ⟨rfl,rfl,rfl⟩
  have hb : Laws E p k (l (.fn (.fn .binder)) :: g) b (fun s => l (.fn (.fn (.body s)))) :=
    unchanged z.2.2 (fun s eq => by cases only (.fn (.fn (.body s))) eq) (fun ne e => Or.inr ⟨ne,e⟩)
  have hu : Laws E p k g u (fun s => l (.fn (.arg s))) :=
    unchanged inner.2.2.2 (fun s eq => by cases only (.fn (.arg s)) eq) (fun ne e => Or.inr ⟨ne,e⟩)
  have hv : Laws E p k g v (fun s => l (.arg s)) :=
    unchanged laws.2.2.2 (fun s eq => by cases only (.arg s) eq) (fun ne e => Or.inr ⟨ne,e⟩)
  have xv : Laws E p k (l (.fn (.fn .binder)) :: g) (Q013.renameTerm Nat.succ v)
      (fun s => l (.arg (unshift v Nat.succ s))) := renLaws hv (fun _ => rfl)
  refine ⟨inner.1,he,⟨z.1,?_,⟨?_,?_,hb,xv⟩⟩,hu⟩
  · exact input.symm ▸ he
  · change k (l (.fn (.fn (.body .result))))
    rw [output]; exact laws.1
  · change E (l (.fn (.fn (.body .result)))) (l (.arg (unshift v Nat.succ .result))) (l .result)
    rw [unshiftRoot,output]
    exact Or.inr ⟨(fun eq => by cases only (.fn .result) eq),laws.2.1⟩

theorem backward {l : Site (moved b u v) → V} (laws : Laws e p k g (moved b u v) l)
    (det : FunctionalOn e p) (only : ∀ s, l s = l newRoot → s = newRoot) :
    Laws (Redirect e (l newRoot) (l (.arg .result)) (l (.fn (.body (.fn .result))))) p k g (old b u v)
      (fun s => l (oldToNew s)) := by
  let h := l newRoot
  let E := Redirect e h (l (.arg .result)) (l (.fn (.body (.fn .result))))
  have z := laws.2.2.1
  have inner := z.2.2
  obtain ⟨input,output⟩ := det z.1 z.2.1 laws.2.1
  change l (.fn (.body .result)) = l .result at output
  have he : E h (l (.arg .result)) (l (.fn (.body (.fn .result)))) := Or.inl ⟨rfl,rfl,rfl⟩
  have hb : Laws E p k (l (.fn .binder) :: g) b (fun s => l (.fn (.body (.fn s)))) :=
    unchanged inner.2.2.1 (fun s eq => by cases only (.fn (.body (.fn s))) eq) (fun ne e => Or.inr ⟨ne,e⟩)
  have hu : Laws E p k g u (fun s => l (.arg s)) :=
    unchanged laws.2.2.2 (fun s eq => by cases only (.arg s) eq) (fun ne e => Or.inr ⟨ne,e⟩)
  have hv : Laws E p k (l (.fn .binder) :: g) (Q013.renameTerm Nat.succ v)
      (fun s => l (.fn (.body (.arg s)))) :=
    unchanged inner.2.2.2 (fun s eq => by cases only (.fn (.body (.arg s))) eq) (fun ne e => Or.inr ⟨ne,e⟩)
  refine ⟨inner.1,?_,⟨laws.1,he,⟨z.1,?_,hb⟩,hu⟩,unrenLaws hv (fun _ => rfl)⟩
  · change E (l (.fn (.body (.fn .result)))) (l (.fn (.body (.arg (shift v Nat.succ .result))))) (l .result)
    exact Or.inr ⟨(fun eq => by cases only (.fn (.body (.fn .result))) eq),output ▸ inner.2.1⟩
  · exact input.symm ▸ he

end Problem5.Work.Q097PermutationLaws
