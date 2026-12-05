import Problem5.Work.Q062LayeredTyping

namespace Problem5.Work.Q069DirectConflicts

open Omega Q043ConsumerSets Q048OpenTails Q062LayeredTyping Q062LowLabels

/-- The flag records immediate function position. Every other lambda must
    carry a label in exposed. The root, lambda bodies and operands are bare. -/
inductive Positioned {V : Type} (edges : V → Option (V × V)) (prod use exposed : V → Prop) :
    Bool → List V → Term → V → Prop where
  | var {g i v h} : g[i]? = some v → Positioned edges prod use exposed h g (.var i) v
  | lam {v a b g m h} : prod v → edges v = some (a,b) → (h = false → exposed v) →
      Positioned edges prod use exposed false (a::g) m b → Positioned edges prod use exposed h g (.lam m) v
  | app {v a b g f u h} : use v → edges v = some (a,b) → Positioned edges prod use exposed true g f v →
      Positioned edges prod use exposed false g u a → Positioned edges prod use exposed h g (.app f u) b

private def mark (h : Bool) (m : Term) (v : V) : Bool × V :=
  match m with
  | .lam _ => (h,v)
  | _ => (false,v)

private theorem bare (m : Term) (v : V) : mark false m v = (false,v) := by cases m <;> rfl
private theorem project (h : Bool) (m : Term) (v : V) : (mark h m v).2 = v := by cases m <;> rfl

/-- Retain two copies of each arrow head. All children are untagged. -/
def edgesOf (edges : V → Option (V × V)) (v : Bool × V) : Option ((Bool × V) × (Bool × V)) :=
  (edges v.2).map (fun (a,b) => ((false,a),(false,b)))

private def made (prod exposed : V → Prop) (v : Bool × V) := prod v.2 ∧ (v.1 = false → exposed v.2)
private def used (use : V → Prop) (v : Bool × V) := use v.2

private theorem tagged (h : Positioned edges prod use seen direct g m v) :
    Incidence (edgesOf edges) (made prod seen) (used use)
      (g.map (fun a => (false,a))) m (mark direct m v) := by
  induction h with
  | var found => exact .var (by simp [mark,found])
  | @lam v a b g m h p edge seen _ ih =>
    exact .lam (a := (false,a)) (b := (false,b)) ⟨p,seen⟩ (by simp [edgesOf,mark,edge]) (by simpa only [bare,List.map_cons] using ih)
  | @app v a b g f u direct call edge _ _ fn arg =>
    refine .app (v := mark true f v) (a := (false,a)) ?_ ?_ fn (by simpa only [bare] using arg)
    · simpa [used,project] using call
    · change edgesOf edges (mark true f v) = some ((false,a),(false,b))
      simp [edgesOf,project,edge]

private theorem edgeParts (hit : edgesOf edges v = some (a,b)) :
    edges v.2 = some (a.2,b.2) ∧ a.1 = false ∧ b.1 = false := by
  obtain ⟨⟨x,y⟩,old,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨old,rfl,rfl⟩

private theorem requiredDown
    (sel : Required (edgesOf edges) (made prod seen) (used use) v) :
    Required edges prod use v.2 := by
  induction sel with
  | used call => exact .used call
  | body _ p edge ih => exact .body ih p.1 (edgeParts edge).1

private theorem outputDown (p : Outputs (edgesOf edges) i j) :
    Outputs edges i.2 j.2 ∧ (i.1 = false → j.1 = false) := by
  induction p with
  | refl => exact ⟨.refl,id⟩
  | next edge _ ih => exact ⟨.next (edgeParts edge).1 ih.1,fun _ => ih.2 (edgeParts edge).2.2⟩

private theorem conflictDown
    (c : Conflict (edgesOf edges) (made prod seen) (Required (edgesOf edges) (made prod seen) (used use)) v) :
    Conflict edges prod (Required edges prod use) v.2 := by
  obtain ⟨p,s,a,b,edge,sel⟩ := c
  exact ⟨p.1,requiredDown s,a.2,b.2,(edgeParts edge).1,requiredDown sel⟩

/-- In the refined graph no dependency can end at an immediately applied lambda.
    Its projection is a dependency of the input graph ending at an exposed head. -/
theorem everyRefinedLink (dep : Depends (edgesOf edges) (made prod seen)
    (Required (edgesOf edges) (made prod seen) (used use)) i j) :
    Depends edges prod (Required edges prod use) i.2 j.2 ∧ seen j.2 := by
  obtain ⟨a,b,edge,path⟩ := dep.2.2
  have w := outputDown path
  exact ⟨⟨conflictDown dep.1,conflictDown dep.2.1,a.2,b.2,(edgeParts edge).1,w.1⟩,
    dep.2.1.1.2 (w.2 (edgeParts edge).2.1)⟩

/-- Applies to graph annotations that already identify a direct lambda with
    some unrelated site. Splitting its head restores the unlinked criterion. -/
theorem directGraph (h : Positioned edges prod use seen false g m v)
    (apart : ∀ i j, Depends edges prod (Required edges prod use) i j → ¬seen j) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  have safe i j (dep : Depends (edgesOf edges) (made prod seen)
      (Required (edgesOf edges) (made prod seen) (used use)) i j) : False := by
    obtain ⟨link,exposed⟩ := everyRefinedLink dep
    exact apart _ _ link exposed
  simpa only [List.map_map,Function.comp_def] using graphSeparated (tagged h) safe

end Problem5.Work.Q069DirectConflicts
