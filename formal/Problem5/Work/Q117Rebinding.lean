import Problem5.Work.Q110Identity

namespace Problem5.Work.Q117Rebinding
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)

/-- In the removed lambda's body, k counts nearer binders and d counts outer binders. -/
inductive Rebind (d : Nat) : Nat → Term → Term → Prop where
  | nearer (h : i < k) : Rebind d k (.var i) (.var i)
  | chosen (h : j < d+k) : Rebind d k (.var k) (.var j)
  | farther (h : k < i) : Rebind d k (.var i) (.var (i-1))
  | lam : Rebind d (k+1) b b' → Rebind d k (.lam b) (.lam b')
  | app : Rebind d k f f' → Rebind d k u u' → Rebind d k (.app f u) (.app f' u')

/-- Remove exactly one lambda and rebind only its own occurrences. -/
inductive Removal : Nat → Term → Term → Prop where
  | here : Rebind d 0 b b' → Removal d (.lam b) b'
  | under : Removal (d+1) b b' → Removal d (.lam b) (.lam b')
  | fn : Removal d f f' → Removal d (.app f u) (.app f' u)
  | arg : Removal d u u' → Removal d (.app f u) (.app f u')

private def choices (d k : Nat) : Term → List Term
  | .var i => if i < k then [.var i] else if i = k then (List.range (d+k)).map Term.var else [.var (i-1)]
  | .lam b => (choices d (k+1) b).map Term.lam
  | .app f u => (choices d k f).flatMap (fun l => (choices d k u).map (Term.app l))

private theorem rebindListed (h : Rebind d k m n) : n ∈ choices d k m := by
  induction h with
  | nearer lt => simp [choices, lt]
  | chosen lt => simp [choices, lt]
  | farther gt => simp [choices, Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.ne_of_gt gt]
  | lam _ ih => exact List.mem_map.mpr ⟨_,ih,rfl⟩
  | app _ _ hf hu => exact List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨_,hu,rfl⟩⟩

private theorem listedRebind (h : n ∈ choices d k m) : Rebind d k m n := by
  induction m generalizing k n with
  | var i =>
    by_cases lt : i < k
    · have same : n = .var i := by simpa [choices, lt] using h
      subst n
      exact .nearer lt
    · by_cases eq : i = k
      · subst i
        have loc : n ∈ (List.range (d+k)).map Term.var := by simpa [choices] using h
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp loc
        exact .chosen (List.mem_range.mp hj)
      · have same : n = .var (i-1) := by simpa [choices, lt, eq] using h
        subst n
        exact .farther (by omega)
  | lam b ih =>
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp h
    exact .lam (ih mem)
  | app f u hf hu =>
    obtain ⟨l,hl,inMap⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inMap
    exact .app (hf hl) (hu hr)

private def edits (d : Nat) : Term → List Term
  | .var _ => []
  | .lam b => choices d 0 b ++ (edits (d+1) b).map Term.lam
  | .app f u => (edits d f).map (fun t => Term.app t u) ++ (edits d u).map (Term.app f)

private theorem removalListed (h : Removal d m n) : n ∈ edits d m := by
  induction h with
  | here h => exact List.mem_append_left _ (rebindListed h)
  | under _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
  | fn _ ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
  | arg _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

private theorem listedRemoval (h : n ∈ edits d m) : Removal d m n := by
  induction m generalizing n d with
  | var i => contradiction
  | lam b ih =>
    rcases List.mem_append.mp h with top | below
    · exact .here (listedRebind top)
    · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp below
      exact .under (ih mem)
  | app f u hf hu =>
    rcases List.mem_append.mp h with left | right
    · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp left
      exact .fn (hf mem)
    · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp right
      exact .arg (hu mem)

private theorem rebindSize (h : Rebind d k m n) : nodes m = nodes n := by
  induction h <;> simp_all [nodes]

theorem exactSize (h : Removal d m n) : nodes m = nodes n + 1 := by
  induction h with
  | here hb => simp [nodes, rebindSize hb]
  | under _ ih => simp [nodes, ih]
  | fn _ ih => simp [nodes, ih]; omega
  | arg _ ih => simp [nodes, ih]; omega

private theorem rebindScope (h : Rebind d k m n) (sc : InScope (d+k+1) m) : InScope (d+k) n := by
  induction h with
  | nearer h => change _ < _; omega
  | chosen h => exact h
  | farther h => change _ < _ at sc; change _ < _; omega
  | lam _ ih =>
    change InScope (d+_+1+1) _ at sc
    exact ih sc
  | app _ _ hf hu => exact ⟨hf sc.1,hu sc.2⟩

theorem preservesScope (h : Removal d m n) (sc : InScope d m) : InScope d n := by
  induction h with
  | here hb => exact rebindScope hb sc
  | under _ ih => exact ih sc
  | fn _ ih => exact ⟨ih sc.1,sc.2⟩
  | arg _ ih => exact ⟨sc.1,ih sc.2⟩

def variants : List Term := (edits 0 Q110Identity.witness).eraseDups

theorem exact : m ∈ variants ↔ Removal 0 Q110Identity.witness m :=
  ⟨fun h => listedRemoval (List.mem_eraseDups.mp h), fun h => List.mem_eraseDups.mpr (removalListed h)⟩

theorem count : variants.length = 30 := by decide +kernel
theorem distinct : variants.Nodup := by decide +kernel

end Problem5.Work.Q117Rebinding
