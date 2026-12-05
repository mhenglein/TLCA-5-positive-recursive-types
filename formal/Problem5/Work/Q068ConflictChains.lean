import Problem5.Work.Q062LayeredTyping

namespace Problem5.Work.Q068ConflictChains

open Q038SourceSemantics Q043ConsumerSets Q062LowLabels Q062LayeredTyping

/-- Follow links between conflicts, counting each move from a head to its input. -/
inductive Chain {V : Type} (edges : V → Option (V × V)) (prod S : V → Prop) :
    Nat → V → V → Prop where
  | nil : Chain edges prod S 0 i i
  | cons : Depends edges prod S i j → Chain edges prod S n j k → Chain edges prod S (n+1) i k

private theorem outputsThen (p : Outputs edges i j) (w : Walk edges j bits k) :
    ∃ bs, Walk edges i bs k ∧ oddInputs bs = oddInputs bits := by
  induction p with
  | refl => exact ⟨_,w,rfl⟩
  | next hit _ ih =>
    obtain ⟨bs,tail,even⟩ := ih w
    exact ⟨true::bs,.output hit tail,even⟩

/-- Each dependency contributes one input edge. Every other edge it traverses is an output. -/
theorem chainParity (path : Chain edges prod S n i j) :
    ∃ bs, Walk edges i bs j ∧ oddInputs bs = decide (n % 2 = 1) := by
  induction path with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons i j n k dep _ ih =>
    obtain ⟨bs,w,eq⟩ := ih
    obtain ⟨a,b,hit,p⟩ := dep.2.2
    obtain ⟨cs,v,even⟩ := outputsThen p w
    refine ⟨false :: cs,.input hit v,?_⟩
    simp only [oddInputs,even,eq]
    by_cases parity : n % 2 = 1
    · have other : (n+1) % 2 ≠ 1 := by omega
      simp [parity,other]
    · have other : (n+1) % 2 = 1 := by omega
      simp [parity,other]

theorem everyConflictCycleEven (fits : Fits edges vals) (path : Chain edges prod S n i i) :
    n % 2 = 0 := by
  obtain ⟨bs,w,eq⟩ := chainParity path
  have even : n % 2 ≠ 1 := fun ho => noOddCycle fits w (by simpa [ho] using eq)
  omega

/-- Positivity transfers the parity bound to the literal subject. -/
theorem positiveCycleEven {V : Type} {edges : V → Option (V × V)} {prod S : V → Prop} {i : V}
    {repr : V → Site m} (supports : Supported m repr edges) (pos : Positive.HasType g m t)
    (path : Chain edges prod S n i i) : n % 2 = 0 := by
  obtain ⟨sites,_,laws⟩ := rawAssignment (sourceEquations pos (fun _ _ => False))
  exact everyConflictCycleEven (supports _ sites laws) path

private theorem neededIn (split : Split edges prod use S L) (selected : Required edges prod use i) :
    S i := by
  induction selected with
  | used h => exact split.called h
  | body _ made hit ih => exact split.body made ih hit

private theorem stayLow (split : Split edges prod use S L) (p : Outputs edges i j) (low : L i) : L j := by
  induction p with
  | refl => exact low
  | next hit _ ih => exact ih (split.output low hit)

/-- Even a larger selected set cannot remove a link between conflicts of the least set. -/
theorem splitExcludesLinks (split : Split edges prod use S L) :
    ¬ Depends edges prod (Required edges prod use) i j := by
  rintro ⟨⟨pm,sm,a,b,hit,sa⟩,⟨pn,sn,c,k,edge,sc⟩,x,y,same,path⟩
  rw [hit] at same
  cases same
  have low := (split.input pm (neededIn split sm) hit (neededIn split sa)).2
  have high := (split.input pn (neededIn split sn) edge (neededIn split sc)).1
  exact high (stayLow split path low)

end Problem5.Work.Q068ConflictChains
