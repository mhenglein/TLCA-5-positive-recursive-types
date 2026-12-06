import Problem5.Work.Q105GraphFamilies

namespace Problem5.Work.Q105FiniteWalks

open Q105GraphFamilies

/-- The first and last vertices agree on each of the two strict-sign walks. -/
def OppositeCycles (edge : V → Op → V → Prop) : Prop :=
  ∃ i j p r n, Walk edge i i p ∧ 0 < p ∧ Walk edge i j r ∧ Walk edge j j n ∧ n < 0

private theorem append (u : Walk edge i j m) (v : Walk edge j k n) :
    Walk edge i k (m+n) := by
  induction u with
  | nil => simpa using v
  | cons e _ ih => simpa only [Int.add_assoc] using Walk.cons e (ih v)

private def flip : Op → Op | .push => .peel | .peel => .push
private theorem flipTwice (op : Op) : flip (flip op) = op := by cases op <;> rfl
private theorem flipWeight (op : Op) : (flip op).weight = -op.weight := by cases op <;> rfl
private def reverse (edge : V → Op → V → Prop) (i : V) (op : Op) (j : V) := edge j (flip op) i

private theorem reverseWalk (w : Walk edge i j n) : Walk (reverse edge) j i (-n) := by
  induction w with
  | nil => simpa using Walk.nil (edge := reverse edge) _
  | @cons i op j k n step _ ih =>
    have e : reverse edge j (flip op) i := by simpa only [reverse,flipTwice] using step
    have back := append ih (Walk.cons e (Walk.nil i))
    simpa [flipWeight,Int.neg_add,Int.add_comm] using back

private theorem forwardWalk (w : Walk (reverse edge) i j n) : Walk edge j i (-n) := by
  have back := reverseWalk w
  have invol : reverse (reverse edge) = edge := by
    funext i op j
    simp [reverse,flipTwice]
  rwa [invol] at back

private inductive Trace {V : Type} (edge : V → Op → V → Prop) :
    V → List V → V → Int → Prop where
  | nil (i) : Trace edge i [] i 0
  | cons : edge i op j → Trace edge j xs k n → Trace edge i (i :: xs) k (op.weight+n)

private theorem walkOf (h : Trace edge i xs j n) : Walk edge i j n := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

private theorem cut (w : Trace edge i xs j n) (atV : v ∈ xs) :
    ∃ pre post a b, xs = pre ++ post ∧ n = a+b ∧
      Trace edge i pre v a ∧ Trace edge v post j b := by
  induction w with
  | nil => simp at atV
  | @cons i op j k n xs e tail ih =>
    rcases List.mem_cons.mp atV with rfl | inner
    · exact ⟨[],_,0,_,rfl,by omega,.nil _,.cons e tail⟩
    · obtain ⟨pre,post,a,b,eq,num,front,back⟩ := ih inner
      exact ⟨i :: pre,post,op.weight+a,b,by simp [eq],by omega,.cons e front,back⟩

private def NoLossCycle (edge : V → Op → V → Prop) (i : V) : Prop :=
  ∀ j n c, Walk edge i j n → Walk edge j j c → 0 ≤ c

private theorem prune (w : Walk edge i k n) (ok : NoLossCycle edge i) :
    ∃ xs m, Trace edge i xs k m ∧ xs.Nodup ∧ m ≤ n := by
  induction w with
  | nil => exact ⟨[],0,.nil _,by simp,by omega⟩
  | @cons i op j k n step _ ih =>
    have next : NoLossCycle edge j := fun v _ c path cycle =>
      ok v _ c (.cons step path) cycle
    obtain ⟨xs,m,tail,unique,le⟩ := ih next
    by_cases back : i ∈ xs
    · obtain ⟨pre,post,a,b,split,sum,front,endpath⟩ := cut tail back
      have cycle := ok i _ _ (.nil i) (.cons step (walkOf front))
      have un := List.nodup_append.mp (split ▸ unique)
      exact ⟨post,b,endpath,un.2.1,by omega⟩
    · exact ⟨i :: xs,op.weight+m,.cons step tail,List.nodup_cons.mpr ⟨back,unique⟩,by omega⟩

private theorem lengthBound (w : Trace edge i xs j n) : -n ≤ (xs.length : Int) := by
  induction w with
  | nil => simp
  | @cons i op _ _ _ _ _ _ ih =>
    cases op <;> simp only [Op.weight,List.length_cons,Int.natCast_add,Int.natCast_one] <;> omega

private theorem lossBound {edge : V → Op → V → Prop} (vertices : List V) (covers : ∀ i, i ∈ vertices)
    (ok : NoLossCycle edge i) : Future edge i vertices.length := by
  intro j n w
  obtain ⟨xs,m,trace,unique,le⟩ := prune w ok
  have len := unique.length_le_of_subset (l₂ := vertices) (fun j _ => covers j)
  have weight := lengthBound trace
  omega

/-- On a finite vertex set, absence of a forward path between oppositely
    signed cycles gives the required walk bound at each vertex. -/
theorem boundsOfNoCycles (edge : V → Op → V → Prop) (vertices : List V)
    (covers : ∀ i, i ∈ vertices) (no : ¬ OppositeCycles edge) :
    ∀ i, (∃ h, Future edge i h) ∨ ∃ h, Past edge i h := by
  intro i
  by_cases ok : NoLossCycle edge i
  · exact .inl ⟨_,lossBound vertices covers ok⟩
  · have neg : ∃ j n c, Walk edge i j n ∧ Walk edge j j c ∧ c < 0 := by
      apply Classical.byContradiction
      intro none
      apply ok
      intro j n c toJ cycle
      exact Int.le_of_not_gt (fun lt => none ⟨j,n,c,toJ,cycle,lt⟩)
    obtain ⟨j,n,c,toJ,negLoop,lt⟩ := neg
    have safeRev : NoLossCycle (reverse edge) i := by
      intro a d z path loop
      apply Int.le_of_not_gt
      intro bad
      exact no ⟨a,j,-z,-d+n,c,forwardWalk loop,by omega,
        append (forwardWalk path) toJ,negLoop,lt⟩
    have bound := lossBound vertices covers safeRev
    refine .inr ⟨vertices.length,?_⟩
    intro a total path
    simpa using bound a _ (reverseWalk path)

private theorem repeatGain (cycle : Walk edge i i n) (up : 0 < n) (goal : Nat) :
    ∃ m, Walk edge i i m ∧ (goal : Int) ≤ m := by
  induction goal with
  | zero => exact ⟨0,.nil _,by simp⟩
  | succ b ih =>
    obtain ⟨m,path,lo⟩ := ih
    exact ⟨m+n,append path cycle,by omega⟩

/-- Opposite signed cycles in this order independently rule out all walk bounds. -/
theorem noCyclesOfBounds (bounds : ∀ i, (∃ h, Future edge i h) ∨ ∃ h, Past edge i h) :
    ¬ OppositeCycles edge := by
  rintro ⟨i,j,p,r,n,positive,gt,path,negative,lt⟩
  rcases bounds j with ⟨h,hf⟩ | ⟨h,hp⟩
  · obtain ⟨m,walk,lo⟩ := repeatGain (reverseWalk negative) (by omega) (h+1)
    have impossible := hf j _ (forwardWalk walk)
    omega
  · obtain ⟨m,walk,lo⟩ := repeatGain positive gt ((h : Int)-r+1).toNat
    have impossible := hp i _ (append walk path)
    omega

theorem finiteCriterion (edge : V → Op → V → Prop) (vertices : List V) (covers : ∀ i, i ∈ vertices) :
    (∀ i, (∃ h, Future edge i h) ∨ ∃ h, Past edge i h) ↔ ¬ OppositeCycles edge :=
  ⟨noCyclesOfBounds,boundsOfNoCycles edge vertices covers⟩

theorem finiteRealizable (edge : V → Op → V → Prop) (vertices : List V) (covers : ∀ i, i ∈ vertices)
    (no : ¬ OppositeCycles edge) : Realizable edge :=
  realizableOfBounds edge (boundsOfNoCycles edge vertices covers no)

/-- The directed control with two distinct loops and any connecting walk. -/
theorem orderedLoops (push : edge i .push i) (path : Walk edge i j r) (peel : edge j .peel j) :
    OppositeCycles edge :=
  ⟨i,j,1,r,-1,Walk.cons push (Walk.nil i),by decide,path,
    by simpa [Op.weight] using Walk.cons peel (Walk.nil j),by decide⟩

end Problem5.Work.Q105FiniteWalks
