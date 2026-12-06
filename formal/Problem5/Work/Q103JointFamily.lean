import Problem5.Work.Q102PureIteratorFamily

namespace Problem5.Work.Q103JointFamily

open Omega Q006Confluence
open Q020Spine (BetaNormal arrowSpine leadingLambdas)

/-- A neutral constructor whose leftmost variable is in the specified set. -/
inductive Head (fixed : Nat → Prop) : Ty → Prop where
  | var : fixed i → Head fixed (.var i)
  | app : Head fixed f → Head fixed (.app f u)

private theorem Head.par (h : Head fixed t) (red : Par t v) : Head fixed v := by
  induction h generalizing v with
  | var ok => cases red; exact .var ok
  | app h ih =>
    cases red with
    | app rf _ => exact .app (ih rf)
    | beta => cases h

private theorem Head.star (h : Head fixed t) (red : Star t v) : Head fixed v := by
  induction red with
  | refl => exact h
  | tail _ step ih => exact ih.par step

private theorem Head.noArr (h : Head fixed t) (eq : Conv t (.arr a b)) : False := by
  obtain ⟨u,l,r⟩ := convJoin eq
  obtain ⟨_,_,rfl,_,_⟩ := starArrInv r
  cases h.star l

private theorem Head.noAll (h : Head fixed t) (eq : Conv t (.all k b)) : False := by
  obtain ⟨u,l,r⟩ := convJoin eq
  obtain ⟨_,rfl,_⟩ := starAllInv r
  cases h.star l

def extend (bound : Bool) (fixed : Nat → Prop) : Nat → Prop
  | 0 => bound = true
  | i+1 => fixed i

/-- Count right-hand arrows ending at a protected variable. Universals
    protect their bound variable precisely when `bound` is true. -/
inductive Spine (bound : Bool) : (Nat → Prop) → Ty → Nat → Prop where
  | head : Head fixed t → Spine bound fixed t 0
  | arr : Spine bound fixed b n → Spine bound fixed (.arr a b) (n+1)
  | all : Spine bound (extend bound fixed) b n → Spine bound fixed (.all k b) n
  | conv : Spine bound fixed t n → Conv t u → Spine bound fixed u n

private theorem Head.sub (h : Head fixed t)
    (keep : ∀ i, fixed i → Head fixed' (s i)) : Head fixed' (t.subst s) := by
  induction h with
  | var ok => exact keep _ ok
  | app _ ih => exact .app ih

private theorem Head.ren (h : Head fixed t)
    (keep : ∀ i, fixed i → fixed' (r i)) : Head fixed' (t.rename r) := by
  simpa only [Q023Normalization.substVarRename] using h.sub (s := fun i => .var (r i))
    (fun i ok => Head.var (keep i ok))

theorem Spine.sub (h : Spine bound fixed t n)
    (keep : ∀ i, fixed i → Head fixed' (s i)) : Spine bound fixed' (t.subst s) n := by
  induction h generalizing fixed' s with
  | head h => exact .head (h.sub keep)
  | arr _ ih => exact .arr (ih keep)
  | all _ ih =>
    apply Spine.all
    apply ih
    intro i ok
    cases i with
    | zero => exact .var ok
    | succ i => exact (keep i ok).ren (r := Nat.succ) (fun _ hi => hi)
  | conv _ cv ih => exact .conv (ih keep) (Q001Basis.convSub cv s)

theorem Spine.lift (h : Spine bound fixed t n) :
    Spine bound (extend bound fixed) (t.rename Nat.succ) n := by
  simpa only [Q023Normalization.substVarRename] using
    h.sub (s := fun i => .var (Nat.succ i)) (fun i ok => Head.var (show extend bound fixed (i+1) from ok))

private theorem Spine.arrow (h : Spine bound fixed t n) (eq : Conv t (.arr a b)) :
    ∃ r, n = r+1 ∧ Spine bound fixed b r := by
  induction h with
  | head h => exact (h.noArr eq).elim
  | arr h _ => exact ⟨_,rfl,.conv h (arrInjective eq).2⟩
  | all => exact (allNotArr eq).elim
  | conv _ prev ih => exact ih (prev.trans eq)

private theorem Spine.body (h : Spine bound fixed t n) (eq : Conv t (.all k b)) :
    Spine bound (extend bound fixed) b n := by
  induction h with
  | head h => exact (h.noAll eq).elim
  | arr => exact (arrNotAll eq).elim
  | all h _ => exact .conv h (allBinderKind eq).2
  | conv _ prev ih => exact ih (prev.trans eq)

theorem Spine.inst (h : Spine false fixed (.all k t) n) (a : Ty) :
    Spine false fixed (instantiate t a) n := by
  apply (h.body Conv.refl).sub
  intro i ok
  cases i with
  | zero => contradiction
  | succ i => exact .var ok

/-- An application spine beginning with one particular term variable. -/
inductive Calls (i : Nat) : Nat → Term → Prop where
  | start : Calls i 0 (.var i)
  | arg : Calls i n t → Calls i (n+1) (.app t u)

/-- Instantiating a term variable may remove universal quantifiers. Every
    ordinary argument consumes an arrow when its eventual result head is rigid. -/
theorem callBound (typed : HasType d g m t) (calls : Calls i l m)
    (loc : g[i]? = some u) (count : Spine false fixed u budget) :
    ∃ r, l+r = budget ∧ Spine false fixed t r := by
  induction typed generalizing i l u fixed budget with
  | var found _ =>
    cases calls
    have e := Option.some.inj (found.symm.trans loc)
    subst u
    exact ⟨_,Nat.zero_add _,count⟩
  | lam => cases calls
  | app _ _ ih _ =>
    cases calls with
    | arg prev =>
      obtain ⟨_,len,left⟩ := ih prev loc count
      obtain ⟨r,eq,right⟩ := left.arrow Conv.refl
      exact ⟨r,by omega,right⟩
  | @gen k d m b g _ ih =>
    have entry : (List.map (Ty.rename Nat.succ) g)[i]? = some (u.rename Nat.succ) := by
      simp [loc]
    obtain ⟨r,len,body⟩ := ih calls entry count.lift
    exact ⟨r,len,.all body⟩
  | inst _ _ ih =>
    obtain ⟨r,len,p⟩ := ih calls loc count
    exact ⟨r,len,p.inst _⟩
  | conv _ eq _ ih =>
    obtain ⟨r,len,p⟩ := ih calls loc count
    exact ⟨r,len,.conv p eq⟩

private theorem Head.normalArrowSpine (h : Head fixed t) (cv : Conv t v) : arrowSpine v = 0 := by
  cases v with
  | all => exact (h.noAll cv).elim
  | arr => exact (h.noArr cv).elim
  | var | app | abs => rfl

theorem Spine.normalCount (h : Spine bound fixed t n) (norm : BetaNormal v) (cv : Conv t v) :
    arrowSpine v = n := by
  induction h generalizing v with
  | head h => exact h.normalArrowSpine cv
  | arr h ih =>
    obtain ⟨a,b,rfl,_,e⟩ := Q020Spine.normalArrView norm cv.sym
    cases norm with
    | arr _ nb => exact congrArg (· + 1) (ih nb e)
  | all h ih =>
    obtain ⟨b,rfl,e⟩ := Q020Spine.normalAllView norm cv.sym
    cases norm with
    | all nb => exact ih (v := b) nb e
  | conv _ prev ih => exact ih norm (prev.trans cv)

/-- The other interpretation of protection bounds leading term lambdas,
    including after arbitrary substitution for unprotected constructor variables. -/
theorem lambdaBound (count : Spine true fixed t n) (typed : HasType d g m t) :
    leadingLambdas m ≤ n := by
  obtain ⟨v,norm,eq⟩ := Q023Normalization.normalizeKind (Q012.resultKind typed)
  rw [← count.normalCount norm eq]
  exact Q020Spine.leadingLambdaBound typed norm eq

private theorem coloredFunction (hn : BetaNormal f) (hk : HasKind d f (.arr k j))
    (no : ∀ l b, f ≠ .abs l b) (cover : ∀ i l, d[i]? = some l → left i ∨ right i) :
    Head left f ∨ Head right f := by
  induction hn generalizing d k j with
  | var =>
    cases hk with
    | var loc =>
      rcases cover _ _ loc with ok | ok
      · exact .inl (.var ok)
      · exact .inr (.var ok)
  | arr | all => cases hk
  | abs => exact (no _ _ rfl).elim
  | app hf _ nof ih _ =>
    cases hk with
    | app kf _ =>
      rcases ih kf nof cover with l | r
      · exact .inl (.app l)
      · exact .inr (.app r)

private theorem classify (norm : BetaNormal t) (proper : HasKind d t .star)
    (cover : ∀ i k, d[i]? = some k → left i ∨ right i) :
    Spine false left t (arrowSpine t) ∨ Spine true right t (arrowSpine t) := by
  induction norm generalizing d left right with
  | var =>
    cases proper with
    | var loc =>
      rcases cover _ _ loc with l | r
      · exact .inl (.head (.var l))
      · exact .inr (.head (.var r))
  | abs => cases proper
  | app nf _ no _ _ =>
    cases proper with
    | app kf _ =>
      rcases coloredFunction nf kf no cover with l | r
      · exact .inl (.head (.app l))
      · exact .inr (.head (.app r))
  | arr _ _ _ ih =>
    cases proper with
    | arr _ kb =>
      rcases ih kb cover with l | r
      · exact .inl (.arr l)
      · exact .inr (.arr r)
  | all _ ih =>
    cases proper with
    | all kb =>
      have both := ih (left := extend false left) (right := extend true right) kb (by
        intro i k loc
        cases i with
        | zero => exact .inr rfl
        | succ i => exact cover i k loc)
      rcases both with l | r
      · exact .inl (.all l)
      · exact .inr (.all r)

/-- Partition the possible terminal heads by any covering pair of groups
    of ambient variables. A head bound inside the type falls in the second group. -/
theorem partition (proper : HasKind d t .star)
    (cover : ∀ i k, d[i]? = some k → left i ∨ right i) :
    ∃ n, Spine false left t n ∨ Spine true right t n := by
  obtain ⟨v,norm,eq⟩ := Q023Normalization.normalizeKind proper
  have kn := Q025UniversalDomains.normalKind proper norm eq
  exact ⟨_,(classify norm kn cover).imp (fun h => h.conv eq.sym) (fun h => h.conv eq.sym)⟩

/-- With one free constructor variable, a proper type has one finite
    bound on either its variable applications or its leading lambdas
    after every substitution. -/
theorem freshDichotomy (proper : HasKind [k] t .star) :
    ∃ n, Spine false (fun i => i = 0) t n ∨ Spine true (fun _ => False) t n := by
  obtain ⟨v,norm,eq⟩ := Q023Normalization.normalizeKind proper
  have kn := Q025UniversalDomains.normalKind proper norm eq
  have both := classify (left := fun i => i = 0) (right := fun _ => False) norm kn (by
    intro i j loc
    cases i with
    | zero => exact .inl rfl
    | succ i => simp at loc)
  exact ⟨_, both.imp (fun l => .conv l eq.sym) (fun r => .conv r eq.sym)⟩

/-- In any finite kind context a proper declaration either bounds how many
    term arguments its generic variable accepts, or bounds the number of
    leading lambdas at every substitution instance. -/
theorem declarationDichotomy (proper : HasKind d t .star) :
    ∃ n, (∀ {g i l m z}, g[i]? = some t → Calls i l m → HasType d g m z → l ≤ n) ∨
      (∀ (s : Nat → Ty) {e g m}, HasType e g m (t.subst s) → leadingLambdas m ≤ n) := by
  obtain ⟨v,norm,eq⟩ := Q023Normalization.normalizeKind proper
  have kn := Q025UniversalDomains.normalKind proper norm eq
  have parts := classify (left := fun _ => True) (right := fun _ => False) norm kn
    (fun _ _ _ => .inl trivial)
  refine ⟨arrowSpine v,?_⟩
  rcases parts with l | r
  · left
    intro g i j m z loc apps typed
    obtain ⟨_,sum,_⟩ := callBound typed apps loc (l.conv eq.sym)
    omega
  · right
    intro s e g m typed
    have kept := (r.conv eq.sym).sub (s := s) (fixed' := fun _ => False)
      (fun _ impossible => impossible.elim)
    exact lambdaBound kept typed

/-- A declaration that permits arbitrarily long applications of its generic
    variable has a uniform bound on leading lambdas across all its instances. -/
def ArbitraryCalls (d : List Kind) (t : Ty) : Prop :=
  ∀ n, ∃ g i m z, g[i]? = some t ∧ Calls i n m ∧ HasType d g m z

structure Declaration where
  kinds : List Kind
  type : Ty
  proper : HasKind kinds type .star

/-- A finite list of declarations, each usable at unbounded application depth
    in its own generic context, still gives one bound for all its instances. -/
theorem finiteLambdaBound (ds : List Declaration)
    (peels : ∀ a ∈ ds, ArbitraryCalls a.kinds a.type) :
    ∃ n, ∀ a ∈ ds, ∀ (s : Nat → Ty) {e g m}, HasType e g m (a.type.subst s) → leadingLambdas m ≤ n := by
  induction ds with
  | nil => exact ⟨0,by simp⟩
  | cons a ds ih =>
    obtain ⟨tail,rest⟩ := ih (fun b mem => peels b (.tail _ mem))
    obtain ⟨n,bound⟩ := declarationDichotomy a.proper
    rcases bound with calls | head
    · obtain ⟨_,_,_,_,loc,args,typed⟩ := peels a (.head _) (n+1)
      have impossible := calls loc args typed
      omega
    · refine ⟨max n tail,?_⟩
      intro b mem s e g m typed
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.le_trans (head s typed) (Nat.le_max_left _ _)
      · exact Nat.le_trans (rest b mem s typed) (Nat.le_max_right _ _)

end Problem5.Work.Q103JointFamily
