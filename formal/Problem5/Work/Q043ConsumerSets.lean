import Problem5.Work.Q042SingleConsumer

namespace Problem5.Work.Q043ConsumerSets

open Omega
open Q042SingleConsumer (spine spineSub)

/-- The labels have no required structure. Membership constrains the actual constructors. -/
inductive Colored {V : Type} (S : V → Prop) : List V → Term → V → Prop where
  | var : g[i]? = some a → Colored S g (.var i) a
  | lam : (S c → ¬ S a ∧ S b) → Colored S (a :: g) m b → Colored S g (.lam m) c
  | app : S c → Colored S g f c → Colored S g u a → Colored S g (.app f u) b

/-- The only types allowed in a System F derivation are proper variables, arrows,
    and universals over proper types. -/
inductive Proper : List Kind → Ty → Prop where
  | var : d[i]? = some .star → Proper d (.var i)
  | arr : Proper d a → Proper d b → Proper d (.arr a b)
  | all : Proper (.star :: d) t → Proper d (.all .star t)

theorem kindOf (p : Proper d t) : HasKind d t .star := by
  induction p with
  | var loc => exact .var loc
  | arr _ _ ha hb => exact .arr ha hb
  | all _ ih => exact .all ih

/-- The Curry System F rules, on the repository's own raw subjects and types. -/
inductive SystemF : List Kind → List Ty → Term → Ty → Prop where
  | var : e[i]? = some t → Proper d t → SystemF d e (.var i) t
  | lam : Proper d a → SystemF d (a :: e) m b → SystemF d e (.lam m) (.arr a b)
  | app : SystemF d e f (.arr a b) → SystemF d e u a → SystemF d e (.app f u) b
  | gen : SystemF (.star :: d) (e.map (Ty.rename Nat.succ)) m b →
      SystemF d e m (.all .star b)
  | inst : SystemF d e m (.all .star b) → Proper d a → SystemF d e m (instantiate b a)

theorem embed (h : SystemF d e m t) : HasType d e m t := by
  induction h with
  | var loc p => exact .var loc (kindOf p)
  | lam p _ ih => exact .lam (kindOf p) ih
  | app _ _ hf hu => exact .app hf hu
  | gen _ ih => exact .gen ih
  | inst _ p ih => exact .inst ih (kindOf p)

private theorem pureSpine (n : Nat) : Proper d (spine n) := by
  induction n generalizing d with
  | zero => exact .all (.var rfl)
  | succ n ih => exact .all (.arr (.var rfl) ih)

private theorem properRen (h : Proper d t) (lift : ∀ i, d[i]? = some .star → d'[r i]? = some .star) :
    Proper d' (t.rename r) := by
  induction h generalizing d' r with
  | var loc => exact .var (lift _ loc)
  | arr _ _ ha hb => exact .arr (ha lift) (hb lift)
  | all _ ih =>
    apply Proper.all
    apply ih
    intro i loc
    cases i with
    | zero => exact loc
    | succ i => exact lift _ loc

private theorem consume (hf : SystemF d e f (spine n)) (hu : SystemF d e u a) (arg : Proper d a) :
    SystemF d e (.app f u) (spine (n-1)) := by
  cases n with
  | zero => exact .app (.inst hf (.arr arg (pureSpine 0))) hu
  | succ n => simpa [instantiate,Ty.subst,spineSub] using (SystemF.inst hf arg).app hu

/-- Free declarations in S have bottom type; other declarations can have any proper System F type. -/
def Inputs {V : Type} (S : V → Prop) (d : List Kind) (g : List V) (e : List Ty) :=
  ∀ (i : Nat) a, g[i]? = some a → ∃ t, e[i]? = some t ∧ Proper d t ∧ (S a → t = spine 0)

private theorem extendInputs (h : Inputs S d g e) (p : Proper d t) (ok : S a → t = spine 0) :
    Inputs S d (a :: g) (t :: e) := by
  intro i b loc
  cases i with
  | zero => cases loc; exact ⟨_,rfl,p,ok⟩
  | succ i => exact h i b loc

private theorem liftInputs (h : Inputs S d g e) : Inputs S (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i b loc
  obtain ⟨t,found,p,ok⟩ := h i b loc
  refine ⟨_,by simp [found],properRen (r := Nat.succ) p (fun _ e => e),?_⟩
  intro yes; rw [ok yes]; rfl

/-- Synthesis in System F. Every selected output has a closed spine. -/
theorem synthesize (h : Colored S g m a) (ctx : Inputs S d g e) :
    ∃ t, Proper d t ∧ SystemF d e m t ∧ (S a → ∃ n, t = spine n) := by
  induction h generalizing d e with
  | var loc =>
    obtain ⟨t,found,p,ok⟩ := ctx _ _ loc
    exact ⟨t,p,.var found p,fun yes => ⟨0,ok yes⟩⟩
  | @lam c a b _ _ rule _ ih =>
    by_cases selected : S c
    · obtain ⟨outside, inside⟩ := rule selected
      have input := extendInputs (liftInputs ctx) (t := .var 0) (.var rfl) (fun bad => False.elim (outside bad))
      obtain ⟨_,_,body,sp⟩ := ih input
      obtain ⟨n,rfl⟩ := sp inside
      exact ⟨_,pureSpine (n+1),.gen (.lam (.var rfl) body),fun _ => ⟨_,rfl⟩⟩
    · obtain ⟨_,p,body,_⟩ := ih (extendInputs ctx (pureSpine 0) (fun _ => rfl))
      exact ⟨_,.arr (pureSpine 0) p,.lam (pureSpine 0) body,fun bad => False.elim (selected bad)⟩
  | app yes _ _ hf hu =>
    obtain ⟨_,_,fn,sp⟩ := hf ctx
    obtain ⟨n,rfl⟩ := sp yes
    obtain ⟨_,p,arg,_⟩ := hu ctx
    exact ⟨_,pureSpine _,consume fn arg p,fun _ => ⟨_,rfl⟩⟩

theorem systemFTyping (h : Colored S g m a) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => spine 0)) m t := by
  have ctx : Inputs S [] g (g.map (fun _ => spine 0)) := by
    intro i a loc
    exact ⟨_,by simp [loc],pureSpine 0,fun _ => rfl⟩
  obtain ⟨t,p,typed,_⟩ := synthesize h ctx
  exact ⟨t,p,typed⟩

theorem omegaTypable (h : Colored S g m a) : Omega.Typable m := by
  obtain ⟨t,_,typed⟩ := systemFTyping h
  exact ⟨[],_,t,by simp +contextual [kindOf (pureSpine (d := []) 0)],embed typed⟩

/-- An arrow graph with any vertex labels. A vertex can have both roles. -/
inductive Incidence {V : Type} (edges : V → Option (V × V)) (producer consumer : V → Prop) :
    List V → Term → V → Prop where
  | var : g[i]? = some v → Incidence edges producer consumer g (.var i) v
  | lam : producer v → edges v = some (a,b) → Incidence edges producer consumer (a :: g) m b →
      Incidence edges producer consumer g (.lam m) v
  | app : consumer v → edges v = some (a,b) → Incidence edges producer consumer g f v →
      Incidence edges producer consumer g u a → Incidence edges producer consumer g (.app f u) b

structure Admissible {V : Type} (edges : V → Option (V × V)) (producer consumer S : V → Prop) : Prop where
  consumers : ∀ v, consumer v → S v
  lambda : ∀ v a b, producer v → S v → edges v = some (a,b) → ¬ S a ∧ S b

theorem fromGraph (h : Incidence edges producer consumer g m a) (ok : Admissible edges producer consumer S) :
    Colored S g m a := by
  induction h with
  | var atI => exact .var atI
  | lam made edge _ ih => exact .lam (fun yes => ok.lambda _ _ _ made yes edge) ih
  | app used _ _ _ hf hu => exact .app (ok.consumers _ used) hf hu

theorem graphSystemF (h : Incidence edges producer consumer g m a) (ok : Admissible edges producer consumer S) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => spine 0)) m t :=
  systemFTyping (fromGraph h ok)

/-- The least closed set contains the consumers and follows output edges of selected producers. -/
inductive Required {V : Type} (edges : V → Option (V × V)) (producer consumer : V → Prop) : V → Prop where
  | used : consumer v → Required edges producer consumer v
  | body : Required edges producer consumer v → producer v → edges v = some (a,b) →
      Required edges producer consumer b

theorem requiredLeast (ok : Admissible edges producer consumer S) (h : Required edges producer consumer v) :
    S v := by
  induction h with
  | used hc => exact ok.consumers _ hc
  | body _ hp edge ih => exact (ok.lambda _ _ _ hp ih edge).2

/-- Existence of a colour set is equivalent to a conflict test on the least set.
    The theorem also applies to infinite label types; the finite graph algorithm is separate. -/
theorem admissibleIff {V : Type} (edges : V → Option (V × V)) (producer consumer : V → Prop) :
    (∃ S, Admissible edges producer consumer S) ↔
      ∀ v a b, producer v → Required edges producer consumer v → edges v = some (a,b) →
        ¬ Required edges producer consumer a := by
  constructor
  · rintro ⟨S,ok⟩ v a b prod atV edge atA
    exact (ok.lambda _ _ _ prod (requiredLeast ok atV) edge).1 (requiredLeast ok atA)
  · intro safe
    exact ⟨Required edges producer consumer, fun _ => Required.used,
      fun _ _ _ prod need edge => ⟨safe _ _ _ prod need edge, .body need prod edge⟩⟩

open Q038SourceSemantics

def SiteColors (S : Value → Prop) : (m : Term) → (Site m → Value) → Prop
  | .var _, _ => True
  | .lam b, v => (S (v .result) → ¬ S (v .binder) ∧ S (v (.body .result))) ∧
      SiteColors S b (fun q => v (.body q))
  | .app f u, v => S (v (.fn .result)) ∧ SiteColors S f (fun q => v (.fn q)) ∧
      SiteColors S u (fun q => v (.arg q))

theorem fromSites (laws : RawLaws g m v) (sites : SiteColors S m v) : Colored S g m (v .result) := by
  induction m generalizing g with
  | var => exact .var laws
  | lam b ih => exact .lam sites.1 (ih laws.2 sites.2)
  | app f u hf hu => exact .app sites.1 (hf laws.2.1 sites.2.1) (hu laws.2.2 sites.2.2)

/-- λf g b.((f g) (g b)) (λz.g z). The binder g occurs both as an argument and as an operator. -/
def twoConsumers : Term := .lam (.lam (.lam (.app
  (.app (.app (.var 2) (.var 1)) (.app (.var 1) (.var 0)))
  (.lam (.app (.var 2) (.var 0))))))

namespace Control
inductive Vertex where
  | f | g | b | inner | middle | root
  deriving DecidableEq

def edges : Vertex → Option (Vertex × Vertex)
  | .f => some (.g,.f)
  | .g => some (.b,.g)
  | .b => none
  | .inner => some (.b,.f)
  | .middle => some (.g,.inner)
  | .root => some (.f,.middle)

def selected : Vertex → Bool
  | .f | .g => true
  | _ => false

def made : Vertex → Bool
  | .g | .inner | .middle | .root => true
  | _ => false

theorem incidence : Incidence edges (fun v => made v) (fun v => selected v) [] twoConsumers .root := by
  refine .lam rfl rfl ?_
  refine .lam rfl rfl ?_
  refine .lam rfl rfl ?_
  refine .app (v := .f) rfl rfl ?_ ?_
  · refine .app (v := Vertex.f) rfl rfl ?_ ?_
    · exact .app (v := .f) rfl rfl (.var rfl) (.var rfl)
    · exact .app (v := .g) rfl rfl (.var rfl) (.var rfl)
  · exact .lam rfl rfl (.app (v := .g) rfl rfl (.var rfl) (.var rfl))

theorem admissible : Admissible edges (fun v => made v) (fun v => selected v) (fun v => selected v) := by
  refine ⟨fun _ h => h, ?_⟩
  intro v x y produced used edge
  cases v <;> try contradiction
  all_goals cases edge; decide

/-- The witness has two distinct output loops, and g is both produced and consumed. -/
theorem typed : ∃ t, Proper [] t ∧ SystemF [] [] twoConsumers t :=
  graphSystemF incidence admissible
end Control

/-- In (f x) (x u), the two sites of x force it to be both the consumer and the consumer's input. -/
theorem sharedArgumentConflict (h : Q042SingleConsumer.Uses F g (.app (.app f (.var j)) (.app (.var j) u)) a) :
    False := by
  cases h with
  | app _ lhs rhs =>
    cases lhs with
    | app outer _ operand =>
      cases rhs with
      | app _ fn _ =>
        cases operand with
        | var readArg =>
          cases fn with
          | var readFn =>
            have same := Option.some.inj (readArg.symm.trans readFn)
            exact noInputLoop (same ▸ outer)

theorem noSingleControl : ¬ Q042SingleConsumer.Uses F g twoConsumers a := by
  intro h
  cases h with | lam h => cases h with | lam h => cases h with
    | lam h => cases h with | app _ left _ => exact sharedArgumentConflict left

private abbrev item := Positive.Ty.var 0
private abbrev stream (t : Positive.Ty) := Positive.Ty.mu (.arr (t.rename Nat.succ) (.var 0))
private abbrev innerStream := stream item
private abbrev outerStream := stream innerStream

theorem positiveControl : Positive.HasType [] twoConsumers
    (.arr outerStream (.arr innerStream (.arr item outerStream))) := by
  have g : Positive.HasType [item,innerStream,outerStream] (.var 1) innerStream := .var rfl rfl
  have fg : Positive.HasType [item,innerStream,outerStream] (.app (.var 2) (.var 1)) outerStream :=
    .app (.unfold (b := .arr (innerStream.rename Nat.succ) (.var 0)) (.var rfl rfl)) g
  have gb : Positive.HasType [item,innerStream,outerStream] (.app (.var 1) (.var 0)) innerStream :=
    .app (.unfold g) (.var rfl rfl)
  have eta : Positive.HasType [item,innerStream,outerStream] (.lam (.app (.var 2) (.var 0))) innerStream :=
    .fold rfl (.lam rfl (.app (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)) (.var rfl rfl)))
  have both := Positive.HasType.app (Positive.HasType.unfold fg) gb
  exact .lam rfl (.lam rfl (.lam rfl (.app (.unfold both) eta)))

end Problem5.Work.Q043ConsumerSets
