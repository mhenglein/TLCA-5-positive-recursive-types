import Problem5.Work.Q017IdentityTypes
import Problem5.Work.Q019FixedType
import Problem5.Work.Q028PrefixObstruction

namespace Problem5.Work.Q027NormalTest

open Omega Q001Basis Q006Confluence
abbrev P := Q017IdentityTypes.P

/-- Marker indices refer to the current term context. They may coincide. -/
def encode (l a : Nat) : Term → Term
  | .var i => .var i
  | .lam b => .app (.var l) (.lam (encode (l+1) (a+1) b))
  | .app f u => .app (.app (.var a) (encode l a f)) (encode l a u)

/-- Erase a direct, saturated call to either designated marker. -/
def strip (l a : Nat) : Term → Term
  | .var i => .var i
  | .lam b => .lam (strip (l+1) (a+1) b)
  | .app f u =>
    match f with
    | .var i => if i = l ∨ i = a then strip l a u else .app (.var i) (strip l a u)
    | _ => .app (strip l a f) (strip l a u)

theorem stripEncode (m : Term) (l a : Nat) : strip l a (encode l a m) = m := by
  induction m generalizing l a <;> simp_all [encode, strip]

private theorem mapped {g : List Ty} {i : Nat} (atI : g[i]? = some P) :
    (g.map (Ty.rename Nat.succ))[i]? = some P := by
  simp [atI, P, Q017IdentityTypes.P, Ty.rename, upRen]

theorem encodeTyped (h : HasType d g m t) (hl : g[l]? = some P) (ha : g[a]? = some P) :
    HasType d g (encode l a m) t := by
  induction h generalizing l a with
  | var entry k => exact .var entry k
  | lam k h ih =>
    exact (Q017IdentityTypes.saturatedMarker hl).mpr (.lam k (ih hl ha))
  | app hf hu ihf ihu =>
    exact .app ((Q017IdentityTypes.saturatedMarker ha).mpr (ihf hl ha)) (ihu hl ha)
  | gen _ ih => exact .gen (ih (mapped hl) (mapped ha))
  | inst _ k ih => exact .inst (ih hl ha) k
  | conv _ eq k ih => exact .conv (ih hl ha) eq k

theorem stripTyped (h : HasType d g m t) (hl : g[l]? = some P) (ha : g[a]? = some P) :
    HasType d g (strip l a m) t := by
  induction h generalizing l a with
  | var entry k => exact .var entry k
  | lam k _ ih => exact .lam k (ih hl ha)
  | @app d g fn dom cod arg hf hu ihf ihu =>
    cases fn with
    | var i =>
      by_cases mark : i = l ∨ i = a
      · have entry : g[i]? = some P := mark.elim (fun e => e ▸ hl) (fun e => e ▸ ha)
        cases Q012.resultKind hf with
        | arr kd kc =>
          simpa only [strip, if_pos mark] using
            HasType.conv (ihu hl ha) ((Q017IdentityTypes.markerArrow entry kd kc).mp hf) kc
      · simpa only [strip, if_neg mark] using HasType.app hf (ihu hl ha)
    | app | lam => exact .app (ihf hl ha) (ihu hl ha)
  | gen _ ih => exact .gen (ih (mapped hl) (mapped ha))
  | inst _ k ih => exact .inst (ih hl ha) k
  | conv _ eq k ih => exact .conv (ih hl ha) eq k

theorem encodingIff (hl : g[l]? = some P) (ha : g[a]? = some P) :
    HasType d g (encode l a m) t ↔ HasType d g m t := by
  refine ⟨fun h => ?_, fun h => encodeTyped h hl ha⟩
  simpa only [stripEncode] using stripTyped h hl ha

/-- Constructor-convertible context entries allow the identical term derivation. -/
private theorem changeContext {g' : List Ty} (h : HasType d g m t)
    (keep : ∀ (i : Nat) b, g[i]? = some b → ∃ c, g'[i]? = some c ∧ HasKind d c .star ∧ Conv c b) :
    HasType d g' m t := by
  induction h generalizing g' with
  | var entry kb =>
    obtain ⟨_, entry', kc, eq⟩ := keep _ _ entry
    exact .conv (.var entry' kc) eq kb
  | lam kb _ ih =>
    apply HasType.lam kb
    apply ih
    intro i b entry
    cases i with
    | zero => exact ⟨_, rfl, kb, (Option.some.inj entry) ▸ Conv.refl⟩
    | succ i => exact keep i _ entry
  | app _ _ f u => exact .app (f keep) (u keep)
  | gen _ ih =>
    apply HasType.gen
    apply ih
    intro i b entry
    simp only [List.getElem?_map, Option.map_eq_some_iff] at entry
    obtain ⟨v, atI, rfl⟩ := entry
    obtain ⟨c, atC, kc, eq⟩ := keep _ _ atI
    exact ⟨_, by simp [atC], kindRen kc (fun _ _ e => e), Q023Normalization.convRename eq _⟩
  | inst _ k ih => exact .inst (ih keep) k
  | conv _ eq k ih => exact .conv (ih keep) eq k

/-- Exact arrow elimination for a syntactic lambda in a well-kinded context. -/
theorem lambdaBody (h : HasType d g (.lam m) (.arr a b)) (wf : Q015Reduction.Good d g) :
    HasType d (a :: g) m b := by
  obtain ⟨v, eq, view⟩ := Q015Reduction.lambdaView h
  cases view with
  | all => exact False.elim (arrNotAll eq)
  | arrow k body =>
    obtain ⟨dom, cod⟩ := arrInjective eq
    cases Q012.resultKind h with
    | arr ka kb =>
      apply HasType.conv _ (.sym cod) kb
      apply changeContext body
      intro i t entry
      cases i with
      | zero => exact ⟨_, rfl, ka, (Option.some.inj entry) ▸ dom⟩
      | succ i => exact ⟨_, entry, wf i t entry, .refl⟩

def ignoreArg := Term.lam Term.identity
def one (m : Term) := Term.lam (encode 0 0 (.app ignoreArg m))
def two (m : Term) := Term.lam (.lam (encode 1 0 (.app ignoreArg m)))

private theorem pKind : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
private theorem idType : HasType d g Term.identity P := .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem closeKinds (h : HasType d [] m a) : ∃ b, HasType [] [] m b := by
  induction d generalizing a with
  | nil => exact ⟨_,h⟩
  | cons k d ih => exact ih (.gen h)

private theorem drop (sc : InScope 0 m) (h : Typable m) (g : List Ty) :
    HasType [] g (.app ignoreArg m) P := by
  obtain ⟨_, _, _, _, hm⟩ := h
  obtain ⟨_, h0⟩ := closeKinds (restrictTerm (g' := []) hm sc (by omega))
  exact .app (.lam (Q012.resultKind h0) idType) (restrictTerm h0 sc (by omega))

private theorem recover (sc : InScope 0 m) (h : HasType [] g (.app ignoreArg m) P) :
    Typable m := by
  have closed : InScope 0 ignoreArg := by change 0 < 2; decide
  have raw : HasType [] [] (.app ignoreArg m) P :=
    restrictTerm h (show InScope 0 (.app ignoreArg m) from ⟨closed,sc⟩) (by omega)
  obtain ⟨_,_,_,arg⟩ := (closedInterface closed sc).mp ⟨[],[],_,by simp,raw⟩
  exact ⟨[],[],_,by simp,arg⟩

theorem oneIff (sc : InScope 0 m) : HasType [] [] (one m) (.arr P P) ↔ Typable m := by
  constructor
  · intro h
    apply recover sc ((encodingIff (l := 0) (a := 0) (g := [P]) rfl rfl).mp ?_)
    exact lambdaBody h (by simp [Q015Reduction.Good])
  · intro h
    exact .lam pKind (encodeTyped (drop sc h [P]) rfl rfl)

theorem twoIff (sc : InScope 0 m) : HasType [] [] (two m) (.arr P (.arr P P)) ↔ Typable m := by
  constructor
  · intro h
    have inner := lambdaBody h (by simp [Q015Reduction.Good])
    apply recover sc ((encodingIff (l := 1) (a := 0) (g := [P,P]) rfl rfl).mp ?_)
    apply lambdaBody inner
    intro i t entry
    have e : t = P := List.mem_singleton.mp (List.mem_of_getElem? entry)
    exact e ▸ pKind
  · intro h
    exact .lam pKind (.lam pKind (encodeTyped (drop sc h [P,P]) rfl rfl))

/-- Term normality uses the same full beta relation as the subject-reduction theorem. -/
def Normal (m : Term) : Prop := ∀ v, ¬ Q013.Beta m v

private theorem normalVar : Normal (.var i) := by intro _ step; cases step
private theorem normalLam (h : Normal b) : Normal (.lam b) := by
  intro _ step; cases step with | lam red => exact h _ red
private theorem normalApp (hf : Normal f) (neutral : ∀ b, f ≠ .lam b) (hu : Normal u) :
    Normal (.app f u) := by
  intro _ step
  cases step with
  | root => exact neutral _ rfl
  | left h => exact hf _ h
  | right h => exact hu _ h

theorem encodeNormal (m : Term) (l a : Nat) : Normal (encode l a m) := by
  induction m generalizing l a with
  | var => exact normalVar
  | lam b ih => exact normalApp normalVar (by simp) (normalLam (ih _ _))
  | app f u hf hu =>
    exact normalApp (normalApp normalVar (by simp) (hf _ _)) (by simp) (hu _ _)

theorem testsNormal (m : Term) : Normal (one m) ∧ Normal (two m) :=
  ⟨normalLam (encodeNormal _ _ _), normalLam (normalLam (encodeNormal _ _ _))⟩

abbrev atom := Positive.Ty.var 0
abbrev abstraction := Positive.Ty.arr (.arr atom atom) atom
abbrev application := Positive.Ty.arr atom (.arr atom atom)
abbrev simpleType := Positive.Ty.arr abstraction (.arr application atom)

private theorem codeOrdinary (m : Term) (sc : InScope n m) :
    Q016Identity.Ordinary (List.replicate n atom ++ [application,abstraction])
      (encode (n+1) n m) atom := by
  induction m generalizing n with
  | var i =>
    apply Q016Identity.Ordinary.var _ rfl
    simp [List.getElem?_append, (show i < n from sc)]
  | lam b ih =>
    apply Q016Identity.Ordinary.app (.var (a := abstraction) ?_ rfl)
    · apply Q016Identity.Ordinary.lam rfl
      exact ih sc
    · simp
  | app fn arg hf hu =>
    apply Q016Identity.Ordinary.app (.app (.var ?_ rfl) (hf sc.1)) (hu sc.2)
    simp

/-- The ordinary type is identical for all closed inputs, including untypable ones. -/
theorem twoOrdinary (sc : InScope 0 m) : Q016Identity.Ordinary [] (two m) simpleType :=
  .lam rfl (.lam rfl (codeOrdinary _ (show InScope 0 (.app ignoreArg m) from ⟨by change 0 < 2; decide,sc⟩)))

private theorem codeScope (m : Term) (sc : InScope n m) (size : n ≤ k) (hl : l < k) (ha : a < k) :
    InScope k (encode l a m) := by
  induction m generalizing n k l a with
  | var => exact Nat.lt_of_lt_of_le sc size
  | lam b ih => exact ⟨hl, ih sc (Nat.succ_le_succ size) (Nat.succ_lt_succ hl) (Nat.succ_lt_succ ha)⟩
  | app f u hf hu => exact ⟨⟨ha, hf sc.1 size hl ha⟩, hu sc.2 size hl ha⟩

theorem testsClosed (sc : InScope 0 m) : InScope 0 (one m) ∧ InScope 0 (two m) := by
  have whole : InScope 0 (.app ignoreArg m) := ⟨by change 0 < 2; decide, sc⟩
  exact ⟨codeScope _ whole (k := 1) (by decide) (by decide) (by decide),
    codeScope _ whole (k := 2) (by decide) (by decide) (by decide)⟩

/-- The positive restriction is on the original literal M. -/
theorem normalTestSeparation : Target.Separation ↔
    ∃ m, InScope 0 m ∧ Positive.Typable m ∧ Normal (two m) ∧
      Q016Identity.Ordinary [] (two m) simpleType ∧ ¬ HasType [] [] (two m) (.arr P (.arr P P)) := by
  rw [closedSeparation]
  constructor
  · rintro ⟨m,sc,yes,no⟩
    exact ⟨m,sc,yes,(testsNormal m).2,twoOrdinary sc,fun h => no ((twoIff sc).mp h)⟩
  · rintro ⟨m,sc,yes,_,_,no⟩
    exact ⟨m,sc,yes,fun h => no ((twoIff sc).mpr h)⟩

/-- The same simple type contains a passing and a failing closed normal test. -/
theorem oppositeControls :
    HasType [] [] (two Term.identity) (.arr P (.arr P P)) ∧
    ¬ HasType [] [] (two Q028PrefixObstruction.pair) (.arr P (.arr P P)) := by
  refine ⟨(twoIff (by change 0 < 1; decide)).mpr ⟨[],[],P,by simp,idType⟩, ?_⟩
  have sc : InScope 0 Q028PrefixObstruction.pair := by
    simp [Q028PrefixObstruction.pair, Q013.witness, InScope]
  exact fun h => Q028PrefixObstruction.pairUntypable ((twoIff sc).mp h)

end Problem5.Work.Q027NormalTest
