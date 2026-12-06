import Problem5.Work.Q094CapturedContext
import Problem5.Work.Q085Extract
import Problem5.Work.Q085SideArguments

namespace Problem5.Work.Q096InternalHead

open Omega Q043ConsumerSets Q048OpenTails
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex nodes)
open Q062PrincipalGraph (Occ RawBounded RawScope embedSite)
open Q071Principal (Literal Vertex vertex Edge Producer Call Selected Linked)
open Q071ProducerEdges (Need FunctionalOn Split)
open Q072CanonicalCut (Laws)
open Q075Origin (pending)
open Q075RedexSites (redexHead)
open Q076Contraction (follow lawsAt holeOcc atHole)
open Q078PackageInterface (PackageCaller)
open Q078UnaryPackage (callerScheme generalCaller)
open Q080DelayedTyping (Route)
open Q084SupplierSpine (Binding binding Frame frames finish labels)
open Q080NormalTelescope (right distinctAtHead)
open Q085Extract
open Q085MixedScheme
open Q094CapturedContext (Captures ShareableAt)

/-! `RawBounded` and `InScope` are the same structural fact with different
    names.  Q084's terminal replay uses the latter, while actual open scopes
    give us the former. -/

private theorem inScopeOfRaw {n : Nat} {m : Term} : RawBounded n m → Q001Basis.InScope n m
  | .var h => h
  | .lam h => by simpa [Q001Basis.InScope] using (inScopeOfRaw (n := n + 1) h)
  | .app hf hu => ⟨inScopeOfRaw hf,inScopeOfRaw hu⟩

private theorem finishBudget {V : Type} (m : Term) (k : Nat) (l : Site m → V) :
    (finish k l).2 ≤ k + nodes m := by
  induction m generalizing k with
  | var => simp [finish,nodes]
  | app f u ih _ =>
    have h := ih (k+1) (fun s => l (.fn s))
    simp only [finish,nodes]
    omega
  | lam m ih =>
    have h := ih k.pred (fun s => l (.body s))
    have le := Nat.pred_le k
    simp only [finish,nodes]
    omega

private theorem quietAt {V : Type} {sel : V → Prop} {W : Term} {m : Term}
    (p : Occ W m) (lab : Site W → V)
    (ok : ∀ {b} (q : Occ W (.lam b)), 0 < pending q →
      ¬ sel (lab (embedSite q .binder))) :
    Q084SupplierSpine.quiet sel (pending p) (fun s => lab (embedSite p s)) := by
  induction m with
  | var => trivial
  | app f u ihf _ => exact ihf (.fn p)
  | lam b ih => exact ⟨ok p,ih (.body p)⟩

private theorem pruneLaws {V : Type} {e : V → V → V → Prop} {prod use : V → Prop}
    {g : List V} {m : Term} {lab : Site m → V} {h : V}
    (laws : Laws e prod use g m lab) (free : ∀ s, lab s ≠ h) :
    Laws e (fun v => prod v ∧ v ≠ h) use g m lab := by
  induction m generalizing g with
  | var => exact laws
  | lam b ih =>
    exact ⟨⟨laws.1,free .result⟩,laws.2.1,
      ih laws.2.2 (fun s => free (.body s))⟩
  | app f u ihf ihu =>
    exact ⟨laws.1,laws.2.1,
      ihf laws.2.2.1 (fun s => free (.fn s)),
      ihu laws.2.2.2 (fun s => free (.arg s))⟩

private theorem spineSelected {V : Type} {e : V → V → V → Prop} {p u S : V → Prop}
    {W : Term} {lab : Site W → V} {env : List V}
    (laws : Laws e p u env W lab) (root : S (lab .result))
    (called : ∀ v, u v → S v)
    (body : ∀ h a b, S h → p h → e h a b → S b) :
    SelectedAt S lab := by
  intro m occ sp
  induction sp with
  | here => exact root
  | @fn f u q _ _ =>
    obtain ⟨ss,sc⟩ := Q072CanonicalCut.scopeAt q
    exact called _ ((Q072CanonicalCut.occurrenceLaws laws sc).1)
  | @body b q _ ih =>
    obtain ⟨ss,sc⟩ := Q072CanonicalCut.scopeAt q
    exact body _ _ _ ih (Q072CanonicalCut.occurrenceLaws laws sc).1
      (Q072CanonicalCut.occurrenceLaws laws sc).2.1

/-! The following open-scope interfaces are identical to Q085's interfaces,
    except that a local occurrence is scoped in the whole term at
    `follow root p`.  This is the only change needed for captured variables. -/

inductive OpenSpine {M W : Term} (root : Occ M W) : {m : Term} → Occ W m → Prop where
  | here : OpenSpine root (.here : Occ W W)
  | fn {f u : Term} {p : Occ W (.app f u)} : OpenSpine root p → OpenSpine root (.fn p)
  | body {b : Term} {p : Occ W (.lam b)} : OpenSpine root p → OpenSpine root (.body p)

abbrev OpenLabelAt {W : Term} {V : Type} (lab : Site W → V) {m : Term}
    (p : Occ W m) : Site m → V := fun s => lab (embedSite p s)

abbrev OpenScope {M W : Term} (root : Occ M W) {m : Term} (p : Occ W m)
    (ss : List (Site M)) : Prop := RawScope M (follow root p) ss

def OpenSelectedAt {M W : Term} {V : Type} (S : V → Prop) (lab : Site W → V)
    (root : Occ M W) : Prop :=
  ∀ {m : Term} (p : Occ W m), OpenSpine root p →
    S (lab (embedSite p .result))

def OpenSideBeforeAt {M W : Term} {V : Type} (S : V → Prop) (_lab : Site W → V)
    (labM : Site M → V) (root : Occ M W) : Prop :=
  ∀ {f u : Term} {p : Occ W (.app f u)} {ss : List (Site M)},
    OpenSpine root p → OpenScope root p ss →
      SideBefore S (ss.map labM) u

def OpenSideAfterAt {M W : Term} {V : Type} (D : Nat) (S : V → Prop)
    (_lab : Site W → V) (labM : Site M → V) (root : Occ M W) : Prop :=
  ∀ {f u : Term} {p : Occ W (.app f u)} {ss : List (Site M)},
    OpenSpine root p → OpenScope root p ss →
      SideAfter D S (ss.map labM) u

def OpenPendingQuietAt {M W : Term} {V : Type} (S : V → Prop) (lab : Site W → V)
    (root : Occ M W) : Prop :=
  ∀ {b : Term} {p : Occ W (.lam b)} {ss : List (Site M)},
    OpenSpine root p → OpenScope root p ss → 0 < pending (follow root p) →
      ¬ S (lab (embedSite p .binder))

def OpenFrameUniqueAt {W : Term} {V : Type} (S : V → Prop) (lab : Site W → V)
    {m : Term} (p : Occ W m) (k j : Nat) : Prop :=
  ∀ (i : Nat) (t : Frame V),
    (frames k (OpenLabelAt lab p))[i]? = some t → (S t.input ↔ i = j)

def OpenFrameUnselectedAt {W : Term} {V : Type} (S : V → Prop) (lab : Site W → V)
    {m : Term} (p : Occ W m) (k : Nat) : Prop :=
  ∀ (i : Nat) (t : Frame V),
    (frames k (OpenLabelAt lab p))[i]? = some t → ¬ S t.input

def OpenVarAt {M W : Term} {V : Type} (_lab : Site W → V) (labM : Site M → V)
    (root : Occ M W) : Prop :=
  ∀ {i : Nat} {p : Occ W (.var i)} {ss : List (Site M)},
    OpenSpine root p → OpenScope root p ss →
      (ss.map labM)[i]? = some (labM (embedSite root (embedSite p .result)))

theorem openAfterExtractAt
    {M W : Term} {V : Type} {S : V → Prop}
    (root : Occ M W) (P D : Nat) (lab : Site W → V) (labM : Site M → V)
    (compat : ∀ s, labM (embedSite root s) = lab s)
    (selected : OpenSelectedAt S lab root)
    (side : OpenSideAfterAt D S lab labM root)
    (pendingQuiet : OpenPendingQuietAt S lab root)
    (varAt : OpenVarAt lab labM root)
    {m : Term} {p : Occ W m} {ss : List (Site M)}
    (sp : OpenSpine root p) (scope : OpenScope root p ss)
    {q k : Nat}
    (pendingIndex : k = pending p)
    (rank : q = (frames k (OpenLabelAt lab p)).length)
    (finishPending : (finish k (OpenLabelAt lab p)).2 = P)
    (frameUnselected : OpenFrameUnselectedAt S lab p k) :
    AfterPath S P D q k (ss.map labM) m (lab (embedSite p .result)) := by
  induction m generalizing ss q k with
  | var i =>
      have qzero : q = 0 := by simpa [frames] using rank
      have kp : k = P := by simpa [finish] using finishPending
      rw [qzero, kp]
      have vlookup := varAt sp scope
      rw [compat] at vlookup
      exact .var (selected p sp) vlookup
  | app f u ihf ihu =>
      have sideHere : SideAfter D S (ss.map labM) u := side sp scope
      have childRank : q =
          (frames (k+1) (OpenLabelAt lab (.fn p))).length := by
        change q = (frames (k+1) (fun s => lab (embedSite p (.fn s)))).length
        exact rank
      have childFinish : (finish (k+1) (OpenLabelAt lab (.fn p))).2 = P := by
        change (finish (k+1) (fun s => lab (embedSite p (.fn s)))).2 = P
        exact finishPending
      have childPending : k+1 = pending (.fn p) := by
        simpa [pending] using pendingIndex
      have childFrames : OpenFrameUnselectedAt S lab (.fn p) (k+1) := by
        change ∀ (i : Nat) (u : Frame V),
          (frames (k+1) (fun s => lab (embedSite p (.fn s))))[i]? = some u → ¬ S u.input
        exact frameUnselected
      have child := ihf (p := .fn p) (ss := ss) (q := q) (k := k+1)
        (.fn sp) (.fn scope) childPending childRank childFinish childFrames
      exact .app sideHere (selected (.fn p) (.fn sp)) child
  | lam b ih =>
      cases k with
      | succ k =>
          have childRank : q =
              (frames k (OpenLabelAt lab (.body p))).length := by
            change q = (frames k (fun s => lab (embedSite p (.body s)))).length
            exact rank
          have childFinish : (finish k (OpenLabelAt lab (.body p))).2 = P := by
            change (finish k (fun s => lab (embedSite p (.body s)))).2 = P
            exact finishPending
          have childPending : k = pending (.body p) := by
            simpa [pending] using congrArg Nat.pred pendingIndex
          have childFrames : OpenFrameUnselectedAt S lab (.body p) k := by
            change ∀ (i : Nat) (u : Frame V),
              (frames k (fun s => lab (embedSite p (.body s))))[i]? = some u → ¬ S u.input
            exact frameUnselected
          have child := ih (p := .body p) (ss := _ :: ss) (q := q) (k := k)
            (.body sp) (.body scope) childPending childRank childFinish childFrames
          have localLive : 0 < pending p := by omega
          have unselected := pendingQuiet sp scope
            (Nat.lt_of_lt_of_le localLive (Q081InnerQuiet.pendingLe root p))
          have child' : AfterPath S P D q (k+1-1)
              (lab (embedSite p .binder) :: ss.map labM) b
              (lab (embedSite (.body p) .result)) := by
            have headEq : labM (embedSite (follow root p) .binder) =
                lab (embedSite p .binder) := by
              rw [Q076Contraction.atFollow, compat]
            change AfterPath S P D q k
              (labM (embedSite (follow root p) .binder) :: ss.map labM) b
              (lab (embedSite (.body p) .result)) at child
            rw [headEq] at child
            simpa only [Nat.succ_sub_one] using child
          exact .lamMatched (by omega) (selected p sp) unselected
            (selected (.body p) (.body sp)) child'
      | zero =>
          have qpos : 0 < q := by
            rw [rank]
            simp [frames]
          have childRank : q-1 =
              (frames 0 (OpenLabelAt lab (.body p))).length := by
            change q - 1 = (frames 0 (fun s => lab (embedSite p (.body s)))).length
            rw [rank]
            simp [frames]
          have childFinish : (finish 0 (OpenLabelAt lab (.body p))).2 = P := by
            change (finish 0 (fun s => lab (embedSite p (.body s)))).2 = P
            exact finishPending
          have childPending : 0 = pending (.body p) := by
            have hp : pending p = 0 := pendingIndex.symm
            simp [pending, hp]
          have childFrames : OpenFrameUnselectedAt S lab (.body p) 0 := by
            change ∀ (i : Nat) (t : Frame V),
              (frames 0 (OpenLabelAt lab (.body p)))[i]? = some t → ¬ S t.input
            intro i t atI
            exact frameUnselected (i+1) t (by
              change (frames 0 (fun s => lab (embedSite p (.body s))))[i]? = some t
              exact atI)
          have child := ih (p := .body p) (ss := _ :: ss) (q := q-1) (k := 0)
            (.body sp) (.body scope) childPending childRank childFinish childFrames
          have headAt : (frames 0 (OpenLabelAt lab p))[0]? =
              some ⟨lab (embedSite p .result), lab (embedSite p .binder),
                lab (embedSite (.body p) .result)⟩ := by simp [frames,OpenLabelAt,embedSite]
          have unselected : ¬ S (lab (embedSite p .binder)) := by
            have headNo := frameUnselected 0 _ headAt
            simpa [frames,OpenLabelAt,embedSite] using headNo
          have child' : AfterPath S P D (q-1) 0
              (lab (embedSite p .binder) :: ss.map labM) b
              (lab (embedSite (.body p) .result)) := by
            have headEq : labM (embedSite (follow root p) .binder) =
                lab (embedSite p .binder) := by
              rw [Q076Contraction.atFollow, compat]
            change AfterPath S P D (q-1) 0
              (labM (embedSite (follow root p) .binder) :: ss.map labM) b
              (lab (embedSite (.body p) .result)) at child
            rw [headEq] at child
            exact child
          exact .lamFrame qpos (selected p sp) unselected
            (selected (.body p) (.body sp)) child'

theorem openBeforeExtractAt
    {M W : Term} {V : Type} {S : V → Prop}
    (root : Occ M W) (P D H : Nat) (lab : Site W → V) (labM : Site M → V)
    (compat : ∀ s, labM (embedSite root s) = lab s)
    (selected : OpenSelectedAt S lab root)
    (sideBefore : OpenSideBeforeAt S lab labM root)
    (sideAfter : OpenSideAfterAt D S lab labM root)
    (pendingQuiet : OpenPendingQuietAt S lab root)
    (varAt : OpenVarAt lab labM root)
    {m : Term} {p : Occ W m} {ss : List (Site M)}
    (sp : OpenSpine root p) (scope : OpenScope root p ss)
    {q k : Nat} {t : Frame V}
    (pendingIndex : k = pending p)
    (frameAt : (frames k (OpenLabelAt lab p))[q]? = some t)
    (frameUnique : OpenFrameUniqueAt S lab p k q)
    (frameRank : H = (frames k (OpenLabelAt lab p)).length - 1 - q + (D-P))
    (bind : binding m k = .frame q)
    (finishPending : (finish k (OpenLabelAt lab p)).2 = P) :
    BeforePath S P D H q k (ss.map labM) m (lab (embedSite p .result)) := by
  induction m generalizing ss q k with
  | var i =>
      simp [binding] at bind
  | app f u ihf ihu =>
      have childPending : k+1 = pending (.fn p) := by
        simpa [pending] using pendingIndex
      have childFrameAt :
          (frames (k+1) (OpenLabelAt lab (.fn p)))[q]? = some t := by
        change (frames (k+1) (fun s => lab (embedSite p (.fn s))))[q]? = some t
        exact frameAt
      have childUnique : OpenFrameUniqueAt S lab (.fn p) (k+1) q := by
        change ∀ i (u : Frame V),
          (frames (k+1) (fun s => lab (embedSite p (.fn s))))[i]? = some u →
            (S u.input ↔ i = q)
        exact frameUnique
      have childRank : H =
          (frames (k+1) (OpenLabelAt lab (.fn p))).length - 1 - q + (D-P) := by
        change H = (frames (k+1) (fun s => lab (embedSite p (.fn s)))).length - 1 - q + (D-P)
        exact frameRank
      have childBind : binding f (k+1) = .frame q := by
        simpa [binding] using bind
      have childFinish : (finish (k+1) (OpenLabelAt lab (.fn p))).2 = P := by
        change (finish (k+1) (fun s => lab (embedSite p (.fn s)))).2 = P
        exact finishPending
      have child := ihf (p := .fn p) (ss := ss) (q := q) (k := k+1)
        (.fn sp) (.fn scope) childPending childFrameAt childUnique childRank childBind childFinish
      exact .app (sideBefore sp scope) (selected (.fn p) (.fn sp)) child
  | lam b ih =>
      cases k with
      | succ k =>
          have childPending : k = pending (.body p) := by
            simpa [pending] using congrArg Nat.pred pendingIndex
          have childFrameAt :
              (frames k (OpenLabelAt lab (.body p)))[q]? = some t := by
            change (frames k (fun s => lab (embedSite p (.body s))))[q]? = some t
            exact frameAt
          have childUnique : OpenFrameUniqueAt S lab (.body p) k q := by
            change ∀ i (u : Frame V),
              (frames k (fun s => lab (embedSite p (.body s))))[i]? = some u →
                (S u.input ↔ i = q)
            exact frameUnique
          have childRank : H =
              (frames k (OpenLabelAt lab (.body p))).length - 1 - q + (D-P) := by
            change H = (frames k (fun s => lab (embedSite p (.body s)))).length - 1 - q + (D-P)
            exact frameRank
          have childBind := bindingLamSuccFrameInv bind
          have childFinish : (finish k (OpenLabelAt lab (.body p))).2 = P := by
            change (finish k (fun s => lab (embedSite p (.body s)))).2 = P
            exact finishPending
          have child := ih (p := .body p) (ss := _ :: ss) (q := q) (k := k)
            (.body sp) (.body scope) childPending childFrameAt childUnique childRank childBind childFinish
          have localLive : 0 < pending p := by omega
          have unselected := pendingQuiet sp scope
            (Nat.lt_of_lt_of_le localLive (Q081InnerQuiet.pendingLe root p))
          have child' : BeforePath S P D H q k
              (lab (embedSite p .binder) :: ss.map labM) b
              (lab (embedSite (.body p) .result)) := by
            have headEq : labM (embedSite (follow root p) .binder) =
                lab (embedSite p .binder) := by
              rw [Q076Contraction.atFollow, compat]
            change BeforePath S P D H q k
              (labM (embedSite (follow root p) .binder) :: ss.map labM) b
              (lab (embedSite (.body p) .result)) at child
            rw [headEq] at child
            exact child
          exact .lamMatched (by omega) (selected p sp) unselected
            (selected (.body p) (.body sp)) child'
      | zero =>
          obtain ⟨qzero,bodyOutside⟩ | ⟨r,qeq,bodyFrame⟩ := bindingLamZeroFrameInv bind
          · subst q
            have bodyPending : 0 = pending (.body p) := by
              have hp : pending p = 0 := pendingIndex.symm
              simp [pending, hp]
            have bodyFinish : (finish 0 (OpenLabelAt lab (.body p))).2 = P := by
              change (finish 0 (fun s => lab (embedSite p (.body s)))).2 = P
              exact finishPending
            have bodyUnselected : OpenFrameUnselectedAt S lab (.body p) 0 := by
              change ∀ i (u : Frame V),
                (frames 0 (OpenLabelAt lab (.body p)))[i]? = some u → ¬ S u.input
              intro i u atI
              have parentAt : (frames 0 (OpenLabelAt lab p))[i+1]? = some u := by
                change (frames 0 (fun s => lab (embedSite p s)))[i+1]? = some u
                change (frames 0 (fun s => lab (embedSite p (.body s))))[i]? = some u at atI
                simpa [frames] using atI
              have iff := frameUnique (i+1) u parentAt
              intro su
              have eq := iff.mp su
              omega
            have bodyRank : H =
                (frames 0 (OpenLabelAt lab (.body p))).length + (D-P) := by
              change H = (frames 0 (fun s => lab (embedSite p (.body s)))).length + (D-P)
              simpa [frames] using frameRank
            have bodyPath := openAfterExtractAt root P D lab labM compat selected sideAfter
              pendingQuiet varAt (.body sp) (.body scope) bodyPending rfl bodyFinish bodyUnselected
            exact .special (selected p sp) (selected (.body p) (.body sp))
              bodyRank bodyPath
          · subst q
            have qpos : 0 < r+1 := by omega
            have childPending : 0 = pending (.body p) := by
              have hp : pending p = 0 := pendingIndex.symm
              simp [pending, hp]
            have childFrameAt :
                (frames 0 (OpenLabelAt lab (.body p)))[r]? = some t := by
              change (frames 0 (fun s => lab (embedSite p (.body s))))[r]? = some t
              simpa [frames] using frameAt
            have childUnique : OpenFrameUniqueAt S lab (.body p) 0 r := by
              change ∀ i (u : Frame V),
                (frames 0 (fun s => lab (embedSite p (.body s))))[i]? = some u →
                  (S u.input ↔ i = r)
              intro i u atI
              have parentAt : (frames 0 (OpenLabelAt lab p))[i+1]? = some u := by
                change (frames 0 (fun s => lab (embedSite p s)))[i+1]? = some u
                simpa [frames] using atI
              have iff := frameUnique (i+1) u parentAt
              constructor
              · intro su
                have eq := iff.mp su
                omega
              · intro eq
                apply iff.mpr
                omega
            have childRank : H =
                (frames 0 (OpenLabelAt lab (.body p))).length - 1 - r + (D-P) := by
              change H = (frames 0 (fun s => lab (embedSite p (.body s)))).length - 1 - r + (D-P)
              simpa [frames, Nat.sub_sub, Nat.add_comm, Nat.add_left_comm,
                Nat.add_assoc] using frameRank
            have childFinish : (finish 0 (OpenLabelAt lab (.body p))).2 = P := by
              change (finish 0 (fun s => lab (embedSite p (.body s)))).2 = P
              exact finishPending
            have child := ih (p := .body p) (ss := _ :: ss) (q := r) (k := 0)
              (.body sp) (.body scope) childPending childFrameAt childUnique childRank bodyFrame childFinish
            have headAt : (frames 0 (OpenLabelAt lab p))[0]? =
                some ⟨lab (embedSite p .result), lab (embedSite p .binder),
                  lab (embedSite (.body p) .result)⟩ := by
              simp [frames, OpenLabelAt, embedSite]
            have headNo : ¬ S (lab (embedSite p .binder)) := by
              have iff := frameUnique 0 _ headAt
              intro su
              have eq := iff.mp su
              omega
            have child' : BeforePath S P D H r 0
                (lab (embedSite p .binder) :: ss.map labM) b
                (lab (embedSite (.body p) .result)) := by
              have headEq : labM (embedSite (follow root p) .binder) =
                  lab (embedSite p .binder) := by
                rw [Q076Contraction.atFollow, compat]
              change BeforePath S P D H r 0
                (labM (embedSite (follow root p) .binder) :: ss.map labM) b
                (lab (embedSite (.body p) .result)) at child
              rw [headEq] at child
              exact child
            exact .lamFrame qpos (selected p sp) headNo
              (selected (.body p) (.body sp)) child'

private inductive Queued {V : Type} (edge : V → V → V → Prop) : V → List V → V → Prop where
  | nil : Queued edge v [] v
  | cons : edge h a b → Queued edge b xs v → Queued edge h (a::xs) v

private theorem selectedEnd {m : Term} {l : Site m → V} (laws : Laws e p u g m l)
    (rules : Split e p u S L) (selected : S (l .result)) (k : Nat) :
    S (finish k l).1 := by
  induction m generalizing g k with
  | var => exact selected
  | app _ _ fn _ => exact fn laws.2.2.1 (rules.called laws.1) (k+1)
  | lam _ ih => exact ih laws.2.2 (rules.body laws.1 selected laws.2.1) k.pred

private theorem replay {m : Term} {l : Site m → V} (laws : Laws e p u g m l)
    (det : FunctionalOn e p) (stack : Queued e (l .result) xs out)
    (atI : (frames xs.length l)[i]? = some t)
    (returns : t.input = (finish xs.length l).1) :
    Route e p u i out := by
  induction m generalizing g xs out i with
  | var => simp [frames] at atI
  | app f a ih _ => exact ih laws.2.2.1 (.cons laws.2.1 stack) atI returns
  | lam b ih =>
    cases xs with
    | cons a xs =>
      cases stack with
      | cons hit rest =>
        obtain ⟨_,eq⟩ := det laws.1 laws.2.1 hit
        exact ih laws.2.2 (eq.symm ▸ rest) atI returns
    | nil =>
      cases stack
      cases i with
      | zero =>
        cases atI
        apply Route.last
        apply Q078IdentityTyping.firstInputOfSelected laws.1 laws.2.1 det
        intro S L rules selected
        change l .binder = (finish 0 l).1 at returns
        rw [returns]
        exact selectedEnd laws rules selected 0
      | succ i => exact .prior laws.1 laws.2.1 (ih laws.2.2 .nil atI returns)

private theorem selectedUse {M m : Term}
    {e : Vertex (Literal M) → Vertex (Literal M) → Vertex (Literal M) → Prop}
    {p : Vertex (Literal M) → Prop} {g : List (Vertex (Literal M))}
    {l : Site m → Vertex (Literal M)}
    (laws : Laws e p (Call (Literal M)) g m l) :
    Laws e p (Selected M) g m l := by
  induction m generalizing g with
  | var => exact laws
  | lam b ih =>
      exact ⟨laws.1,laws.2.1,ih laws.2.2⟩
  | app f u ihf ihu =>
      exact ⟨Q071ProducerEdges.Need.call laws.1,laws.2.1,
        ihf laws.2.2.1,ihu laws.2.2.2⟩

private theorem openSpineSelected {M W : Term} {V : Type}
    {S : V → Prop} {e : V → V → V → Prop} {prod use : V → Prop}
    {g : List V} {lab : Site W → V} {root : Occ M W}
    (laws : Laws e prod use g W lab) (selected : S (lab .result))
    (called : ∀ v, use v → S v)
    (body : ∀ h a b, S h → prod h → e h a b → S b) :
    OpenSelectedAt S lab root := by
  intro m p sp
  induction sp with
  | here => exact selected
  | @fn f u p _ _ =>
      obtain ⟨ss,scope⟩ := Q072CanonicalCut.scopeAt p
      exact called _ (Q072CanonicalCut.occurrenceLaws laws scope).1
  | @body b p _ ih =>
      obtain ⟨ss,scope⟩ := Q072CanonicalCut.scopeAt p
      have here := Q072CanonicalCut.occurrenceLaws laws scope
      exact body _ _ _ ih here.1 here.2.1

private theorem openSide {M W : Term} {f u : Term}
    {p : Occ W (.app f u)} {ss : List (Site M)}
    {i j : Vertex (Literal M)}
    (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i j) (redex : Occ M (.app (.lam client) W))
    (need : Selected M (vertex (Literal M) (embedSite (.arg redex) .result)))
    (scope : RawScope M (follow (.arg redex) (.arg p)) ss)
    (pr : Proper d r) (D : Nat) (budgetD : nodes M ≤ D)
    (env : ∀ (k : Nat) v, (ss.map (vertex (Literal M)))[k]? = some v →
      ∃ t, e[k]? = some t ∧ Proper d t ∧
        (Selected M v → t = packageTy 0 ∨ t = prefixTy D r)) :
    ∃ t, Proper d t ∧ SystemF d e u t := by
  have quiet {b} (q : Occ W (.lam b)) :
      0 < pending (follow (.arg redex) q) →
        ¬ Selected M (vertex (Literal M) (embedSite (follow (.arg redex) q) .binder)) := by
    intro live
    exact Q081InnerQuiet.innerQuiet pos two edge redex need q live
  have budget {m} (q : Occ M m) : pending q ≤ nodes M := by
    have h := Q081InnerQuiet.pendingBudget q
    omega
  have budget' {m} (q : Occ M m) : pending q ≤ D :=
    Nat.le_trans (budget q) budgetD
  have assign : Q081FiniteArguments.Env M ss d e D r := by
    intro k s loc
    let outer := vertex (Literal M) s
    obtain ⟨t,atI,pt,which⟩ := env k outer (by simp [outer,loc])
    exact ⟨t,atI,pt,which⟩
  obtain ⟨t,pt,typed,_⟩ := Q081FiniteArguments.synthesizeIn
    (Q062PrincipalGraph.rawBoundedOfPositive pos) (.arg redex) quiet budget' pr (.arg p)
    scope assign [] rfl (by simp)
  exact ⟨t,pt,typed⟩

private theorem frameWitness (C : Context) {b W : Term} {ty : Positive.Ty}
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    {i k : Vertex (Literal (C.fill (redex b W)))}
    {ss : List (Site (C.fill (redex b W)))}
    (edge : Linked (C.fill (redex b W)) i k)
    (root q : Occ (C.fill (redex b W)) (redex b W))
    (sameHead : redexHead q = redexHead root)
    (rootEq : root = holeOcc (redex b W) C)
    (scope : RawScope (C.fill (redex b W)) q ss)
    (needQ : Selected (C.fill (redex b W))
      (vertex (Literal (C.fill (redex b W))) (embedSite (.arg q) .result)))
    (needRoot : Selected (C.fill (redex b W))
      (vertex (Literal (C.fill (redex b W))) (embedSite (.arg root) .result)))
    (hbind : binding W 0 = .frame j) :
    ∃ t, (frames 0 (fun s => vertex (Literal (C.fill (redex b W)))
        (embedSite (.arg q) s)))[j]? = some t ∧
      t.input = (finish 0 (fun s => vertex (Literal (C.fill (redex b W)))
        (embedSite (.arg q) s))).1 ∧
      ∀ n u, (frames 0 (fun s => vertex (Literal (C.fill (redex b W)))
        (embedSite (.arg q) s)))[n]? = some u →
        (Selected (C.fill (redex b W)) u.input ↔ n = j) := by
  let M := C.fill (redex b W)
  let L := Literal M
  let rootW := (.arg q : Occ M W)
  let lab : Site W → Vertex L := fun s => vertex L (embedSite rootW s)
  have bound : RawBounded 0 M := Q062PrincipalGraph.rawBoundedOfPositive pos
  have scopeW : RawScope M rootW ss := .arg scope
  have boundedW : RawBounded ss.length W := by
    simpa using Q062PrincipalGraph.rawScopeBounded bound scopeW
  have scopedW : Q001Basis.InScope ss.length W := inScopeOfRaw boundedW
  have full := Q076Contraction.lawsAt bound rootW scopeW
  have free (s : Site W) : lab s ≠ redexHead q := by
    intro eq
    have clash := Q075RedexSites.redexClass (p := q) eq
    have no := Q081InnerQuiet.embedInj q clash
    cases no
  have laws : Laws (Edge L) (fun v => Producer L v ∧ v ≠ redexHead q)
      (Call L) (ss.map (vertex L)) W lab := pruneLaws full free
  have quietLocal : Q084SupplierSpine.quiet (Selected M) 0 lab := by
    have ok {c : Term} (p : Occ W (.lam c)) (live : 0 < pending p) :
        ¬ Selected M (lab (embedSite p .binder)) := by
      simpa [lab, rootW, Q076Contraction.atFollow] using
        (Q081InnerQuiet.innerQuiet pos two edge q needQ p
          (Nat.lt_of_lt_of_le live (Q081InnerQuiet.pendingLe (.arg q) p)))
    simpa [lab, embedSite, pending] using quietAt (.here : Occ W W) lab ok
  obtain ⟨last,origin⟩ := Q084SupplierSpine.terminalAt scopedW laws needQ
    (@Need.call _ _ _ _) (fun p s e => Need.result s p.1 e) quietLocal
  rw [hbind] at origin
  obtain ⟨mark,atJ,returns⟩ := origin
  obtain ⟨siteValues,_,source⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨vals,real⟩ := Q071Principal.realized L (v := siteValues) source
  obtain ⟨endAt,each⟩ := Q084SupplierSpine.positions (l := lab) laws real needQ
    (@Need.call _ _ _ _) (fun p s e => Need.result s p.1 e)
    (k := 0) (offset := 0) (root := vals (lab .result)) rfl
  simp only [Nat.zero_add] at endAt each
  have unique : ∀ n u, (frames 0 lab)[n]? = some u →
      (Selected M u.input ↔ n = j) := by
    intro n u atI
    constructor
    · intro choice
      apply Classical.byContradiction
      intro neq
      obtain ⟨mi,si,ei,vi⟩ := each n u atI
      obtain ⟨mj,sj,ej,vj⟩ := each j mark atJ
      have distinct := Q080NormalTelescope.distinctAtHead
        (List.getElem?_eq_some_iff.mp atJ).choose neq
        (vj ▸ real ej)
        ((congrArg (fun v => right (finish 0 lab).2 (vals v)) returns).trans endAt)
      have unequal : u.head ≠ mark.head := fun eq =>
        distinct (vi.symm.trans ((congrArg vals eq).trans vj))
      obtain ⟨_,outerLaws⟩ := Q076Contraction.lawsInHole C
        (Q076Contraction.lawsAt bound .here .root)
      obtain ⟨x,y,cover⟩ := two
      have rootArg : embedSite root.arg .result =
          Q076Contraction.slot C (.arg .result) := by
        rw [rootEq]
        exact (Q076Contraction.atFollow (holeOcc (redex b W) C)
          (.arg (.here : Occ (redex b W) (redex b W))) .result).trans
          (Q076Contraction.atHole C (.arg .result))
      have rootNeed' : Selected M (vertex L (Q076Contraction.slot C (.arg .result))) := by
        rw [← rootArg]
        exact needRoot
      have outer : vertex L (Q076Contraction.slot C (.fn .result)) = x ∨
          vertex L (Q076Contraction.slot C (.fn .result)) = y := cover
        ⟨outerLaws.2.2.1.1,Need.call outerLaws.1,outerLaws.2.1,rootNeed'⟩
      have one := cover ⟨mi.1,si,ei,choice⟩
      have other := cover ⟨mj.1,sj,ej,returns.symm ▸ last⟩
      have outside1 := mi.2
      have outside2 := mj.2
      have rootFn : redexHead (holeOcc (redex b W) C) =
          vertex L (Q076Contraction.slot C (.fn .result)) := by
        change vertex L (embedSite (.fn (holeOcc (redex b W) C)) .result) = _
        exact congrArg (vertex L)
          ((Q076Contraction.atFollow (holeOcc (redex b W) C)
            (.fn (.here : Occ (redex b W) (redex b W))) .result).trans
            (Q076Contraction.atHole C (.fn .result)))
      have headEq : redexHead q = vertex L (Q076Contraction.slot C (.fn .result)) := by
        calc
          redexHead q = redexHead root := sameHead
          _ = redexHead (holeOcc (redex b W) C) := by rw [rootEq]
          _ = _ := rootFn
      have outside1' : u.head ≠ vertex L (Q076Contraction.slot C (.fn .result)) := by
        intro h
        exact outside1 (h.trans headEq.symm)
      have outside2' : mark.head ≠ vertex L (Q076Contraction.slot C (.fn .result)) := by
        intro h
        exact outside2 (h.trans headEq.symm)
      grind only
    · rintro rfl
      obtain rfl := Option.some.inj (atI.symm.trans atJ)
      exact returns.symm ▸ last
  exact ⟨mark,atJ,returns,unique⟩

private theorem shareableAt (C : Context) {b W : Term} {ty : Positive.Ty}
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    {i k : Vertex (Literal (C.fill (redex b W)))}
    (edge : Linked (C.fill (redex b W)) i k)
    (root q : Occ (C.fill (redex b W)) (redex b W))
    (sameHead : redexHead q = redexHead root)
    (rootEq : root = holeOcc (redex b W) C)
    {ss : List (Site (C.fill (redex b W)))}
    (scope : RawScope (C.fill (redex b W)) q ss)
    (needQ : Selected (C.fill (redex b W))
      (vertex (Literal (C.fill (redex b W))) (embedSite (.arg q) .result)))
    (needRoot : Selected (C.fill (redex b W))
      (vertex (Literal (C.fill (redex b W))) (embedSite (.arg root) .result)))
    (hbind : binding W 0 = .frame j) : ShareableAt q ss := by
  let M := C.fill (redex b W)
  let L := Literal M
  let rootW := (.arg q : Occ M W)
  let lab : Site W → Vertex L := fun s => vertex L (embedSite rootW s)
  let labM : Site M → Vertex L := vertex L
  let D := nodes M
  let P := (finish 0 lab).2
  let F := (frames 0 lab).length
  let H := F - 1 - j + (D-P)
  have bound : RawBounded 0 M := Q062PrincipalGraph.rawBoundedOfPositive pos
  have scopeW : RawScope M rootW ss := .arg scope
  have compat (s : Site W) : labM (embedSite rootW s) = lab s := rfl
  have lawsFull := Q076Contraction.lawsAt bound rootW scopeW
  have free (s : Site W) : lab s ≠ redexHead q := by
    intro eq
    have clash := Q075RedexSites.redexClass (p := q) eq
    have no := Q081InnerQuiet.embedInj q clash
    cases no
  have laws : Laws (Edge L) (fun v => Producer L v ∧ v ≠ redexHead q)
      (Call L) (ss.map labM) W lab := pruneLaws lawsFull free
  have selected : OpenSelectedAt (Selected M) lab rootW :=
    openSpineSelected lawsFull needQ
      (fun {v} h => Q071ProducerEdges.Need.call h)
      (fun {h a b} sh ph ed => Q071ProducerEdges.Need.result sh ph ed)
  have quiet : OpenPendingQuietAt (Selected M) lab rootW := by
    intro c p ss sp sc live
    simpa [lab, rootW, Q076Contraction.atFollow] using
      (Q081InnerQuiet.innerQuiet pos two edge q needQ p live)
  have varAt : OpenVarAt lab labM rootW := by
    intro index p ss sp sc
    obtain ⟨s,loc⟩ := Q062PrincipalGraph.rawScopeVarLookup bound sc
    have eq := Q072CanonicalCut.bindLabel
      (Q076Contraction.lawsAt bound (.here : Occ M M) .root)
      (show Q062PrincipalGraph.LiteralLink M
          (embedSite (follow rootW p) .result) s from
        ⟨index, follow rootW p, ss, sc, loc, rfl⟩)
    rw [← Q076Contraction.atFollow]
    change labM (embedSite (follow rootW p) .result) = labM s at eq
    simpa only [List.getElem?_map, loc, Option.map_some] using congrArg some eq.symm
  have sideBefore : OpenSideBeforeAt (Selected M) lab labM rootW := by
    intro f u p ss sp sc d e env
    change RawScope M (follow (.arg q) p) ss at sc
    apply openSide (p := p) (ss := ss) pos two edge q needQ (.arg sc)
      (properPackage (d := d) 0) D (by simp [D,M])
    intro index v loc
    obtain ⟨t,hit,pt,cap⟩ := env index v loc
    exact ⟨t,hit,pt,fun yes => Or.inl (cap yes)⟩
  have sideAfter : OpenSideAfterAt D (Selected M) lab labM rootW := by
    intro f u p ss sp sc r special d e env proper
    change RawScope M (follow (.arg q) p) ss at sc
    apply openSide (p := p) (ss := ss) pos two edge q needQ (.arg sc)
      proper D (by simp [D,M])
    intro index v loc
    obtain ⟨t,hit,pt,atSpecial,other⟩ := env index v loc
    refine ⟨t,hit,pt,?_⟩
    by_cases h : index = special
    · intro _
      exact Or.inr (atSpecial h)
    · intro yes
      exact Or.inl (other h yes)
  obtain ⟨frame,atJ,returns,unique⟩ := frameWitness C pos two edge root q
    sameHead rootEq scope needQ needRoot hbind
  have path := openBeforeExtractAt rootW P D H lab labM compat selected sideBefore
    sideAfter quiet varAt (.here : OpenSpine rootW (.here : Occ W W)) scopeW
    (p := (.here : Occ W W)) (q := j) (k := 0) (t := frame)
    rfl atJ unique rfl hbind rfl
  have boundPD : P ≤ D := by
    have h := Q081InnerQuiet.pendingBudget (.arg q)
    have fb := finishBudget W 0 lab
    have fbp : P ≤ nodes W := by simpa [P] using fb
    have hnodes : nodes W ≤ nodes M := by
      dsimp [M]
      omega
    simpa [D] using Nat.le_trans fbp hnodes
  have route : Route (Edge L)
      (fun v => Producer L v ∧ v ≠ redexHead q) (Selected M) j
      (vertex L (embedSite (.arg q) .result)) := by
    have r := replay (selectedUse laws) (fun made => Q071Principal.deterministic _ made.1)
      (xs := []) .nil atJ returns
    simpa [lab, rootW] using r
  refine .inr ⟨j,callerScheme D H,generalCaller D H,route,?_⟩
  intro d e ctx
  apply Q085MixedScheme.beforeType path
  · intro index v loc
    simp only [List.getElem?_map, Option.map_eq_some_iff] at loc
    obtain ⟨s,atS,eq⟩ := loc
    obtain ⟨t,hit,pt,cap⟩ := ctx index s atS
    refine ⟨t,hit,pt,?_⟩
    intro yes
    apply cap
    rw [← eq] at yes
    exact yes
  · exact boundPD

/-! Main #98 theorem.  The operand is genuinely open in the statement; the
    only extra hypothesis is the explicit Q084 internal-frame result. -/

theorem original (C : Context) {b W : Term} {j : Nat}
    (hbind : binding W 0 = .frame j)
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    (need : Selected _ (Q076Contraction.operand C b W)) :
    ∃ out, Proper [] out ∧ SystemF [] [] (C.fill (redex b W)) out := by
  apply Q094CapturedContext.originalOfInterface C pos two need
  intro M i k edge q ss sameHead scope reached
  let root : Occ M (redex b W) := holeOcc (redex b W) C
  have rootArg : embedSite root.arg .result =
      Q076Contraction.slot C (.arg .result) := by
    change embedSite (.arg (holeOcc (redex b W) C)) .result = _
    exact (Q076Contraction.atFollow (holeOcc (redex b W) C)
      (.arg (.here : Occ (redex b W) (redex b W))) .result).trans
      (Q076Contraction.atHole C (.arg .result))
  have rootNeed : Selected M (vertex (Literal M) (embedSite root.arg .result)) := by
    rw [rootArg]
    simpa [Q076Contraction.operand] using need
  exact shareableAt C pos two edge root q sameHead rfl scope reached rootNeed hbind

/-! A small open control.  The terminal path reaches the binder `p` of the
    operand, while the side argument contains the captured outer variable
    `y` (index `2` under the two local binders). -/

def openControl : Term :=
  .lam (.app (.lam (.var 1)) (.app (.var 1) (.var 2)))

theorem openControlInternal :
    binding openControl 0 = .frame 0 := by
  rfl

theorem openControlNotClosed :
    ¬ Q001Basis.InScope 0 openControl := by
  simp [openControl, Q001Basis.InScope]

end Problem5.Work.Q096InternalHead
