import Problem5.Work.Q085MixedScheme

namespace Problem5.Work.Q085Extract

open Omega Q043ConsumerSets Q048OpenTails
open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal
open Q075Origin (pending)
open Q078UnaryPackage (callerScheme)
open Q084SupplierSpine (Binding binding frames finish)
open Problem5.Work.Q085MixedScheme

/-! The function/body spine never descends into an argument.  This small
    occurrence predicate lets the graph proof state selection facts only where
    the recursive extractor needs them. -/

inductive Spine {W : Term} : {m : Term} → Occ W m → Prop where
  | here : Spine (.here : Occ W W)
  | fn {f u : Term} {p : Occ W (.app f u)} : Spine p → Spine (.fn p)
  | body {b : Term} {p : Occ W (.lam b)} : Spine p → Spine (.body p)

abbrev LabelAt {W : Term} {V : Type} (lab : Site W → V) {m : Term} (p : Occ W m) : Site m → V :=
  fun s => lab (embedSite p s)

def EnvAt {W : Term} {V : Type} (lab : Site W → V) : {m : Term} → Occ W m → List V
  | _, .here => []
  | _, .fn p => EnvAt lab p
  | _, .arg p => EnvAt lab p
  | _, .body p => lab (embedSite p .binder) :: EnvAt lab p

def SelectedAt {W : Term} {V : Type} (S : V → Prop) (lab : Site W → V) : Prop :=
  ∀ {m : Term} (p : Occ W m), Spine p → S (lab (embedSite p .result))

def SideBeforeAt {W : Term} {V : Type} (S : V → Prop) (lab : Site W → V) : Prop :=
  ∀ {f u : Term} {p : Occ W (.app f u)} {ss : List (Site W)},
    Spine p → RawScope W p ss →
      SideBefore S (ss.map lab) u

def SideAfterAt {W : Term} {V : Type} (D : Nat) (S : V → Prop) (lab : Site W → V) : Prop :=
  ∀ {f u : Term} {p : Occ W (.app f u)} {ss : List (Site W)},
    Spine p → RawScope W p ss →
      Problem5.Work.Q085MixedScheme.SideAfter D S (ss.map lab) u

def PendingQuietAt {W : Term} {V : Type} (S : V → Prop) (lab : Site W → V) : Prop :=
  ∀ {b : Term} {p : Occ W (.lam b)} {ss : List (Site W)},
    Spine p → RawScope W p ss → 0 < pending p →
      ¬ S (lab (embedSite p .binder))

/-! Frame facts are local to the current function/body occurrence.  Before the
    selected frame the selected index is `q`; after it every remaining frame is
    unselected. -/

def FrameUniqueAt {W : Term} {V : Type} (S : V → Prop) (lab : Site W → V)
    {m : Term} (p : Occ W m) (k j : Nat) : Prop :=
  ∀ (i : Nat) (t : Q084SupplierSpine.Frame V),
    (frames k (LabelAt lab p))[i]? = some t → (S t.input ↔ i = j)

def FrameUnselectedAt {W : Term} {V : Type} (S : V → Prop) (lab : Site W → V)
    {m : Term} (p : Occ W m) (k : Nat) : Prop :=
  ∀ (i : Nat) (t : Q084SupplierSpine.Frame V),
    (frames k (LabelAt lab p))[i]? = some t → ¬ S t.input

def VarAt {W : Term} {V : Type} (lab : Site W → V) : Prop :=
  ∀ {i : Nat} {p : Occ W (.var i)} {ss : List (Site W)},
    Spine p → RawScope W p ss →
      (ss.map lab)[i]? = some (lab (embedSite p .result))

/-! After the selected binder, the syntax itself determines the path.  The
    rank premise is the number of unmatched lambdas still visible in
    `frames`; the finish premise records the fixed pending count `P`. -/

theorem afterExtractAt
    {W : Term} {V : Type} {S : V → Prop}
    (P D : Nat) (lab : Site W → V)
    (selected : SelectedAt S lab)
    (side : SideAfterAt D S lab)
    (pendingQuiet : PendingQuietAt S lab)
    (varAt : VarAt lab)
    {m : Term} {p : Occ W m} {ss : List (Site W)}
    (sp : Spine p) (scope : RawScope W p ss)
    {q k : Nat}
    (pendingIndex : k = pending p)
    (rank : q = (frames k (LabelAt lab p)).length)
    (finishPending : (finish k (LabelAt lab p)).2 = P)
    (frameUnselected : FrameUnselectedAt S lab p k) :
    AfterPath S P D q k (ss.map lab) m (lab (embedSite p .result)) := by
  induction m generalizing ss q k with
  | var i =>
      have qzero : q = 0 := by simpa [frames] using rank
      have kp : k = P := by simpa [finish] using finishPending
      rw [qzero, kp]
      exact .var (selected p sp) (varAt sp scope)
  | app f u ihf ihu =>
      have sideHere : SideAfter D S (ss.map lab) u := side sp scope
      have childRank : q =
          (frames (k+1) (LabelAt lab (.fn p))).length := by
        change q = (frames (k+1) (fun s => lab (embedSite p (.fn s)))).length
        exact rank
      have childFinish : (finish (k+1) (LabelAt lab (.fn p))).2 = P := by
        change (finish (k+1) (fun s => lab (embedSite p (.fn s)))).2 = P
        exact finishPending
      have childPending : k+1 = pending (.fn p) := by
        simpa [pending] using pendingIndex
      have childFrames : FrameUnselectedAt S lab (.fn p) (k+1) := by
        change ∀ (i : Nat) (u : Q084SupplierSpine.Frame V),
          (frames (k+1) (fun s => lab (embedSite p (.fn s))))[i]? = some u → ¬ S u.input
        exact frameUnselected
      have child := ihf (p := .fn p) (ss := ss) (q := q) (k := k+1)
        (.fn sp) (.fn scope) childPending childRank childFinish childFrames
      exact .app sideHere (selected (.fn p) (.fn sp)) child
  | lam b ih =>
      cases k with
      | succ k =>
          have childRank : q =
              (frames k (LabelAt lab (.body p))).length := by
            change q = (frames k (fun s => lab (embedSite p (.body s)))).length
            exact rank
          have childFinish : (finish k (LabelAt lab (.body p))).2 = P := by
            change (finish k (fun s => lab (embedSite p (.body s)))).2 = P
            exact finishPending
          have childPending : k = pending (.body p) := by
            simpa [pending] using congrArg Nat.pred pendingIndex
          have childFrames : FrameUnselectedAt S lab (.body p) k := by
            change ∀ (i : Nat) (u : Q084SupplierSpine.Frame V),
              (frames k (fun s => lab (embedSite p (.body s))))[i]? = some u → ¬ S u.input
            exact frameUnselected
          have child := ih (p := .body p) (ss := _ :: ss) (q := q) (k := k)
            (.body sp) (.body scope) childPending childRank childFinish childFrames
          have unselected := pendingQuiet sp scope (by omega)
          exact .lamMatched (by omega) (selected p sp) unselected
            (selected (.body p) (.body sp)) child
      | zero =>
          have qpos : 0 < q := by
            rw [rank]
            simp [frames]
          have childRank : q-1 =
              (frames 0 (LabelAt lab (.body p))).length := by
            change q - 1 = (frames 0 (fun s => lab (embedSite p (.body s)))).length
            rw [rank]
            simp [frames]
          have childFinish : (finish 0 (LabelAt lab (.body p))).2 = P := by
            change (finish 0 (fun s => lab (embedSite p (.body s)))).2 = P
            exact finishPending
          have childPending : 0 = pending (.body p) := by
            have hp : pending p = 0 := pendingIndex.symm
            simp [pending, hp]
          have childFrames : FrameUnselectedAt S lab (.body p) 0 := by
            change ∀ (i : Nat) (t : Q084SupplierSpine.Frame V),
              (frames 0 (LabelAt lab (.body p)))[i]? = some t → ¬ S t.input
            intro i t atI
            exact frameUnselected (i+1) t (by
              change (frames 0 (fun s => lab (embedSite p (.body s))))[i]? = some t
              change (frames 0 (fun s => lab (embedSite p (.body s))))[i]? = some t at atI
              exact atI)
          have child := ih (p := .body p) (ss := _ :: ss) (q := q-1) (k := 0)
            (.body sp) (.body scope) childPending childRank childFinish childFrames
          have headAt : (frames 0 (LabelAt lab p))[0]? =
              some ⟨lab (embedSite p .result), lab (embedSite p .binder),
                lab (embedSite (.body p) .result)⟩ := by simp [frames, LabelAt, embedSite]
          have unselected : ¬ S (lab (embedSite p .binder)) := by
            have headNo := frameUnselected 0 _ headAt
            simpa [frames, LabelAt, embedSite] using headNo
          exact .lamFrame qpos (selected p sp) unselected
            (selected (.body p) (.body sp)) child

/-! Before the selected frame, `binding m k = frame q` is the phase
    invariant.  The frame witness and uniqueness are carried locally through
    the recursion.  At index zero, uniqueness yields an all-unselected tail;
    the special branch then delegates to `afterExtractAt`. -/

theorem beforeExtractAt
    {W : Term} {V : Type} {S : V → Prop}
    (P D H : Nat) (lab : Site W → V)
    (selected : SelectedAt S lab)
    (sideBefore : SideBeforeAt S lab)
    (sideAfter : SideAfterAt D S lab)
    (pendingQuiet : PendingQuietAt S lab)
    (varAt : VarAt lab)
    {m : Term} {p : Occ W m} {ss : List (Site W)}
    (sp : Spine p) (scope : RawScope W p ss)
    {q k : Nat} {t : Q084SupplierSpine.Frame V}
    (pendingIndex : k = pending p)
    (frameAt : (frames k (LabelAt lab p))[q]? = some t)
    (frameUnique : FrameUniqueAt S lab p k q)
    (frameRank : H = (frames k (LabelAt lab p)).length - 1 - q + (D-P))
    (bind : binding m k = .frame q)
    (finishPending : (finish k (LabelAt lab p)).2 = P) :
    BeforePath S P D H q k (ss.map lab) m (lab (embedSite p .result)) := by
  induction m generalizing ss q k with
  | var i =>
      simp [binding] at bind
  | app f u ihf ihu =>
      have childPending : k+1 = pending (.fn p) := by
        simpa [pending] using pendingIndex
      have childFrameAt : (frames (k+1) (LabelAt lab (.fn p)))[q]? = some t := by
        change (frames (k+1) (fun s => lab (embedSite p (.fn s))))[q]? = some t
        exact frameAt
      have childUnique : FrameUniqueAt S lab (.fn p) (k+1) q := by
        change ∀ i (u : Q084SupplierSpine.Frame V),
          (frames (k+1) (fun s => lab (embedSite p (.fn s))))[i]? = some u →
            (S u.input ↔ i = q)
        exact frameUnique
      have childRank : H =
          (frames (k+1) (LabelAt lab (.fn p))).length - 1 - q + (D-P) := by
        change H = (frames (k+1) (fun s => lab (embedSite p (.fn s)))).length - 1 - q + (D-P)
        exact frameRank
      have childBind : binding f (k+1) = .frame q := by
        simpa [binding] using bind
      have childFinish : (finish (k+1) (LabelAt lab (.fn p))).2 = P := by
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
          have childFrameAt : (frames k (LabelAt lab (.body p)))[q]? = some t := by
            change (frames k (fun s => lab (embedSite p (.body s))))[q]? = some t
            exact frameAt
          have childUnique : FrameUniqueAt S lab (.body p) k q := by
            change ∀ i (u : Q084SupplierSpine.Frame V),
              (frames k (fun s => lab (embedSite p (.body s))))[i]? = some u →
                (S u.input ↔ i = q)
            exact frameUnique
          have childRank : H =
              (frames k (LabelAt lab (.body p))).length - 1 - q + (D-P) := by
            change H = (frames k (fun s => lab (embedSite p (.body s)))).length - 1 - q + (D-P)
            exact frameRank
          have childBind := bindingLamSuccFrameInv bind
          have childFinish : (finish k (LabelAt lab (.body p))).2 = P := by
            change (finish k (fun s => lab (embedSite p (.body s)))).2 = P
            exact finishPending
          have child := ih (p := .body p) (ss := _ :: ss) (q := q) (k := k)
            (.body sp) (.body scope) childPending childFrameAt childUnique childRank childBind childFinish
          have unselected := pendingQuiet sp scope (by omega)
          exact .lamMatched (by omega) (selected p sp) unselected
            (selected (.body p) (.body sp)) child
      | zero =>
          obtain ⟨qzero,bodyOutside⟩ | ⟨r,qeq,bodyFrame⟩ := bindingLamZeroFrameInv bind
          · subst q
            have bodyPending : 0 = pending (.body p) := by
              have hp : pending p = 0 := pendingIndex.symm
              simp [pending, hp]
            have bodyFinish : (finish 0 (LabelAt lab (.body p))).2 = P := by
              change (finish 0 (fun s => lab (embedSite p (.body s)))).2 = P
              exact finishPending
            have bodyUnselected : FrameUnselectedAt S lab (.body p) 0 := by
              change ∀ i (u : Q084SupplierSpine.Frame V),
                (frames 0 (LabelAt lab (.body p)))[i]? = some u → ¬ S u.input
              intro i u atI
              have parentAt : (frames 0 (LabelAt lab p))[i+1]? = some u := by
                change (frames 0 (fun s => lab (embedSite p s)))[i+1]? = some u
                change (frames 0 (fun s => lab (embedSite p (.body s))))[i]? = some u at atI
                simpa [frames] using atI
              have iff := frameUnique (i+1) u parentAt
              intro su
              have eq := iff.mp su
              omega
            have bodyRank : H =
                (frames 0 (LabelAt lab (.body p))).length + (D-P) := by
              change H = (frames 0 (fun s => lab (embedSite p (.body s)))).length + (D-P)
              simpa [frames] using frameRank
            have bodyPath := afterExtractAt P D lab selected sideAfter pendingQuiet varAt
              (.body sp) (.body scope) bodyPending rfl bodyFinish bodyUnselected
            exact .special (selected p sp) (selected (.body p) (.body sp))
              bodyRank bodyPath
          · subst q
            have qpos : 0 < r+1 := by omega
            have childPending : 0 = pending (.body p) := by
              have hp : pending p = 0 := pendingIndex.symm
              simp [pending, hp]
            have childFrameAt :
                (frames 0 (LabelAt lab (.body p)))[r]? = some t := by
              change (frames 0 (fun s => lab (embedSite p (.body s))))[r]? = some t
              simpa [frames] using frameAt
            have childUnique : FrameUniqueAt S lab (.body p) 0 r := by
              change ∀ i (u : Q084SupplierSpine.Frame V),
                (frames 0 (fun s => lab (embedSite p (.body s))))[i]? = some u →
                  (S u.input ↔ i = r)
              intro i u atI
              have parentAt :
                  (frames 0 (fun s => lab (embedSite p s)))[i+1]? = some u := by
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
                (frames 0 (LabelAt lab (.body p))).length - 1 - r + (D-P) := by
              change H = (frames 0 (fun s => lab (embedSite p (.body s)))).length - 1 - r + (D-P)
              simpa [frames, Nat.sub_sub, Nat.add_comm, Nat.add_left_comm,
                Nat.add_assoc] using frameRank
            have childFinish : (finish 0 (LabelAt lab (.body p))).2 = P := by
              change (finish 0 (fun s => lab (embedSite p (.body s)))).2 = P
              exact finishPending
            have child := ih (p := .body p) (ss := _ :: ss) (q := r) (k := 0)
              (.body sp) (.body scope) childPending childFrameAt childUnique childRank bodyFrame childFinish
            have headAt : (frames 0 (LabelAt lab p))[0]? =
                some ⟨lab (embedSite p .result), lab (embedSite p .binder),
                  lab (embedSite (.body p) .result)⟩ := by
              simp [frames, LabelAt, embedSite]
            have headNo : ¬ S (lab (embedSite p .binder)) := by
              have iff := frameUnique 0 _ headAt
              intro su
              have eq := iff.mp su
              omega
            exact .lamFrame qpos (selected p sp) headNo
              (selected (.body p) (.body sp)) child

end Problem5.Work.Q085Extract
