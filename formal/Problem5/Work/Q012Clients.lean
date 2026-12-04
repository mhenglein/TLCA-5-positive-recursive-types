import Problem5.Work.Q012
import Problem5.Work.Q010

namespace Problem5.Work.Q012Clients

open Positive

/-- Each unfold in the finite source proof supplies a legal cast signature. -/
inductive Op where
  | foldStream
  | unfoldMu (b : Ty) (ok : valid (.mu b) = true)

def Op.dom : Op → Ty
  | .foldStream => Q012.step
  | .unfoldMu b _ => .mu b

def Op.cod : Op → Ty
  | .foldStream => Q012.stream
  | .unfoldMu b _ => unfoldBody b

/-- In the simple client there is no type reassignment. A cast is a value. -/
inductive Client where
  | var (i : Nat)
  | op (o : Op)
  | lam (b : Client)
  | app (f u : Client)

inductive Typed : List Ty → Client → Ty → Prop where
  | var : g[i]? = some a → valid a = true → Typed g (.var i) a
  | op (o : Op) : Typed g (.op o) (.arr o.dom o.cod)
  | lam : valid a = true → Typed (a :: g) b t → Typed g (.lam b) (.arr a t)
  | app : Typed g f (.arr a b) → Typed g u a → Typed g (.app f u) b

def Client.erase : Client → Term
  | .var i => .var i
  | .op _ => Term.identity
  | .lam b => .lam b.erase
  | .app f u => .app f.erase u.erase

theorem substituteIdentities (h : Typed g c a) : Q012.StreamFolds g c.erase a := by
  induction h with
  | var lookup ok => exact .var lookup ok
  | op o =>
    cases o with
    | foldStream => exact .lam rfl (.fold (.var rfl rfl))
    | unfoldMu b ok => exact .lam ok (.unfold (.var rfl ok))
  | lam ok _ ih => exact .lam ok ih
  | app _ _ hf hu => exact .app hf hu

/-- The positive proof with the usual well-formedness condition at each cast. -/
inductive Native : List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → valid a = true → Native g (.var i) a
  | lam : valid a = true → Native (a :: g) b t → Native g (.lam b) (.arr a t)
  | app : Native g f (.arr a b) → Native g u a → Native g (.app f u) b
  | cast (o : Op) : Native g m o.dom → Native g m o.cod

inductive Extracts : Term → Client → Prop where
  | var : Extracts (.var i) (.var i)
  | lam : Extracts b c → Extracts (.lam b) (.lam c)
  | app : Extracts f a → Extracts u b → Extracts (.app f u) (.app a b)
  | cast (o : Op) : Extracts m c → Extracts m (.app (.op o) c)

theorem extractClient (h : Native g m a) : ∃ c, Extracts m c ∧ Typed g c a := by
  induction h with
  | var lookup ok => exact ⟨_, .var, .var lookup ok⟩
  | lam ok _ ih =>
    obtain ⟨_, em, hm⟩ := ih
    exact ⟨_, .lam em, .lam ok hm⟩
  | app _ _ ihf ihu =>
    obtain ⟨_, ef, hf⟩ := ihf
    obtain ⟨_, eu, hu⟩ := ihu
    exact ⟨_, .app ef eu, .app hf hu⟩
  | cast o _ ih =>
    obtain ⟨_, em, hm⟩ := ih
    exact ⟨_, .cast o em, .app (.op o) hm⟩

/-- Replace every operation value by λy.z y under one shared marker z. -/
def Client.saturate (r : Nat → Nat) (z : Nat) : Client → Term
  | .var i => .var (r i)
  | .op _ => .lam (.app (.var (z+1)) (.var 0))
  | .lam b => .lam (b.saturate (upRen r) (z+1))
  | .app f u => .app (f.saturate r z) (u.saturate r z)

abbrev polyId := Omega.Ty.all .star (.arr (.var 0) (.var 0))
private theorem polyKind : Omega.HasKind d polyId .star := .all (.arr (.var rfl) (.var rfl))

private inductive Replay : (Nat → Nat) → Nat → Term → Term → Prop where
  | var : Replay r z (.var i) (.var (r i))
  | use : Replay r z (.var i) (.app (.var z) (.var (r i)))
  | lam : Replay (upRen r) (z+1) m t → Replay r z (.lam m) (.lam t)
  | app : Replay r z f f' → Replay r z u u' → Replay r z (.app f u) (.app f' u')

private theorem operationReplay (c : Client) (r : Nat → Nat) (z : Nat) :
    Replay r z c.erase (c.saturate r z) := by
  induction c generalizing r z with
  | var => exact .var
  | op => exact .lam (.use (i := 0))
  | lam _ ih => exact .lam (ih _ _)
  | app _ _ hf hu => exact .app (hf _ _) (hu _ _)

private theorem replayTyping (h : Omega.HasType d g m a) (edit : Replay r z m t)
    (keep : ∀ i b, g[i]? = some b → g'[r i]? = some b) (marker : g'[z]? = some polyId) :
    Omega.HasType d g' t a := by
  induction h generalizing r z t g' with
  | var lookup k =>
    cases edit with
    | var => exact .var (keep _ _ lookup) k
    | use =>
      have idAt : Omega.HasType _ g' (.var z) (.arr _ _) :=
        .inst (.var marker polyKind) k
      exact .app idAt (.var (keep _ _ lookup) k)
  | lam k _ ih =>
    cases edit with
    | lam eb =>
      apply Omega.HasType.lam k
      apply ih eb _ marker
      intro i b entry
      cases i with
      | zero => exact entry
      | succ n => exact keep n b entry
  | app _ _ ihf ihu =>
    cases edit with
    | app ef eu => exact .app (ihf ef keep marker) (ihu eu keep marker)
  | gen _ ih =>
    apply Omega.HasType.gen
    apply ih edit
    · intro i b e
      simp only [List.getElem?_map, Option.map_eq_some_iff] at e ⊢
      obtain ⟨v, hv, he⟩ := e
      exact ⟨v, keep i v hv, he⟩
    · simp [marker, polyId, Omega.Ty.rename, upRen]
  | inst _ k ih => exact .inst (ih edit keep marker) k
  | conv _ eq k ih => exact .conv (ih edit keep marker) eq k

theorem saturatedClient (c : Client) (h : Omega.HasType d g c.erase a) :
    Omega.HasType d (polyId :: g) (c.saturate Nat.succ 0) a :=
  replayTyping h (operationReplay c Nat.succ 0) (fun _ _ e => e) rfl

/-- Quantify away the initial kind environment while retaining the closed marker type. -/
theorem closeParameters (h : Omega.HasType d [polyId] m a) :
    ∃ b, Omega.HasType [] [polyId] m b := by
  induction d generalizing a with
  | nil => exact ⟨a, h⟩
  | cons k d ih =>
    apply ih (a := .all k a)
    exact .gen h

theorem fixedEnvironment (c : Client) (h : Omega.HasType d [] c.erase a) :
    ∃ b, Omega.HasType [] [polyId] (c.saturate Nat.succ 0) b :=
  closeParameters (saturatedClient c h)

private abbrev bot := Omega.Ty.all .star (.var 0)
private abbrev aAtom := Omega.Ty.var 0
private abbrev bAtom := Omega.Ty.var 1
private abbrev cAtom := Omega.Ty.var 2
private abbrev consume := Omega.Ty.arr (.arr aAtom aAtom) (.arr (.arr bot bAtom) cAtom)

/-- In one fixed target context h I I has two distinct arrow demands. -/
theorem firstClassWitness : Omega.HasType [.star, .star, .star] [consume]
    (.app (.app (.var 0) Term.identity) Term.identity) cAtom := by
  have ka : Omega.HasKind [.star, .star, .star] aAtom .star := .var rfl
  have kb : Omega.HasKind [.star, .star, .star] bAtom .star := .var rfl
  have ko : Omega.HasKind [.star, .star, .star] bot .star := .all (.var rfl)
  have h : Omega.HasType [.star, .star, .star] [consume] (.var 0) consume :=
    .var rfl (.arr (.arr ka ka) (.arr (.arr ko kb) (.var rfl)))
  have idA : Omega.HasType _ [consume] Term.identity (.arr aAtom aAtom) :=
    .lam ka (.var rfl ka)
  have idB : Omega.HasType _ [consume] Term.identity (.arr bot bAtom) :=
    .lam ko (.inst (.var rfl ko) kb)
  exact .app (.app h idA) idB

/-- The adverse target demands arise for a client with one simple source declaration. -/
def duplicateValue : Client := .app (.app (.var 0) (.op .foldStream)) (.op .foldStream)

theorem duplicateValueSimple : Typed
    [.arr Q012.castTy (.arr Q012.castTy Q012.atom)] duplicateValue Q012.atom :=
  .app (.app (.var rfl rfl) (.op .foldStream)) (.op .foldStream)

theorem duplicateValueSaturated : Omega.HasType [.star, .star, .star] [polyId, consume]
    (duplicateValue.saturate Nat.succ 0) cAtom :=
  saturatedClient duplicateValue firstClassWitness

/-- A closed prefix domain, as in the checked C005 numeral typing. -/
private abbrev prefixDom := polyId

def tower (n : Nat) (t : Omega.Ty) : Omega.Ty :=
  match n with
  | 0 => t
  | k+1 => .arr prefixDom (tower k t)

def profile (input output : Nat) : Omega.Ty :=
  .all .star (.arr (tower input (.var 0)) (tower output (.var 0)))

private theorem towerKind (k : Omega.HasKind d t .star) (n : Nat) :
    Omega.HasKind d (tower n t) .star := by
  induction n with
  | zero => exact k
  | succ _ ih => exact .arr polyKind ih

private theorem profileKind (i o : Nat) : Omega.HasKind d (profile i o) .star :=
  .all (.arr (towerKind (.var rfl) i) (towerKind (.var rfl) o))

private theorem towerSub (n : Nat) (t : Omega.Ty) (s : Nat → Omega.Ty) :
    (tower n t).subst s = tower n (t.subst s) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [tower, Omega.Ty.subst, ih]; rfl

private theorem towerRen (n : Nat) (t : Omega.Ty) (r : Nat → Nat) :
    (tower n t).rename r = tower n (t.rename r) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [tower, Omega.Ty.rename, ih]; rfl

private theorem profileRen (i o : Nat) (r : Nat → Nat) :
    (profile i o).rename r = profile i o := by simp [profile, Omega.Ty.rename, towerRen, upRen]

private theorem specialize (pf : Omega.HasType d g m (profile i o)) (k : Omega.HasKind d t .star) :
    Omega.HasType d g m (.arr (tower i t) (tower o t)) := by
  have h := Omega.HasType.inst (b := .arr (tower i (.var 0)) (tower o (.var 0))) pf k
  simpa only [Omega.instantiate, Omega.Ty.subst, towerSub] using h

private theorem towerAdd (i n : Nat) (t : Omega.Ty) :
    tower i (tower n t) = tower (i+n) t := by
  induction i with
  | zero => simp [tower]
  | succ i ih => simp [tower, Nat.succ_add, ih]

/-- λf g x.g (f x) aligns two programs at one common intermediate prefix.
    The shifts depend on the types, not on the term. -/
def compose : Term :=
  .lam (.lam (.lam (.app (.var 1) (.app (.var 2) (.var 0)))))

theorem compositionTyping (i o j p s t : Nat) (aligned : o+s = j+t) :
    Omega.HasType d g compose (.arr (profile i o) (.arr (profile j p) (profile (i+s) (p+t)))) := by
  apply Omega.HasType.lam (profileKind i o)
  apply Omega.HasType.lam (profileKind j p)
  apply Omega.HasType.gen
  simp only [List.map_cons, profileRen]
  apply Omega.HasType.lam (towerKind (.var rfl) (i+s))
  let ctx := tower (i+s) (.var 0) :: profile j p :: profile i o :: g.map (Omega.Ty.rename Nat.succ)
  have f : Omega.HasType (.star :: d) ctx (.var 2) (profile i o) := .var rfl (profileKind ..)
  have k : Omega.HasType (.star :: d) ctx (.var 1) (profile j p) := .var rfl (profileKind ..)
  have hf := specialize f (towerKind (t := .var 0) (.var rfl) s)
  have hk := specialize k (towerKind (t := .var 0) (.var rfl) t)
  simp only [towerAdd, aligned] at hf hk
  exact .app hk (.app hf (.var rfl (towerKind (.var rfl) (i+s))))

/-- Iterating an input-consuming step uses different tails at successive calls. -/
theorem reverseNumeral (n : Nat) :
    Omega.HasType d g (Q010.numeral n) (.arr (profile 1 0) (profile n 0)) := by
  apply Omega.HasType.lam (profileKind 1 0)
  apply Omega.HasType.gen
  simp only [List.map_cons, profileRen]
  apply Omega.HasType.lam (towerKind (.var rfl) n)
  let ctx := tower n (.var 0) :: profile 1 0 :: g.map (Omega.Ty.rename Nat.succ)
  have s : Omega.HasType (.star :: d) ctx (.var 1) (profile 1 0) := .var rfl (profileKind ..)
  have loop (m k : Nat) (v : Term) (hv : Omega.HasType (.star :: d) ctx v (tower (k+m) (.var 0))) :
      Omega.HasType (.star :: d) ctx (Q010.iterTerm (.var 1) v m) (tower k (.var 0)) := by
    induction m generalizing k with
    | zero => exact hv
    | succ m ih =>
      have prev := ih (k+1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv)
      have peel := specialize (i := 1) (o := 0) s (towerKind (t := .var 0) (.var rfl) k)
      exact .app peel prev
  exact loop n 0 (.var 0) (by simpa using
    (Omega.HasType.var (d := .star :: d) (g := ctx) (i := 0) rfl (towerKind (.var rfl) n)))

private abbrev twoArgs (c x y : Omega.Ty) := Omega.Ty.app (.app c x) y

/-- The free constructor variables in order are J, H, C. -/
def boundary (k l : Omega.Kind) (offset n : Nat) : Omega.Ty :=
  .all k (.all l (.arr
    (twoArgs (.var (offset+4)) (Q010.iterTy (.var (offset+3)) (.var 1) n) (.var 0))
    (twoArgs (.var (offset+4)) (.var 1) (Q010.iterTy (.var (offset+2)) (.var 0) n))))

private theorem powersKind (hf : Omega.HasKind d f (.arr k k)) (hx : Omega.HasKind d x k) (n : Nat) :
    Omega.HasKind d (Q010.iterTy f x n) k := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact .app hf ih

private theorem powersRename (f x : Omega.Ty) (n : Nat) (r : Nat → Nat) :
    (Q010.iterTy f x n).rename r = Q010.iterTy (f.rename r) (x.rename r) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [Q010.iterTy, Omega.Ty.rename, ih]

private theorem boundaryShift (k l : Omega.Kind) (n j : Nat) :
    (boundary k l j n).rename Nat.succ = boundary k l (j+1) n := by
  simp only [boundary, twoArgs, Omega.Ty.rename, powersRename, upRen, Nat.add_assoc]

private theorem powersSucc (f x : Omega.Ty) (n : Nat) :
    Q010.iterTy f (.app f x) n = Q010.iterTy f x (n+1) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (Omega.Ty.app f) ih

private def stageCtx (k l : Omega.Kind) (d : List Omega.Kind) :=
  Omega.Kind.arr l l :: .arr k k :: .arr k (.arr l .star) :: d

private theorem boundaryKind (k l : Omega.Kind) (d : List Omega.Kind) (n : Nat) :
    Omega.HasKind (stageCtx k l d) (boundary k l 0 n) .star := by
  apply Omega.HasKind.all
  apply Omega.HasKind.all
  have c : Omega.HasKind (l :: k :: stageCtx k l d) (.var 4) (.arr k (.arr l .star)) := .var rfl
  exact .arr (.app (.app c (powersKind (.var rfl) (.var rfl) n)) (.var rfl))
    (.app (.app c (.var rfl)) (powersKind (.var rfl) (.var rfl) n))

private theorem renameCancel (t : Omega.Ty) (r : Nat → Nat) (s : Nat → Omega.Ty)
    (ok : ∀ i, s (r i) = .var i) : (t.rename r).subst s = t := by
  induction t generalizing r s with
  | var i => exact ok i
  | arr _ _ ha hb | app _ _ ha hb =>
    simp only [Omega.Ty.rename, Omega.Ty.subst, ha r s ok, hb r s ok]
  | all _ _ ih | abs _ _ ih =>
    simp only [Omega.Ty.rename, Omega.Ty.subst]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ n => simp [upRen, Omega.liftSub, ok, Omega.Ty.rename]

private theorem stepAt (s : Omega.HasType d g m (boundary k l 2 1))
    (kx : Omega.HasKind d x k) (ky : Omega.HasKind d y l) :
    Omega.HasType d g m (.arr (twoArgs (.var 4) (.app (.var 3) x) y)
      (twoArgs (.var 4) x (.app (.var 2) y))) := by
  have first := Omega.HasType.inst s kx
  have next := Omega.HasType.inst first ky
  have back : Omega.instantiate (x.rename Nat.succ) y = x :=
    renameCancel x Nat.succ _ (fun _ => rfl)
  simp only [Omega.instantiate] at back
  simpa only [boundary, twoArgs, Q010.iterTy, Omega.instantiate, Omega.Ty.subst,
    Omega.liftSub, Omega.Ty.rename, back] using next

/-- One actual type for a shared Church numeral, with an input transition H
    and an independent output transition J. Neither index kind is fixed. -/
theorem twoIndexNumeral (k l : Omega.Kind) (n : Nat) :
    Omega.HasType d g (Q010.numeral n)
      (.all (.arr k (.arr l .star)) (.all (.arr k k) (.all (.arr l l)
        (.arr (boundary k l 0 1) (boundary k l 0 n))))) := by
  apply Omega.HasType.gen
  apply Omega.HasType.gen
  apply Omega.HasType.gen
  apply Omega.HasType.lam (boundaryKind k l d 1)
  apply Omega.HasType.gen
  apply Omega.HasType.gen
  simp only [List.map_cons, boundaryShift]
  let bodyKinds := l :: k :: stageCtx k l d
  have c : Omega.HasKind bodyKinds (.var 4) (.arr k (.arr l .star)) := .var rfl
  have h : Omega.HasKind bodyKinds (.var 3) (.arr k k) := .var rfl
  have j : Omega.HasKind bodyKinds (.var 2) (.arr l l) := .var rfl
  let start := twoArgs (.var 4) (Q010.iterTy (.var 3) (.var 1) n) (.var 0)
  have kStart : Omega.HasKind bodyKinds start .star :=
    .app (.app c (powersKind h (.var rfl) n)) (.var rfl)
  apply Omega.HasType.lam kStart
  let ctx := start :: boundary k l 2 1 :: Nat.repeat (List.map (Omega.Ty.rename Nat.succ)) 5 g
  have sKind : Omega.HasKind bodyKinds (boundary k l 2 1) .star := by
    apply Omega.HasKind.all
    apply Omega.HasKind.all
    have lifted : Omega.HasKind (l :: k :: bodyKinds) (.var 6) (.arr k (.arr l .star)) := .var rfl
    exact .arr (.app (.app lifted (.app (.var rfl) (.var rfl))) (.var rfl))
      (.app (.app lifted (.var rfl)) (.app (.var rfl) (.var rfl)))
  have s : Omega.HasType bodyKinds ctx (.var 1) (boundary k l 2 1) := .var rfl sKind
  have loop (m : Nat) (x y : Omega.Ty) (v : Term)
      (kx : Omega.HasKind bodyKinds x k) (ky : Omega.HasKind bodyKinds y l)
      (hv : Omega.HasType bodyKinds ctx v (twoArgs (.var 4) (Q010.iterTy (.var 3) x m) y)) :
      Omega.HasType bodyKinds ctx (Q010.iterTerm (.var 1) v m)
        (twoArgs (.var 4) x (Q010.iterTy (.var 2) y m)) := by
    induction m generalizing x with
    | zero => exact hv
    | succ m ih =>
      have prior := ih (.app (.var 3) x) (.app h kx) (by simpa only [powersSucc] using hv)
      exact .app (stepAt s kx (powersKind j ky m)) prior
  exact loop n (.var 1) (.var 0) (.var 0) (.var rfl) (.var rfl) (.var rfl kStart)

/-- The literal S leaf of the six-leaf closed application test. -/
def sLeaf : Term :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

private theorem simpleS (ka : Omega.HasKind [] a .star) (kb : Omega.HasKind [] b .star)
    (kc : Omega.HasKind [] c .star) :
    Omega.HasType [] [] sLeaf (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) :=
  .lam (.arr ka (.arr kb kc)) (.lam (.arr ka kb) (.lam ka
    (.app (.app (.var rfl (.arr ka (.arr kb kc))) (.var rfl ka))
      (.app (.var rfl (.arr ka kb)) (.var rfl ka)))))

private abbrev twoT := Omega.Ty.arr polyId polyId
private abbrev sixP := Omega.Ty.all .star (.arr polyId (.var 0))
private abbrev sixH := Omega.Ty.arr twoT twoT
private abbrev sixA := Omega.Ty.arr sixH sixP
private abbrev sixX := Omega.Ty.arr sixA sixH

/-- A closed common input for the six-S tree. Both non-simple instances
    specialize the shared value at kind star. -/
theorem sixSInterface :
    let ss := Term.app sLeaf sLeaf
    let u := Term.app sLeaf (.app sLeaf ss)
    let domain := Omega.Ty.arr sixX (.arr sixA twoT)
    Omega.HasType [] [] ss (.arr domain (.arr sixX (.arr sixA twoT))) ∧
      Omega.HasType [] [] u domain := by
  have kt : Omega.HasKind [] polyId .star := polyKind
  have kb := Omega.HasKind.arr kt kt
  have kp : Omega.HasKind [] sixP .star := .all (.arr polyKind (.var rfl))
  have kh := Omega.HasKind.arr kb kb
  have ka := Omega.HasKind.arr kh kp
  have kx := Omega.HasKind.arr ka kh
  have rightLeaf : Omega.HasType [] [] sLeaf (.arr sixP (.arr twoT twoT)) := by
    apply Omega.HasType.lam kp
    apply Omega.HasType.lam kb
    apply Omega.HasType.lam kt
    have f : Omega.HasType [] [polyId, twoT, sixP] (.var 2) sixP := .var rfl kp
    have fi : Omega.HasType [] _ (.var 2) (.arr polyId twoT) :=
      Omega.HasType.inst f kb
    exact .app (.app fi (.var rfl kt)) (.app (.var rfl kb) (.var rfl kt))
  have leftLeaf : Omega.HasType [] [] sLeaf
      (.arr (.arr sixP (.arr twoT twoT)) (.arr sixH (.arr sixP twoT))) := by
    apply Omega.HasType.lam (.arr kp kh)
    apply Omega.HasType.lam kh
    apply Omega.HasType.lam kp
    have k : Omega.HasType [] [sixP, sixH, .arr sixP sixH] (.var 0) sixP := .var rfl kp
    have ki : Omega.HasType [] _ (.var 0) twoT := Omega.HasType.inst k kt
    exact .app (.app (.var rfl (.arr kp kh)) k) (.app (.var rfl kh) ki)
  exact ⟨.app (simpleS kx (.arr ka kb) (.arr ka kb)) (simpleS ka kb kb),
    .app (simpleS ka kh kb) (.app (simpleS kh kp kb) (.app leftLeaf rightLeaf))⟩

end Problem5.Work.Q012Clients
