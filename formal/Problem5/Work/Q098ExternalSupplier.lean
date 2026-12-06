import Problem5.Work.Q098FramePaths

namespace Problem5.Work.Q098ExternalSupplier

open Omega Q043ConsumerSets Q048OpenTails Q085MixedScheme
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex nodes)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal Q071ProducerEdges Q072CanonicalCut
open Q075RedexSites (redexHead)
open Q076Contraction (follow atFollow lawsAt holeOcc)
open Q078UnaryPackage (callerScheme)
open Q080DelayedTyping (Route)
open Q084SupplierSpine (Frame frames finish)
open Q094CapturedContext (Captures ShareableAt)
open Q098FramePaths (lab Facts NoneAt SingleAt)

/-- Absolute positions distinguish two distinct selected frames even when
    their inputs or heads belong to the same quotient class. -/
def AtMostOne (q : Occ M (redex b W)) : Prop :=
  let fs := frames 0 (lab (.arg q) (.here : Occ W W))
  ∀ (i j : Nat) (x y : Frame (Vertex (Literal M))), fs[i]? = some x → fs[j]? = some y → Selected M x.input → Selected M y.input → i = j

private inductive Queued (e : V → V → V → Prop) : V → List V → V → Prop where
  | nil : Queued e v [] v
  | cons : e h a b → Queued e b xs r → Queued e h (a :: xs) r

private theorem route {l : Site m → V} (ls : Laws e p k g m l) (det : FunctionalOn e p)
    (stack : Queued e (l .result) xs r) (atJ : (frames xs.length l)[j]? = some t) (sel : k t.input) :
    Route e p k j r := by
  induction m generalizing xs r j g with
  | var => simp [frames] at atJ
  | app f u ih _ => exact ih ls.2.2.1 (.cons ls.2.1 stack) atJ
  | lam b ih =>
    cases xs with
    | cons x xs =>
      cases stack with
      | cons edge tail =>
        obtain ⟨_,eq⟩ := det ls.1 ls.2.1 edge
        exact ih ls.2.2 (eq.symm ▸ tail) atJ
    | nil =>
      cases stack
      cases j with
      | zero =>
        cases atJ
        exact .last (Q078IdentityTyping.firstInputOfSelected ls.1 ls.2.1 det (fun rules _ => rules.called sel))
      | succ j => exact .prior ls.1 ls.2.1 (ih ls.2.2 .nil atJ)

private theorem prune {l : Site m → V} (ls : Laws e p k g m l)
    (away : ∀ s, l s ≠ h) (selected : ∀ v, k v → S v) :
    Laws e (fun v => p v ∧ v ≠ h) S g m l := by
  induction m generalizing g with
  | var => exact ls
  | lam b ih => exact ⟨⟨ls.1,away _⟩,ls.2.1,ih ls.2.2 (fun s => away (.body s))⟩
  | app f u hf hu => exact ⟨selected _ ls.1,ls.2.1,hf ls.2.2.1 (fun s => away (.fn s)),
      hu ls.2.2.2 (fun s => away (.arg s))⟩

private theorem budget {V : Type} (m : Term) (l : Site m → V) (k : Nat) :
    (finish k l).2 ≤ k + nodes m := by
  induction m generalizing k with
  | var => simp [finish,nodes]
  | app f u ih _ =>
    have h := ih (fun s => l (.fn s)) (k+1)
    simp only [finish,nodes]; omega
  | lam b ih =>
    have h := ih (fun s => l (.body s)) k.pred
    simp only [finish,nodes]
    have := Nat.pred_le k
    omega

private theorem beforeCtx (h : Captures M ss d e) :
    BeforeEnv (Selected M) d (ss.map (vertex (Literal M))) e := by
  intro i v loc
  obtain ⟨s,hit,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ loc)
  exact h i s hit

private theorem afterCtx (before : BeforeEnv S d labels e) (r : Ty) (D : Nat) :
    AfterEnv S D r labels.length (.star :: d) labels (e.map (Ty.rename Nat.succ)) := by
  intro i v loc
  obtain ⟨t,hit,pt,yes⟩ := before i v loc
  refine ⟨_,by simp [hit],properRen pt (r := Nat.succ) (fun _ h => h),?_,?_⟩
  · intro eq
    have lt := (List.getElem?_eq_some_iff.mp loc).1
    omega
  · intro _ sel
    rw [yes sel]
    exact Q062OneConflict.packageRen _

/-- One shareable interface for every selected supplier with at most one
    selected frame. Both internally and externally bound terminal heads work. -/
theorem shareable (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i j) (q : Occ M (redex b W)) (sc : RawScope M q ss)
    (sel : Selected M (vertex (Literal M) (embedSite (.arg q) .result))) (one : AtMostOne q) :
    ShareableAt q ss := by
  classical
  let root := Occ.arg q
  let atRoot : Occ W W := .here
  let l := lab root atRoot
  let D := nodes M
  let P := (finish 0 l).2
  let count := (frames 0 l).length
  have facts : Facts root := ⟨Q062PrincipalGraph.rawBoundedOfPositive pos,
    fun p live => Q081InnerQuiet.innerQuiet pos two edge q sel p live⟩
  have scW : RawScope M root ss := .arg sc
  have bp : P ≤ D := by
    have a := budget W l 0
    have h := Q081InnerQuiet.pendingBudget root
    dsimp only [P,D]; omega
  by_cases chosen : ∃ (k : Nat) (t : Frame (Vertex (Literal M))), (frames 0 l)[k]? = some t ∧ Selected M t.input
  · obtain ⟨k,t,atK,selected⟩ := chosen
    have unique : SingleAt root atRoot 0 k := by
      intro n y atN
      constructor
      · intro sy
        exact one n k y t atN atK sy selected
      · rintro rfl
        have eq := Option.some.inj (atN.symm.trans atK)
        exact eq.symm ▸ selected
    let H := count - 1 - k + (D-P)
    have path := Q098FramePaths.beforePath (root := root) facts atRoot scW sel (k := 0) rfl atK unique
      (P := P) rfl (H := H) rfl
    have ls := lawsAt facts.bound root scW
    have keep : ∀ s, l s ≠ redexHead q := by
      intro s eq
      have err := Q081InnerQuiet.embedInj q (Q075RedexSites.redexClass eq)
      cases err
    have reduced := prune (l := l) ls keep (fun _ => Need.call (edge := Edge (Literal M)) (prod := Producer (Literal M)))
    have pathRoute := route reduced (fun made => deterministic _ made.1) Queued.nil atK selected
    refine Or.inr ⟨k,callerScheme D H,Q078UnaryPackage.generalCaller _ _,pathRoute,?_⟩
    intro d e cap
    exact beforeType path (beforeCtx cap) bp
  · have none : NoneAt root atRoot 0 := fun k t atK yes => chosen ⟨k,t,atK,yes⟩
    have path := Q098FramePaths.afterPath (root := root) facts atRoot scW sel (k := 0) rfl none (P := P) rfl
    refine Or.inl ⟨D-P+count,?_⟩
    intro d e cap
    apply SystemF.gen
    have typed := afterType path (afterCtx (beforeCtx cap) (Ty.var 0) D) (Proper.var (i := 0) rfl) bp
    simpa only [Nat.add_zero] using typed


private def address {m : Term} : Site m → List Nat
  | .result => []
  | .binder => [3]
  | .body s => 0 :: address s
  | .fn s => 1 :: address s
  | .arg s => 2 :: address s

private def path : {m : Term} → Occ M m → List Nat
  | _, .here => []
  | _, .body p => path p ++ [0]
  | _, .fn p => path p ++ [1]
  | _, .arg p => path p ++ [2]

private theorem addressAt (p : Occ M m) (s : Site m) :
    address (embedSite p s) = path p ++ address s := by
  induction p with
  | here => rfl
  | body p ih => simpa only [path,embedSite,List.append_assoc,List.cons_append,List.nil_append,address] using ih (.body s)
  | fn p ih => simpa only [path,embedSite,List.append_assoc,List.cons_append,List.nil_append,address] using ih (.fn s)
  | arg p ih => simpa only [path,embedSite,List.append_assoc,List.cons_append,List.nil_append,address] using ih (.arg s)

private theorem addressInj {s t : Site m} (eq : address s = address t) : s = t := by
  induction m with
  | var => cases s; cases t; rfl
  | lam b ih => cases s <;> cases t <;> simp_all [address] <;> exact ih eq
  | app f u hf hu => cases s <;> cases t <;> simp_all [address] <;> first | exact hf eq | exact hu eq

/-- A redex head denotes exactly one raw redex occurrence, even if identical
    subterms occur elsewhere. Thus the frame condition refers to the named hole. -/
private theorem sameLabels (q r : Occ M (redex b W)) (eq : redexHead q = redexHead r) :
    lab (.arg q) (.here : Occ W W) = lab (.arg r) .here := by
  have atSite := Q075RedexSites.redexClass (p := r) eq
  have atAddr := congrArg address atSite
  change address (embedSite q (.fn .result)) = address (embedSite r (.fn .result)) at atAddr
  simp only [addressAt,address,List.append_left_inj] at atAddr
  funext s
  apply congrArg (vertex (Literal M))
  apply addressInj
  change address (embedSite q (.arg s)) = address (embedSite r (.arg s))
  rw [addressAt,addressAt,atAddr]

/-- With at most one selected unmatched input of W, every client and context
    of an explicit selected supply receives a strict System F derivation. -/
theorem original (C : Context) (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    (sel : Selected _ (Q076Contraction.operand C b W)) (one : AtMostOne (holeOcc (redex b W) C)) :
    ∃ z, Proper [] z ∧ SystemF [] [] (C.fill (redex b W)) z := by
  apply Q094CapturedContext.originalOfInterface C pos two sel
  intro M i j edge q ss eq sc yes
  apply shareable pos two edge q sc yes
  unfold AtMostOne at one ⊢
  rw [sameLabels q (holeOcc (redex b W) C) eq]
  exact one

end Problem5.Work.Q098ExternalSupplier
