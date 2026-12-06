import Problem5.Work.Q084SupplierSpine

namespace Problem5.Work.Q085MixedRoute

open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex)
open Q043ConsumerSets (Proper SystemF)
open Q048OpenTails (prefixTy)
open Q071ProducerEdges (FunctionalOn Split)
open Q072CanonicalCut (Laws)
open Q078PackageInterface (PackageCaller)
open Q080DelayedTyping (Route)
open Q084SupplierSpine (Frame frames finish labels binding)

private inductive Queued (edge : V → V → V → Prop) : V → List V → V → Prop where
  | nil : Queued edge v [] v
  | cons : edge h a b → Queued edge b xs v → Queued edge h (a::xs) v

private theorem selectedEnd {m : Term} {l : Site m → V} (laws : Laws e p u g m l)
    (rules : Split e p u S L) (selected : S (l .result)) (k : Nat) : S (finish k l).1 := by
  induction m generalizing g k with
  | var => exact selected
  | app _ _ fn _ => exact fn laws.2.2.1 (rules.called laws.1) (k+1)
  | lam _ ih => exact ih laws.2.2 (rules.body laws.1 selected laws.2.1) k.pred

private theorem replay {m : Term} {l : Site m → V} (laws : Laws e p u g m l)
    (det : FunctionalOn e p) (stack : Queued e (l .result) xs out)
    (atI : (frames xs.length l)[i]? = some t) (returns : t.input = (finish xs.length l).1) :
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

/-- The recorded lambda that binds the terminal variable supplies an actual
    delayed route, in the original graph after removing the outer producer. -/
theorem atFrame (C : Context) (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    {t : Frame (Q071Principal.Vertex (Q071Principal.Literal (C.fill (redex b W))))}
    (atI : (frames 0 (labels C b W))[i]? = some t)
    (returns : t.input = (finish 0 (labels C b W)).1) : Q080DelayedOriginal.PathAt C b W i := by
  obtain ⟨_,laws⟩ := Q080DelayedOriginal.supplierLaws C pos
  exact replay (l := labels C b W) laws (fun made => Q071Principal.deterministic _ made.1)
    (xs := []) .nil atI returns

/-- Only a strict scheme for the actual closed supplier remains. Its delay is
    computed from raw variable binding. The original client and context are arbitrary. -/
theorem originalOfScheme (C : Context) (closed : Q001Basis.InScope 0 W)
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    (yes : Q071Principal.Selected _ (Q076Contraction.operand C b W))
    (supply : (∃ v w, Q071Principal.Linked (C.fill (redex b W)) v w) → ∀ j, binding W 0 = .frame j → ∃ t, PackageCaller t ∧
      ∀ {d g}, SystemF d g W (prefixTy j t)) :
    ∃ out, Proper [] out ∧ SystemF [] [] (C.fill (redex b W)) out := by
  classical
  by_cases links : ∃ v w, Q071Principal.Linked (C.fill (redex b W)) v w
  · obtain ⟨v,w,edge⟩ := links
    obtain ⟨j,t,raw,atJ,returns,_⟩ := Q084SupplierSpine.selectedBinder C closed pos two edge yes
    obtain ⟨scheme,caller,value⟩ := supply ⟨v,w,edge⟩ j raw
    exact Q080DelayedOriginal.delayedOriginal C pos two yes caller value (atFrame C pos atJ returns)
  · exact Q071Principal.closedNoLinks (Q062PrincipalGraph.rawBoundedOfPositive pos)
      (fun v w edge => links ⟨v,w,edge⟩)

end Problem5.Work.Q085MixedRoute
