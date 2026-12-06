import Problem5.Work.Q100ProtocolRoute
import Problem5.Work.Q091OpenMarked

namespace Problem5.Work.Q100ProtocolPending

open Omega Q043ConsumerSets Q048OpenTails Q071ProducerEdges
open Q078PackageInterface (FirstInput)
open Q062SpineReplay (apps)
open Q091OpenMarked (Ready Pending consumePackage)
open Q099ClientProtocol (Protocol HasConstraint)

inductive Routed {V : Type} (edge : V → V → V → Prop) (prod use : V → Prop) : Protocol → V → Prop where
  | package : Routed edge prod use (.package n) v
  | skip : prod v → edge v a b → HasConstraint p → Routed edge prod use p b →
      Routed edge prod use (.skip p) v
  | constrained : prod v → edge v a b → FirstInput edge prod use v → Routed edge prod use p b →
      Routed edge prod use (.constrained D p) v

theorem high (path : Routed edge prod use p v) (later : HasConstraint p)
    (rules : Split edge prod use S L) (sel : S v) : ¬ L v := by
  induction path with
  | package => cases later
  | skip made step must _ ih =>
    intro low
    exact ih must (rules.body made sel step) (rules.output made sel low step)
  | constrained _ _ first _ _ => exact (first rules sel).1

/-- Any pending list may stop before, at or beyond a selected slot. It may
    also be empty, as when the client passes its supplier as an argument. -/
theorem consume (path : Routed edge prod use p v)
    (rules : Split edge prod use S L) (det : FunctionalOn edge prod)
    (tail : Pending edge S L d e v us z) (hf : SystemF d e f p.ty) :
    Ready S L d e (apps f us) z := by
  induction path generalizing f us z with
  | package =>
    obtain ⟨n,h⟩ := consumePackage tail hf
    exact ⟨⟨_,properPackage n,h⟩,fun _ _ => ⟨n,h⟩⟩
  | @skip v a b p made step later route ih =>
    cases tail with
    | nil => exact ⟨⟨_,Protocol.proper _,hf⟩,fun yes low =>
        (high route later rules (rules.body made yes step) (rules.output made yes low step)).elim⟩
    | cons _ call arg tail =>
      obtain ⟨rfl,rfl⟩ := det made step call
      obtain ⟨_,pr,typed⟩ := arg.1
      exact ih (f := .app f _) (us := _) tail (Q099ClientProtocol.skipStep hf typed pr)
  | @constrained v a b p D made step first route ih =>
    cases tail with
    | nil => exact ⟨⟨_,Protocol.proper _,hf⟩,fun yes low => ((first rules yes).1 low).elim⟩
    | cons yes call arg tail =>
      obtain ⟨rfl,rfl⟩ := det made step call
      obtain ⟨selected,low⟩ := (first rules yes).2 step
      obtain ⟨n,typed⟩ := arg.2 selected low
      exact ih (f := .app f _) (us := _) tail (Q099ClientProtocol.constrainedStep D n hf typed)

open Q039LinearExpansion (redex nodes)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal (Literal Producer Edge Selected vertex)
open Q075RedexSites (redexHead)
open Q084SupplierSpine (frames)
open Q098FramePaths (lab)
open Q100SupplierProtocol (plan)

/-- The supplier's plan is routed at the exact vertex supplied to its client. -/
theorem atSupplier (pos : Positive.HasType [] M ty) (q : Occ M (redex b W)) (sc : RawScope M q ss) :
    let l := lab (.arg q) (.here : Occ W W)
    Routed (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ redexHead q) (Selected M)
      (plan (nodes M) (Selected M) (frames 0 l)) (l .result) := by
  exact Q100ProtocolRoute.certify (nodes M) (Q100FrameRoute.atSupplier pos q sc)
    (fun made => Q071Principal.deterministic _ made.1) _ (fun _ _ => .package)
    (fun made edge yes route => .skip made edge yes route)
    (fun made edge first route => .constrained made edge first route)

end Problem5.Work.Q100ProtocolPending
