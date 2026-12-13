import Lean
import Problem5.Work.Q115ShapeCover
import Problem5.Work.Q110Identity

namespace Problem5.Work.Q111Literal
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (nodes)
open Q115ShapeTyping (Shape shape)
open Q115ShapeCover (size sizeShape)

inductive Call where
  | identity | peel | zero | one

/-- The marked binder is i at this site. The payload may refer to any local binder. -/
def atSite : Call → Nat → Term → Bool
  | .identity, i, .app (.var h) (.lam (.var v)) => h == i && v == 0
  | .peel, i, .app (.var h) (.lam (.app (.var r) _)) => h == i && r == 0
  | .zero, i, .app (.var h) (.app (.var g) _) => h == i && g == i
  | .one, i, .app (.var h) (.lam (.app (.var g) _)) => h == i && g == i+1
  | _, _, _ => false

def occurs (p : Call) (i : Nat) : Term → Bool
  | .var _ => false
  | .lam b => occurs p (i+1) b
  | .app f u => atSite p i (.app f u) || occurs p i f || occurs p i u

def pair (p q : Call) (m : Term) := occurs p 0 m && occurs q 0 m

def subject (k : Nat) (c b : Term) := closeTerm k (.app (.lam c) (.lam b))

def Literal (m : Term) : Prop :=
  InScope 0 m ∧ ∃ k c b, m = subject k c b ∧
    pair .identity .peel c = true ∧ pair .zero .one b = true

private def coarse : Call → Shape → Bool
  | .identity, .app .var (.lam .var)
  | .peel, .app .var (.lam (.app .var _))
  | .zero, .app .var (.app .var _)
  | .one, .app .var (.lam (.app .var _)) => true
  | _, _ => false

private theorem forget (hit : atSite p i m = true) : coarse p (shape m) = true := by
  unfold atSite at hit
  split at hit <;> first | rfl | contradiction

private def present (p : Call) : Shape → Bool
  | .var => false
  | .lam b => present p b
  | .app f u => coarse p (.app f u) || present p f || present p u

private theorem possible (hit : occurs p i m = true) : present p (shape m) = true := by
  induction m generalizing i with
  | var => contradiction
  | lam b ih => exact ih hit
  | app f u lf ru =>
    rw [occurs, Bool.or_eq_true, Bool.or_eq_true] at hit
    rw [shape, present, Bool.or_eq_true, Bool.or_eq_true]
    exact hit.imp (Or.imp (fun h => forget h) lf) ru

open Lean (mkIdent mkPrivateNameCore)
local macro "q115%" id:ident : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q115ShapeCover
    (`Problem5.Work.Q115ShapeCover ++ id.getId))

private def patterns (p q : Call) (n : Nat) :=
  ((q115% shapes) n n).filter fun s => present p s && present q s

private theorem includes (hit : pair p q m = true) : shape m ∈ patterns p q (nodes m) := by
  rw [← sizeShape]
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hit
  exact List.mem_filter.mpr ⟨(q115% inShapes) _ (Nat.le_refl _),
    Bool.and_eq_true_iff.mpr ⟨possible l, possible r⟩⟩

private def labels (d : Nat) : Shape → List Term
  | .var => (List.range d).map Term.var
  | .lam b => (labels (d+1) b).map Term.lam
  | .app f u => (labels d f).flatMap fun a => (labels d u).map (.app a)

private theorem complete (sc : InScope d m) : m ∈ labels d (shape m) := by
  induction m generalizing d with
  | var i => exact List.mem_map.mpr ⟨i,List.mem_range.mpr sc,rfl⟩
  | lam b ih => exact List.mem_map.mpr ⟨b,ih sc,rfl⟩
  | app f u lf ru =>
    exact List.mem_flatMap.mpr ⟨f,lf sc.1,List.mem_map.mpr ⟨u,ru sc.2,rfl⟩⟩

def choices (p q : Call) (d n : Nat) :=
  ((patterns p q n).flatMap (labels d)).filter (pair p q)

theorem chosen (sc : InScope d m) (hit : pair p q m = true) : m ∈ choices p q d (nodes m) :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,includes hit,complete sc⟩,hit⟩

private theorem lower (test : ((List.range n).all fun i => (patterns p q i).isEmpty) = true)
    (hit : pair p q m = true) : n ≤ nodes m := by
  by_cases bad : nodes m < n
  case neg => omega
  have empty := List.all_eq_true.mp test _ (List.mem_range.mpr bad)
  have yes := includes hit
  rw [List.isEmpty_iff.mp empty] at yes
  contradiction

theorem callbackSize (hit : pair .zero .one b = true) : 8 ≤ nodes b :=
  lower (by decide +kernel) hit

private theorem mono (sc : InScope d m) (le : d ≤ e) : InScope e m := by
  induction m generalizing d e with
  | var i => exact Nat.lt_of_lt_of_le sc le
  | lam b ih => exact ih sc (Nat.succ_le_succ le)
  | app f u lf ru => exact ⟨lf sc.1 le,ru sc.2 le⟩

theorem clientSize (sc : InScope (k+1) c) (small : k + nodes c ≤ 12)
    (hit : pair .identity .peel c = true) : 9 ≤ nodes c := by
  have seven : 7 ≤ nodes c := lower (by decide +kernel) hit
  have mem := chosen (mono sc (show k+1 ≤ 6 by omega)) hit
  have neither : choices .identity .peel 6 7 = [] ∧ choices .identity .peel 6 8 = [] := by
    decide +kernel
  by_cases h : nodes c = 7
  · rw [h,neither.1] at mem; contradiction
  by_cases h' : nodes c = 8
  · rw [h',neither.2] at mem; contradiction
  omega

private theorem split (sc : InScope 0 (closeTerm k m)) :
    InScope k m ∧ nodes (closeTerm k m) = nodes m + k := by
  induction k generalizing m with
  | zero => exact ⟨sc,rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (m := .lam m) sc
    exact ⟨a,by rw [closeTerm,b,nodes]; omega⟩

def family (clients callbacks : Nat → Nat → List Term) : List Term :=
  (List.range 4).flatMap fun k =>
    (List.range (4-k)).flatMap fun i =>
      (List.range (4-k-i)).flatMap fun j =>
        (clients k i).flatMap fun c => (callbacks k j).map (subject k c)

def clients (k i : Nat) := choices .identity .peel (k+1) (9+i)
def callbacks (k j : Nat) := choices .zero .one (k+1) (8+j)

theorem covered (lit : Literal m) (short : nodes m < 24) :
    m ∈ family clients callbacks := by
  obtain ⟨sc,k,c,b,rfl,hc,hb⟩ := lit
  obtain ⟨scope,sz⟩ := split (m := .app (.lam c) (.lam b)) (k := k) sc
  simp only [subject, sz, nodes] at short
  have bc := callbackSize hb
  have cc := clientSize (k := k) scope.1 (by omega) hc
  obtain ⟨i,si⟩ : ∃ i, nodes c = 9+i := ⟨nodes c-9,by omega⟩
  obtain ⟨j,sj⟩ : ∃ j, nodes b = 8+j := ⟨nodes b-8,by omega⟩
  simp only [family,List.mem_flatMap,List.mem_range,List.mem_map]
  refine ⟨k,by omega,i,by omega,j,by omega,c,?_,b,?_,rfl⟩
  · unfold clients; rw [← si]; exact chosen scope.1 hc
  · unfold callbacks; rw [← sj]; exact chosen scope.2 hb

theorem attained : Literal Q110Identity.witness ∧ nodes Q110Identity.witness = 24 ∧
    Positive.Typable Q110Identity.witness ∧ ¬ Omega.Typable Q110Identity.witness :=
  ⟨⟨Q110Identity.closed,1,Q110Identity.clientBody,.lam Q109UnequalGaps.gapBody,rfl,rfl,rfl⟩,
    Q110Identity.size,⟨[],_,by simp,Q110Identity.positive⟩,Q110Identity.noOmega⟩

end Problem5.Work.Q111Literal
