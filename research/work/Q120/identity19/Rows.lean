import Problem5.Work.Reserved
import Problem5.Work.Q018JointObserver

namespace Problem5.Work.Q120Identity19
open Omega

/- Reuse the proof-carrying Fω script checker and its named binder builders.
   The scripts supply types only. Erasure must equal the literal subject. -/
local macro "prior%" id:ident : term => do
  let mod := `Problem5.Work.Q018JointObserver
  return Lean.mkIdent (Lean.mkPrivateNameCore mod (mod ++ id.getId))

private abbrev T := prior% T
private abbrev E := prior% E
private abbrev allK := prior% allK
private abbrev absK := prior% absK
private abbrev fn := prior% fn
private abbrev gen := prior% gen
private abbrev arrow := prior% arrow
private abbrev tap := prior% tap
private abbrev ap := prior% ap
private abbrev atT := prior% atT
private abbrev checkTy := prior% check
private abbrev erase := prior% Script.erase

local infixr:45 " ⇒ " => arrow
local infixl:75 " ⋆ " => tap
local infixl:75 " ⬝ " => ap
local infixl:75 " ◁ " => atT
private abbrev o := Kind.star
private abbrev k := Kind.arr o o
private def bot := allK o id
private def p := bot ⇒ bot
private def ident := absK o id
private def pad (a : T) := absK o fun x => a ⇒ x
private def seed (a : T → T) := gen o fun x => fn (a x) id

/-- Infer one declaration for x, then instantiate it twice. The fallback
    cannot bypass the final typing and erasure checks. -/
private def twice (cb i : E) (first second : List T) : E :=
  let decl := ((checkTy [] [] (cb 0 0)).map Subtype.val).getD (bot 0)
  let use := fun (a : E) (us : List T) => us.foldl atT a
  (fn (fun _ => decl) fun x => use x second ⬝ (use x first ⬝ i)) ⬝ cb

/- Each word acts on a type X by prefixing arrows with input d (s)
   or applying a unary constructor (t or u). At the first use t is
   identity and u prefixes an arrow. At the second they swap. -/
private def act (d t u x : T) (w : String) : T :=
  w.toList.foldr (fun c a => if c == 's' then d ⇒ a
    else if c == 't' then t ⋆ a else u ⋆ a) x

private def word (d : T) (a b y0 outer inner : String)
    (body : E → E → E → E) : E :=
  let cb := gen k fun t => gen k fun u =>
    let read := act d t u
    fn (allK o fun x => read x a ⇒ read x b) fun g =>
    gen o fun x => fn (read x y0) (body (g ◁ read x outer) (g ◁ read x inner))
  twice cb (seed fun x => act d ident (pad d) x a) [ident, pad d] [pad d, ident]

/- For the six rows with λt.z, the type of z and the type of λt.z
   can differ. Use a variable domain and a constant or varying tail. -/
private def r13 : E :=
  let cb := gen k fun u => gen k fun v => gen o fun b =>
    fn (allK o fun x => (u ⋆ (v ⋆ x) ⇒ b) ⇒ u ⋆ x ⇒ b) fun g =>
    gen o fun x => fn ((bot ⇒ x) ⇒ u ⋆ (v ⋆ (v ⋆ x)) ⇒ b) fun y =>
    fn x fun z => g ◁ x ⬝ (g ◁ (v ⋆ x) ⬝ (y ⬝ fn bot (fun _ => z)))
  twice cb (seed fun _ => p) [absK o (fun _ => bot), ident, bot] [ident, pad bot, p]

private def r15 : E :=
  let a := bot ⇒ p
  let cb := gen k fun t => gen o fun d =>
    fn (allK o fun x => t ⋆ (a ⇒ x) ⇒ (bot ⇒ d) ⇒ t ⋆ x) fun g =>
    gen o fun x => fn (t ⋆ (a ⇒ a ⇒ x)) fun y =>
    fn d fun z => g ◁ x ⬝ (g ◁ (a ⇒ x) ⬝ y ⬝ fn bot (fun _ => z))
  twice cb (seed fun x => a ⇒ x) [ident, p] [pad a, bot]

private def shift (body : T → T → E → (T × (E → E))) : E :=
  let cb := gen k fun v =>
    fn (allK o fun x => (v ⋆ x ⇒ bot) ⇒ x ⇒ bot) fun g =>
    gen o fun x =>
      let row := body v x g
      fn row.1 row.2
  twice cb (seed fun x => x ⇒ bot) [ident] [pad bot]

private def r17 := shift fun v x g =>
  let a := bot ⇒ x
  (v ⋆ (v ⋆ a) ⇒ bot, fun y => fn x fun z =>
    g ◁ a ⬝ (g ◁ (v ⋆ a) ⬝ y) ⬝ fn bot (fun _ => z))

private def r29 : E :=
  let cb := gen k fun t => gen o fun a =>
    fn (allK o fun x => (a ⇒ t ⋆ x) ⇒ t ⋆ (bot ⇒ x)) fun g =>
    gen o fun x => fn ((bot ⇒ a) ⇒ a ⇒ t ⋆ x) fun y =>
    g ◁ (bot ⇒ x) ⬝ (fn a fun z => g ◁ x ⬝ (y ⬝ fn bot (fun _ => z)))
  twice cb (seed fun x => bot ⇒ x) [ident, bot] [pad bot, p]

private def r30 := shift fun v x g =>
  let a := bot ⇒ v ⋆ x
  (v ⋆ a ⇒ bot, fun y => g ◁ x ⬝
    (fn (v ⋆ x) fun z => g ◁ a ⬝ y ⬝ fn bot (fun _ => z)))

private def r34 := shift fun v x g =>
  let a := v ⋆ (v ⋆ x)
  ((bot ⇒ a) ⇒ bot, fun y => g ◁ x ⬝
    (g ◁ (v ⋆ x) ⬝ (fn a fun z => y ⬝ fn bot (fun _ => z))))

/- Rows 20 and 25 call y twice. Give y the type ∀Z. Z → t Z.
   With t = pad bot this is exactly what the next instance of x
   expects. Its own constructor argument is identity. -/
private def doubled (early : Bool) : E :=
  let input := fun (t : T) => allK o fun x =>
    if early then x ⇒ bot ⇒ t ⋆ (t ⋆ x) else x ⇒ t ⋆ (t ⋆ (bot ⇒ x))
  let cb := gen k fun t => gen o fun h => fn (input t ⇒ h) fun g =>
    fn (allK o fun x => x ⇒ t ⋆ x) fun y =>
    g ⬝ (gen o fun x => fn x fun z =>
      if early then fn bot fun _ => y ◁ (t ⋆ x) ⬝ (y ◁ x ⬝ z)
      else
        let a := bot ⇒ x
        y ◁ (t ⋆ a) ⬝ (y ◁ a ⬝ fn bot (fun _ => z)))
  let h := input (pad bot)
  twice cb (fn h id) [pad bot, h] [ident, h]

private def simple := fn bot id

/-- In the independent enumeration order. The two g arguments of
    each builder are the outer and inner instances, respectively. -/
private def scripts : List E := [
  -- 1–6
  word bot "t" "tt" "st" "t" "" fun g h y =>
    fn bot fun _ => fn bot fun t => g ⬝ (h ⬝ (y ⬝ t)),
  word bot "t" "tt" "st" "t" "" fun g h y =>
    fn bot fun z => fn bot fun _ => g ⬝ (h ⬝ (y ⬝ z)),
  word bot "ttu" "stt" "ttuu" "" "u" fun g h y =>
    fn bot fun _ => fn bot fun t => g ⬝ (h ⬝ y ⬝ t),
  word bot "ttu" "stt" "ttuu" "" "u" fun g h y =>
    fn bot fun z => fn bot fun _ => g ⬝ (h ⬝ y ⬝ z),
  word bot "s" "st" "s" "t" "" fun g h y =>
    fn bot fun _ => fn bot fun t => g ⬝ (h ⬝ y) ⬝ t,
  word bot "s" "st" "s" "t" "" fun g h y =>
    fn bot fun z => fn bot fun _ => g ⬝ (h ⬝ y) ⬝ z,
  -- 7–12
  word bot "st" "tst" "sst" "st" "" fun g h y =>
    fn bot fun _ => g ⬝ (fn bot fun t => h ⬝ (y ⬝ t)),
  word bot "st" "tst" "sst" "st" "" fun g h y =>
    fn bot fun z => g ⬝ (fn bot fun _ => h ⬝ (y ⬝ z)),
  word bot "s" "st" "s" "t" "" fun g h y =>
    fn bot fun _ => g ⬝ (fn bot fun t => h ⬝ y ⬝ t),
  word bot "s" "st" "s" "t" "" fun g h y =>
    fn bot fun z => g ⬝ (fn bot fun _ => h ⬝ y ⬝ z),
  word bot "s" "st" "s" "t" "" fun g h y =>
    fn bot fun _ => g ⬝ (h ⬝ fn bot (fun t => y ⬝ t)),
  word bot "s" "st" "s" "t" "" fun g h y =>
    fn bot fun z => g ⬝ (h ⬝ fn bot (fun _ => y ⬝ z)),
  -- 13–20
  r13,
  word p "ts" "st" "tss" "" "s" fun g h y => fn p fun _ => g ⬝ (h ⬝ y ⬝ simple),
  r15,
  word bot "stu" "sst" "tuu" "" "u" fun g h y =>
    fn bot fun z => g ⬝ (h ⬝ fn bot (fun _ => y) ⬝ z),
  r17,
  word bot "s" "st" "s" "st" "" fun g h y =>
    fn bot fun z => g ⬝ fn bot (fun _ => h ⬝ y) ⬝ z,
  word bot "s" "st" "s" "ts" "s" fun g h y =>
    fn bot fun z => g ⬝ (h ⬝ fn bot (fun _ => y)) ⬝ z,
  doubled true,
  -- 21–27
  word bot "sst" "tsst" "ssst" "sst" "" fun g h y =>
    g ⬝ (fn bot fun _ => fn bot fun t => h ⬝ (y ⬝ t)),
  word bot "sst" "tsst" "ssst" "sst" "" fun g h y =>
    g ⬝ (fn bot fun z => fn bot fun _ => h ⬝ (y ⬝ z)),
  word bot "s" "st" "s" "st" "" fun g h y =>
    g ⬝ (fn bot fun _ => fn bot fun t => h ⬝ y ⬝ t),
  word bot "s" "st" "s" "st" "" fun g h y =>
    g ⬝ (fn bot fun z => fn bot fun _ => h ⬝ y ⬝ z),
  doubled false,
  word bot "s" "st" "s" "st" "" fun g h y =>
    g ⬝ (fn bot fun _ => h ⬝ fn bot (fun t => y ⬝ t)),
  word bot "s" "st" "s" "st" "" fun g h y =>
    g ⬝ (fn bot fun z => h ⬝ fn bot (fun _ => y ⬝ z)),
  -- 28–34
  word p "st" "ts" "sst" "s" "" fun g h y =>
    g ⬝ (fn p fun _ => h ⬝ (y ⬝ simple)),
  r29, r30,
  word bot "s" "st" "s" "ts" "s" fun g h y =>
    g ⬝ (fn bot fun z => h ⬝ fn bot (fun _ => y) ⬝ z),
  word bot "s" "st" "s" "ts" "s" fun g h y =>
    g ⬝ (h ⬝ (fn bot fun _ => fn bot fun t => y ⬝ t)),
  word bot "s" "st" "s" "ts" "s" fun g h y =>
    g ⬝ (h ⬝ (fn bot fun z => fn bot fun _ => y ⬝ z)),
  r34,
  -- 35–38
  word p "" "" "" "" "s" fun g h y => g ⬝ (h ⬝ fn p (fun _ => y) ⬝ simple),
  word (bot ⇒ p) "t" "" "tts" "s" "ts" fun g h y =>
    g ⬝ (h ⬝ y) ⬝ fn bot (fun _ => simple),
  word (bot ⇒ p) "t" "" "tts" "s" "ts" fun g h y =>
    g ⬝ (h ⬝ y) ⬝ fn bot (fun z => fn bot fun _ => z),
  word p "" "" "" "s" "" fun g h y => g ⬝ fn p (fun _ => h ⬝ y) ⬝ simple]

private def ok (s : E) := (checkTy [] [] (s 0 0)).isSome
private def raw (s : E) := erase (s 0 0)

private theorem readback (h : ok s = true) : Typable (raw s) :=
  let proof := (checkTy [] [] (s 0 0)).get h
  ⟨[],[],proof.val,by simp,proof.property⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem reservedTyped : ∀ u ∈ reserved, Typable (subject u) := by
  have exactTerms : reserved.map subject = scripts.map raw := by decide +kernel
  have checkedAll : scripts.all ok = true := by decide +kernel
  intro u hu
  have mem := List.mem_map_of_mem (f := subject) hu
  rw [exactTerms] at mem
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp mem
  exact eq ▸ readback (List.all_eq_true.mp checkedAll s hs)

end Problem5.Work.Q120Identity19
