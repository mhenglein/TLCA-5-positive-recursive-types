import Problem5.Work.Q115SystemFCert

namespace Problem5.Work.Q117RebindingPositive
open Omega
open Q115SystemFCert
open Q043ConsumerSets (embed)
private def ground : Ty := .all .star (.var 0)
private def identityType : Ty := .all .star (.arr (.var 0) (.var 0))

/-- The nested observer call and the callback with three ordinary calls. -/
private def certificates : List Certificate := [
  (.lam ground (.app (.lam (.arr identityType (.arr ground (.arr ground ground))) (.app (.var 0) (.app (.inst (.var 1) (.arr ground identityType)) (.app (.inst (.var 1) (.arr (.arr ground (.arr ground ground)) ground)) (.app (.var 0) (.gen (.lam (.var 0) (.var 0)))))))) (.lam identityType (.lam ground (.app (.inst (.var 1) (.arr ground ground)) (.lam ground (.app (.inst (.var 2) ground) (.app (.inst (.var 2) ground) (.var 1))))))))),
  (.lam (.arr (.arr (.all .star (.var 0)) ground) ground) (.app (.lam (.all .star (.arr (.arr (.var 0) (.var 0)) (.arr (.all .star (.var 0)) (.var 0)))) (.app (.inst (.var 0) (.all .star (.var 0))) (.lam (.all .star (.var 0)) (.app (.inst (.var 0) (.arr ground (.all .star (.var 0)))) (.app (.var 2) (.app (.inst (.var 1) ground) (.lam ground (.var 0)))))))) (.gen (.lam (.arr (.var 0) (.var 0)) (.lam (.all .star (.var 0)) (.app (.var 1) (.app (.var 1) (.app (.var 1) (.inst (.var 0) (.var 0))))))))))]

def terms : List Term := certificates.map erase

private theorem accepted : certificates.all (fun c => (infer [] [] c).isSome) = true := by decide +kernel

theorem typable (h : m ∈ terms) : Omega.Typable m := by
  obtain ⟨c, listed, rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp accepted c listed
  obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨[], [], t, by simp, embed (inferSound found)⟩

end Problem5.Work.Q117RebindingPositive
