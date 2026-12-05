import Problem5.Work.Q022Callbacks
import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q032JoinedCallback
open Q022Callbacks (compose finish p answer)

private abbrev bind (rhs body : Term) := Term.app (.lam body) rhs
private abbrev merge (l r : Term) := Term.app (.app compose l) r
private abbrev both (y v : Term) := merge (.app y v) (.app v y)
def seed := Term.lam Term.identity
def cTerm := Term.lam (both (.var 0) (.var 1))
def tTerm := Term.lam (.app (.var 1) (.lam (both (.var 0) (.var 1))))
def wTerm := Term.lam (both (.var 0) (.var 2))
def vTerm := Term.lam (merge (.app (.var 0) (.var 2)) (.app (.var 1) (.var 0)))
def joined := bind seed (bind cTerm (bind tTerm (bind wTerm vTerm)))
def operator := Term.lam (.lam (bind joined finish))
def subject := Term.app operator Term.identity

section PositiveProof
open Positive Q022Callbacks.Source

private theorem mergeSource (hl : Positive.HasType g l result) (hr : Positive.HasType g r result) :
    Positive.HasType g (merge l r) result := by
  have comp : Positive.HasType g compose (.arr result (.arr result result)) :=
    .lam rfl (.lam rfl (.lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))))
  exact .app (.app comp hl) hr

private theorem joinSource : Positive.HasType g joined value := by
  have b : Positive.HasType g seed value := .fold rfl (.lam rfl (.lam rfl (.var rfl rfl)))
  apply Positive.HasType.app _ b
  apply Positive.HasType.lam rfl
  have c : Positive.HasType (value :: g) cTerm value := by
    apply Positive.HasType.fold rfl
    apply Positive.HasType.lam rfl
    exact mergeSource (.app (.var rfl rfl) (.var rfl rfl)) (.app (.unfold (b := _) (.var (a := value) rfl rfl)) (.var rfl rfl))
  apply Positive.HasType.app _ c
  apply Positive.HasType.lam rfl
  have t : Positive.HasType (value :: value :: g) tTerm value := by
    apply Positive.HasType.fold rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := continuation) (.unfold (.var (a := value) rfl rfl))
    apply Positive.HasType.lam rfl
    exact mergeSource (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))
      (.app (.var rfl rfl) (.var rfl rfl))
  apply Positive.HasType.app _ t
  apply Positive.HasType.lam rfl
  have w : Positive.HasType (value :: value :: value :: g) wTerm value := by
    apply Positive.HasType.fold rfl
    apply Positive.HasType.lam rfl
    exact mergeSource (.app (.var rfl rfl) (.var rfl rfl)) (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))
  apply Positive.HasType.app _ w
  apply Positive.HasType.lam rfl
  apply Positive.HasType.fold rfl
  apply Positive.HasType.lam rfl
  exact mergeSource (.app (.var rfl rfl) (.var rfl rfl)) (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))

theorem positiveOperator : Positive.HasType [] operator (.arr foldInput (.arr receive stream)) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app _ joinSource
  apply Positive.HasType.lam rfl
  have wz : Positive.HasType (stream :: value :: receive :: foldInput :: []) Q022Callbacks.witness continuation := by
    apply Positive.HasType.lam rfl
    exact .app (.unfold (.var (a := value) rfl rfl)) (.lam rfl (.lam rfl (.var rfl rfl)))
  have s : Positive.HasType [value, receive, foldInput] Q022Callbacks.peel (.arr stream stream) :=
    .lam rfl (.app (.unfold (.var (a := stream) rfl rfl)) wz)
  apply Positive.HasType.app _ s
  apply Positive.HasType.lam rfl
  exact .app (.var rfl rfl) (.app (.var rfl rfl) (.app (.var rfl rfl) (.lam rfl
    (.app (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))
      (.app (.unfold (.var (a := value) rfl rfl)) (.var rfl rfl))))))

theorem positiveSubject : Positive.HasType [] subject (.arr receive stream) :=
  .app positiveOperator (.lam rfl (.fold rfl (.var rfl rfl)))

end PositiveProof
end Problem5.Work.Q032JoinedCallback
