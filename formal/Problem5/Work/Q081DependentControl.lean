import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q081DependentControl

open Problem5 Positive
open Omega
open Q043ConsumerSets

/-! A bounded control for the first internally head-dependent argument.

The selected supplier below is not beta-normal: its argument contains the
call `h I`.  The source and strict target derivations are independent of the
principal-graph census. -/

def nonnormalSupplier : Term :=
  .lam (.app (.var 0)
    (.app (.lam (.var 0)) (.app (.var 0) Term.identity)))

def subject : Term :=
  .lam (.app (.lam (.app (.var 0) (.var 1))) nonnormalSupplier)

private abbrev atom : Positive.Ty := .mu (.var 0)
private abbrev idTy : Positive.Ty := .arr atom atom
private abbrev headTy : Positive.Ty := .arr idTy idTy
private abbrev supplierTy : Positive.Ty := .arr headTy idTy

private theorem atomValid : Positive.valid atom = true := by decide

private theorem idValid : Positive.valid idTy = true := by decide

private theorem headValid : Positive.valid headTy = true := by decide

private theorem supplierValid : Positive.valid supplierTy = true := by decide

private theorem supplierSourceInContext (gamma : List Positive.Ty) :
    Positive.HasType gamma nonnormalSupplier supplierTy := by
  have identity : Positive.HasType (headTy :: gamma) Term.identity idTy :=
    .lam idValid (.var rfl atomValid)
  have called : Positive.HasType (headTy :: gamma)
      (.app (.var 0) Term.identity) idTy :=
    .app (.var rfl headValid) identity
  have innerIdentity : Positive.HasType (headTy :: gamma) (.lam (.var 0)) headTy :=
    .lam idValid (.var rfl idValid)
  have inner : Positive.HasType (headTy :: gamma)
      (.app (.lam (.var 0)) (.app (.var 0) Term.identity)) idTy :=
    .app innerIdentity called
  exact .lam headValid (.app (.var rfl headValid) inner)

/-- The proposed W is a closed positive term.  Its head is an endofunction on
    the identity type, and the internal redex is typed at that same type. -/
theorem sourceTyping : Positive.HasType [] subject supplierTy := by
  have supplier : Positive.HasType [headTy] nonnormalSupplier supplierTy :=
    supplierSourceInContext [headTy]
  have client : Positive.HasType [headTy]
      (.lam (.app (.var 0) (.var 1))) (.arr supplierTy idTy) := by
    exact .lam supplierValid (.app (.var rfl supplierValid) (.var rfl headValid))
  have body : Positive.HasType [headTy]
      (.app (.lam (.app (.var 0) (.var 1))) nonnormalSupplier) idTy :=
    .app client supplier
  exact .lam headValid body

private abbrev fP : Omega.Ty := .all .star (.arr (.var 0) (.var 0))
private abbrev fHead : Omega.Ty := .arr fP fP
private abbrev fSupplier : Omega.Ty := .arr fHead fP

private theorem properP : Proper d fP :=
  .all (.arr (.var rfl) (.var rfl))

private theorem properHead : Proper d fHead :=
  .arr properP properP

private theorem properSupplier : Proper d fSupplier :=
  .arr properHead properP

private theorem identitySystemF : SystemF d g Term.identity fP :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem supplierSystemF : SystemF d g nonnormalSupplier fSupplier := by
  apply SystemF.lam properHead
  have hIdentity : SystemF d (fHead :: g) Term.identity fP :=
    identitySystemF
  have called : SystemF d (fHead :: g) (.app (.var 0) Term.identity) fP :=
    .app (.var rfl properHead) hIdentity
  have innerIdentity : SystemF d (fHead :: g) (.lam (.var 0)) fHead :=
    .lam properP (.var rfl properP)
  have inner : SystemF d (fHead :: g)
      (.app (.lam (.var 0)) (.app (.var 0) Term.identity)) fP :=
    .app innerIdentity called
  exact .app (.var rfl properHead) inner

/-- The same dependent control has a direct strict System F typing. -/
theorem strictTyping : SystemF [] [] subject fSupplier := by
  apply SystemF.lam properHead
  have supplier : SystemF [] [fHead] nonnormalSupplier fSupplier :=
    supplierSystemF
  have client : SystemF [] [fHead]
      (.lam (.app (.var 0) (.var 1))) (.arr fSupplier fP) := by
    apply SystemF.lam properSupplier
    exact .app (.var rfl properSupplier) (.var rfl properHead)
  exact .app client supplier

end Problem5.Work.Q081DependentControl
