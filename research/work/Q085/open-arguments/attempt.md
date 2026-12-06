# Open side arguments on the actual unreduced operand spine

For M = C[(λx.b) W] with at most two conflicts, consider the linked case with a selected closed W. A side argument u of a spine application f u can refer to binders of W. In particular, those references may include the one selected binder found by C104.

The checked theorem `Q085SideArguments.side` uses the actual stack of enclosing binder sites. It maps each site into the original term M. Selection of a site by W's graph implies selection of its image by M's graph. Thus an existing target context that assigns every selected binder either the empty scheme or the actual prefix of depth D meets the input contract of C101's synthesis theorem. The closed assumption applies to W. The side term u may be open. Its occurrence has zero pending arguments. Every inner pending count is bounded by the size of W, so the actual caller budget suffices. The result is a proper strict System F type of u under the same target declarations. [Lean proof](../../../../formal/Problem5/Work/Q085SideArguments.lean)

The separate indexed path replay constructs the strict scheme of W **given** its typed side callbacks and its path. At this checkpoint, extraction of that entire path from the literal binder information remains the independent final obligation. [Path replay](../mixed-scheme/attempt.md) · [Issue #87](https://github.com/mhenglein/positive-recursive-types/issues/87)

The complete graph extraction and its application in the original client are now checked. [C110 and exact scope](../../../claims/C110.md)
